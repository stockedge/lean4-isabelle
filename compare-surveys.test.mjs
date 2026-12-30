import test from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, mkdirSync, writeFileSync, rmSync, readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { compareSurveyRuns } from './compare-surveys.mjs'
import { surveyShardAssignments, balancedSurveyLayout } from './survey-sharding.mjs'

const rows = [
  { file: 'a.lean', candidates: [[4, 'theorem']] },
  { file: 'b.lean', candidates: [[7, 'example']] },
  { file: 'c.lean', candidates: [[8, 'theorem']] },
  { file: 'd.lean', candidates: [[2, 'theorem']] }
]
const inventory = { summary: { commit: 'synthetic' }, rows }
const oracleGuard = id => `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id}}) then () else error "oracle dependency: ${id}"\\<close>`

function setupRun(root, { missing = [], badTheory = false, malformed = false, summaries = true, inventoryOverride = inventory, shards = 4, layout = 'modulo' } = {}) {
  const candidates = rows.filter(row => row.candidates.length)
  const assignments = surveyShardAssignments(candidates,shards,layout)
  for (let shard = 0; shard < shards; shard++) {
    const dir = join(root, `survey-${shard}`)
    mkdirSync(join(dir, 'survey'), { recursive: true })
    writeFileSync(join(dir, 'inventory.json'), JSON.stringify(inventoryOverride))
    if(layout===balancedSurveyLayout)writeFileSync(join(dir,'survey','partition.json'),JSON.stringify({layout,shardCount:shards,shard}))
    const assigned = candidates.filter((row,index) => (layout==='modulo'?index%shards:assignments.get(row.file))===shard)
    const records = []
    for (const [index, resultFile] of assigned.entries()) {
      if (missing.includes(resultFile.file)) continue
      const isBad = badTheory && resultFile.file === 'a.lean'
      const body = `theory Survey${candidates.indexOf(resultFile)} imports Main\n\nlemma l0: True by simp\n${oracleGuard('l0')}\nend\n`
      const theoryName = `Survey${candidates.indexOf(resultFile)}`
      writeFileSync(join(dir, 'survey', `${theoryName}.thy`), body)
      records.push({
        file: resultFile.file,
        status: 'batch-checked',
        possibleDeclarations: resultFile.candidates.length,
        sources: [[resultFile.candidates[0][0], 'sample']],
        missing: [], rejected: [], programs: [],
        theory: theoryName,
        mapping: [isBad ? 'l1 altered #[] false' : 'l0 sample #[] true'],
        parts: [{ name: theoryName, status: 'batch-checked', map: ['l0 sample #[] true'] }]
      })
    }
    if (malformed && shard === 2) records.push('{not-json')
    if (records.length) writeFileSync(join(dir, 'survey', 'results.jsonl'), records.map(record => typeof record === 'string' ? record : JSON.stringify(record)).join('\n') + '\n')
    else writeFileSync(join(dir, 'survey', 'results.jsonl'), '')
    if (summaries && !missing.includes(`summary-${shard}`)) {
      const summary = records.filter(item => typeof item === 'object').reduce((acc, record) => {
        acc[record.status] = (acc[record.status] ?? 0) + 1
        return acc
      }, {})
      writeFileSync(join(dir, 'survey', 'summary.json'), JSON.stringify(summary))
    }
  }
}

test('compare accepts only a complete balanced-v1 partition for twenty shards', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-balanced-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run,{shards:20,layout:balancedSurveyLayout})
  const good=compareSurveyRuns(run,run,{leftShards:20,rightShards:20,allowTestInventory:true})
  assert.equal(good.left.issues.length,0,JSON.stringify(good.left.issues))
  assert.equal(good.left.verifiedDeclarations,4)
  const marker=join(run,'survey-0','survey','partition.json')
  writeFileSync(marker,JSON.stringify({layout:balancedSurveyLayout,shardCount:20,shard:1}))
  const forged=compareSurveyRuns(run,run,{leftShards:20,rightShards:20,allowTestInventory:true})
  assert.ok(forged.left.issues.some(issue=>issue.includes('invalid balanced shard metadata')))
})

test('verified artifacts and missing results stay distinct', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left'), right = join(dir, 'right')
  mkdirSync(left); mkdirSync(right)
  setupRun(left)
  setupRun(right, { missing: ['a.lean', 'summary-1', 'summary-2', 'summary-3'] })
  const result = compareSurveyRuns(left, right, { allowTestInventory: true })
  assert.equal(result.left.counts['artifact-verified'], 4)
  assert.equal(result.left.verifiedDeclarations, 4)
  assert.equal(result.right.counts.missing, 1)
  assert.equal(result.right.issues.filter(issue => issue.includes('summary.json: missing')).length, 3)
  assert.equal(result.files.find(item => item.file === 'a.lean').right.state, 'missing')
})

test('a checked result with altered theory text is an error, not coverage', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left'), right = join(dir, 'right')
  mkdirSync(left); mkdirSync(right)
  setupRun(left)
  setupRun(right, { badTheory: true })
  const result = compareSurveyRuns(left, right, { allowTestInventory: true })
  assert.equal(result.right.counts.error, 1)
  assert.equal(result.right.verifiedDeclarations, 3)
  assert.match(result.right.issues.find(issue => issue.includes('a.lean')), /checked mapping differs/)
})

test('legacy recovery-source fallback requires explicit opt-in and exact recorded hash', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-legacy-recovery-source-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run)
  const shard = join(run, 'survey-0', 'survey')
  const resultsPath = join(shard, 'results.jsonl')
  const records = readFileSync(resultsPath, 'utf8').trim().split(/\r?\n/).map(JSON.parse)
  const record = records.find(item => item.file === 'a.lean')
  const sourceTheory = 'Survey0Recovery0'
  const sourceArtifact = `${sourceTheory}.recovery-source`
  const text = `theory ${sourceTheory} imports Main\n\nlemma l0: True by simp\n${oracleGuard('l0')}\nend\n`
  const sourceHash = createHash('sha256').update(text).digest('hex')
  const map = ['l0 sample #[propext] false']
  writeFileSync(join(shard, `${sourceTheory}.thy`), text)
  Object.assign(record, {
    status: 'manifest-recovery-checked', theory: 'Survey0',
    sources: [[4, 'sample']], mapping: map, missing: [], rejected: [], programs: [],
    parts: [{ name: sourceTheory, sourceTheory, sourceArtifact, sourceHash, manifestLines: [4],
      status: 'batch-checked', map }],
    recovery: { outcomes: [{ lines: [4], status: 'ok', theory: sourceTheory, sourceArtifact, sourceHash }] }
  })
  writeFileSync(resultsPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(shard, 'summary.json'), JSON.stringify({ 'manifest-recovery-checked': 1 }))

  const strict = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.ok(strict.left.issues.some(issue => issue.includes('missing independent recovery source snapshot')))
  const legacy = compareSurveyRuns(run, run, { allowTestInventory: true, allowLegacyRecoverySource: true })
  assert.equal(legacy.left.issues.length, 0, JSON.stringify(legacy.left.issues))
  assert.equal(legacy.right.verifiedDeclarations, 4)

  writeFileSync(join(shard, `${sourceTheory}.thy`), text + '\n')
  const tampered = compareSurveyRuns(run, run, { allowTestInventory: true, allowLegacyRecoverySource: true })
  assert.ok(tampered.left.issues.some(issue => issue.includes('recovery source snapshot hash mismatch')))
})

test('malformed lines and mismatched inventory are reported', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left'), right = join(dir, 'right')
  mkdirSync(left); mkdirSync(right)
  setupRun(left)
  setupRun(right, { malformed: true, inventoryOverride: { ...inventory, summary: { commit: 'other' } } })
  const result = compareSurveyRuns(left, right, { allowTestInventory: true })
  assert.ok(result.right.issues.some(issue => issue.includes('inventory differs')))
  assert.ok(result.right.issues.some(issue => issue.includes('invalid JSON')))
})

test('partial theories separate verified and unconfirmed mappings', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left')
  mkdirSync(left)
  setupRun(left)
  const shard = join(left, 'survey-0', 'survey')
  const original = readFileSync(join(shard, 'Survey0.thy'), 'utf8')
  const header = original.slice(0, original.indexOf('lemma l0:'))
  const block0 = `lemma l0: True by simp\n${oracleGuard('l0')}\n\n`
  const block1 = `lemma l1: True by simp\n${oracleGuard('l1')}\n`
  const twice = header + block0 + block1 + 'end\n'
  writeFileSync(join(shard, 'Survey0.thy'), twice)
  writeFileSync(join(shard, 'Survey0P0.thy'), header.replace('Survey0 ', 'Survey0P0 ') + block0 + 'end\n')
  writeFileSync(join(shard, 'Survey0P1.thy'), header.replace('Survey0 ', 'Survey0P1 ') + block1 + 'end\n')
  const record = {
    file: 'a.lean', status: 'partial-checked', possibleDeclarations: 1,
    sources: [[4, 'sample']], missing: [], rejected: [], programs: [], theory: 'Survey0',
    mapping: ['l0 sample #[] true'],
    parts: [
      { name: 'Survey0P0', status: 'batch-checked', map: ['l0 sample #[] true'] },
      { name: 'Survey0P1', status: 'batch-unconfirmed', map: ['l1 sample #[] false'] }
    ]
  }
  writeFileSync(join(shard, 'results.jsonl'), JSON.stringify(record) + '\n')
  writeFileSync(join(shard, 'summary.json'), JSON.stringify({ 'partial-checked': 1 }))
  const result = compareSurveyRuns(left, left, { allowTestInventory: true })
  assert.equal(result.left.counts.mixed, 1)
  assert.equal(result.left.verifiedDeclarations, 4)
  assert.equal(result.left.unconfirmedDeclarations, 1)
  const unguarded = block0.replace(oracleGuard('l0') + '\n', '')
  writeFileSync(join(shard, 'Survey0.thy'), header + unguarded + block1 + 'end\n')
  writeFileSync(join(shard, 'Survey0P0.thy'), header.replace('Survey0 ', 'Survey0P0 ') + unguarded + 'end\n')
  const invalid = compareSurveyRuns(left, left, { allowTestInventory: true })
  assert.equal(invalid.left.counts.error, 1)
  assert.match(invalid.left.issues.find(issue => issue.includes('a.lean')), /missing its oracle guard/)
})

test('checked theorem without its oracle guard is an error', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left')
  mkdirSync(left)
  setupRun(left)
  const path = join(left, 'survey-0', 'survey', 'Survey0.thy')
  writeFileSync(path, 'theory Survey0 imports Main\n\nlemma l0: True by simp\nend\n')
  const result = compareSurveyRuns(left, left, { allowTestInventory: true })
  assert.equal(result.left.counts.error, 1)
  assert.match(result.left.issues.find(issue => issue.includes('a.lean')), /missing its oracle guard/)
})

test('post-#exit declarations are excluded only when pinned inventory records the exact exit', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-exit-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run)
  for (let shard = 0; shard < 4; shard++) {
    const path = join(run, `survey-${shard}`, 'inventory.json')
    const value = JSON.parse(readFileSync(path, 'utf8'))
    value.rows[0].candidates = [[4, 'theorem'], [5, 'theorem']]
    value.rows[0].exitLine = 4
    writeFileSync(path, JSON.stringify(value))
  }
  const resultPath = join(run, 'survey-0', 'survey', 'results.jsonl')
  const records = readFileSync(resultPath, 'utf8').trim().split(/\r?\n/).map(JSON.parse)
  const record = records.find(item => item.file === 'a.lean')
  record.status = 'unreachable-batch-checked'
  record.possibleDeclarations = 2
  record.unreachable = [{ line: 5, kind: 'theorem', reason: 'after-#exit', exitLine: 4, name: 'hidden' }]
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(run, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'unreachable-batch-checked': 1 }))
  const valid = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(valid.left.counts.error || 0, 0, JSON.stringify(valid.left.issues))
  assert.equal(valid.left.verifiedDeclarations, 4)
  record.unreachable[0].exitLine = 3
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  const forged = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(forged.left.counts.error, 1)
  assert.match(forged.left.issues.find(issue => issue.includes('a.lean')), /pinned inventory/)
})

test('all-post-#exit files remain explicit and receive no proof credit', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-all-exit-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run)
  for (let shard = 0; shard < 4; shard++) {
    const path = join(run, `survey-${shard}`, 'inventory.json')
    const value = JSON.parse(readFileSync(path, 'utf8'))
    value.rows[0].candidates = [[4, 'theorem'], [5, 'theorem']]
    value.rows[0].exitLine = 3
    writeFileSync(path, JSON.stringify(value))
  }
  const resultPath = join(run, 'survey-0', 'survey', 'results.jsonl')
  const records = readFileSync(resultPath, 'utf8').trim().split(/\r?\n/).map(JSON.parse)
  const record = records.find(item => item.file === 'a.lean')
  record.status = 'unreachable-after-exit'
  record.possibleDeclarations = 2
  record.sources = []
  record.mapping = []
  record.unreachable = [
    { line: 4, kind: 'theorem', reason: 'after-#exit', exitLine: 3, name: 'hiddenA' },
    { line: 5, kind: 'theorem', reason: 'after-#exit', exitLine: 3, name: 'hiddenB' }
  ]
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(run, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'unreachable-after-exit': 1 }))
  const valid = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(valid.left.counts.error || 0, 0, JSON.stringify(valid.left.issues))
  assert.equal(valid.left.counts['not-proved'], 1)
  assert.equal(valid.left.verifiedDeclarations, 3)
  record.status = 'exit-not-honored'
  record.sources = [[4, 'hiddenA']]
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(run, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'exit-not-honored': 1 }))
  const leaked = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(leaked.left.counts.error || 0, 0, JSON.stringify(leaked.left.issues))
  assert.equal(leaked.left.counts['not-proved'], 1)
  record.status = 'unreachable-batch-unconfirmed'
  record.sources = []
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(run, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'unreachable-batch-unconfirmed': 1 }))
  const unconfirmed = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(unconfirmed.left.counts.error || 0, 0, JSON.stringify(unconfirmed.left.issues))
  assert.equal(unconfirmed.left.counts['not-proved'], 1)
  record.status = 'unreachable-after-exit'
  record.unreachable.pop()
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  const forged = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(forged.left.counts.error, 1)
})

test('checked records separate expected-error and unresolved guarded candidates', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-guarded-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run)
  const diagnostics = [
    { line: 5, kind: 'theorem', guardedBy: 4, outcome: 'expected-error', expectedError: 'reserved name' },
    { line: 6, kind: 'example', guardedBy: 5, outcome: 'guarded-unverified', guardMode: '#guard_msgs (drop error) in' }
  ]
  for (let shard = 0; shard < 4; shard++) {
    const path = join(run, `survey-${shard}`, 'inventory.json')
    const value = JSON.parse(readFileSync(path, 'utf8'))
    value.rows[0].candidates = [[4, 'theorem'], [5, 'theorem'], [6, 'example']]
    value.rows[0].guardedDiagnostics = diagnostics
    writeFileSync(path, JSON.stringify(value))
  }
  const resultPath = join(run, 'survey-0', 'survey', 'results.jsonl')
  const records = readFileSync(resultPath, 'utf8').trim().split(/\r?\n/).map(JSON.parse)
  const record = records.find(item => item.file === 'a.lean')
  record.status = 'partial-checked'
  record.possibleDeclarations = 3
  record.guardedDiagnostics = diagnostics
  record.unresolvedDiagnostics = diagnostics
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(run, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'partial-checked': 1 }))
  const valid = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(valid.left.counts.error || 0, 0, JSON.stringify(valid.left.issues))
  assert.equal(valid.left.verifiedDeclarations, 4)
  record.status = 'batch-checked'
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(run, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'batch-checked': 1 }))
  const falseFull = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(falseFull.left.counts.error, 1)
  record.status = 'partial-checked'
  record.unresolvedDiagnostics = [diagnostics[0]]
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  const forged = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(forged.left.counts.error, 1)
})

test('a guarded expected diagnostic does not suppress an emitted source', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-guarded-source-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  const diagnostics = [{ line: 4, kind: 'theorem', guardedBy: 3, outcome: 'expected-error', expectedError: 'upstream diagnostic' }]
  const inventoryWithGuard = { ...inventory, rows: rows.map((row, index) => index === 0
    ? { ...row, guardedDiagnostics: diagnostics } : row) }
  setupRun(run, { inventoryOverride: inventoryWithGuard })
  const resultPath = join(run, 'survey-0', 'survey', 'results.jsonl')
  const records = readFileSync(resultPath, 'utf8').trim().split(/\r?\n/).map(JSON.parse)
  const record = records.find(item => item.file === 'a.lean')
  record.guardedDiagnostics = diagnostics
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  const valid = compareSurveyRuns(run, run, { allowTestInventory: true })
  assert.equal(valid.left.counts.error || 0, 0, JSON.stringify(valid.left.issues))
  assert.equal(valid.left.verifiedDeclarations, 4)
})

test('legacy and additive inventories compare only when candidates and pinned metadata agree', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-inventory-metadata-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const oldRun = join(dir, 'old'), newRun = join(dir, 'new')
  mkdirSync(oldRun); mkdirSync(newRun)
  setupRun(oldRun)
  const newInventory = { ...inventory, rows: rows.map(row => ({ ...row, exitLine: null, guardedDiagnostics: [] })) }
  setupRun(newRun, { inventoryOverride: newInventory })
  const compatible = compareSurveyRuns(oldRun, newRun, { allowTestInventory: true })
  assert.equal(compatible.left.counts.error || 0, 0, JSON.stringify(compatible.left.issues))
  assert.equal(compatible.right.counts.error || 0, 0, JSON.stringify(compatible.right.issues))
  assert.equal(compatible.left.verifiedDeclarations, 4)
  assert.equal(compatible.right.verifiedDeclarations, 4)

  const editInventory = (run, edit) => {
    const path = join(run, 'survey-0', 'inventory.json')
    const value = JSON.parse(readFileSync(path, 'utf8'))
    edit(value)
    for (let shard = 0; shard < 4; shard++) writeFileSync(join(run, `survey-${shard}`, 'inventory.json'), JSON.stringify(value))
  }
  editInventory(newRun, value => { delete value.rows[0].guardedDiagnostics })
  const partialMetadata = compareSurveyRuns(oldRun, newRun, { allowTestInventory: true })
  assert.ok(partialMetadata.right.issues.some(issue => issue.includes('partial guardedDiagnostics metadata')))
  editInventory(newRun, value => { value.rows[0].guardedDiagnostics = [] })
  editInventory(newRun, value => { value.rows[0].candidates.push([9, 'theorem']) })
  const changedCandidate = compareSurveyRuns(oldRun, newRun, { allowTestInventory: true })
  assert.ok(changedCandidate.right.issues.some(issue => issue.includes('candidate rows')))

  editInventory(newRun, value => { value.rows[0].candidates.pop(); value.rows[0].possibleHole = true })
  const changedLegacyMetadata = compareSurveyRuns(oldRun, newRun, { allowTestInventory: true })
  assert.ok(changedLegacyMetadata.right.issues.some(issue => issue.includes('non-additive metadata')))
})

test('four, eight, and sixteen shard runs compare with identical inventories', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left')
  mkdirSync(left)
  setupRun(left, { shards: 4 })
  for (const rightShards of [4, 8, 16]) {
    const right = join(dir, `right-${rightShards}`)
    mkdirSync(right)
    setupRun(right, { shards: rightShards })
    const result = compareSurveyRuns(left, right, { leftShards: 4, rightShards, allowTestInventory: true })
    assert.equal(result.leftShards, 4)
    assert.equal(result.rightShards, rightShards)
    assert.equal(result.left.verifiedDeclarations, 4)
    assert.equal(result.right.verifiedDeclarations, 4)
  }
})

test('sixteen shard comparisons reject a missing shard and mismatched shard summary', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run, { shards: 16 })
  const badSummary = join(run, 'survey-0', 'survey', 'summary.json')
  writeFileSync(badSummary, JSON.stringify({ 'batch-checked': 99 }))
  rmSync(join(run, 'survey-15'), { recursive: true })
  const result = compareSurveyRuns(run, run, { shards: 16, allowTestInventory: true })
  assert.ok(result.left.issues.some(issue => issue.includes('survey-0/survey/summary.json: totals do not match results')))
  assert.ok(result.left.issues.some(issue => issue.includes('survey-15: missing shard directory')))
  assert.ok(result.right.issues.some(issue => issue.includes('survey-15: missing shard directory')))
})

test('comparison rejects extra shard directories outside the requested count', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run, { shards: 4 })
  mkdirSync(join(run, 'survey-4'))
  const result = compareSurveyRuns(run, run, { shards: 4, allowTestInventory: true })
  assert.ok(result.left.issues.some(issue => issue.includes('expected exactly 4 contiguous shards')))
})

test('production comparisons require the pinned inventory', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const run = join(dir, 'run')
  mkdirSync(run)
  setupRun(run)
  const result = compareSurveyRuns(run, run)
  assert.ok(result.left.issues.some(issue => issue.includes('inventory commit is not pinned upstream commit')))
})
