import test from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { createHash } from 'node:crypto'
import { surveyShardAssignments, balancedSurveyLayout } from './survey-sharding.mjs'

const commit = '6be762c4573d467cf3159beda61a8e74cc269a36'
const rows = [
  { file: 'a.lean', candidates: [[4, 'theorem']] },
  { file: 'b.lean', candidates: [[7, 'example']] },
  { file: 'c.lean', candidates: [[8, 'theorem']] },
  { file: 'd.lean', candidates: [[2, 'theorem']] }
]

function setup(root, shards, layout = 'modulo') {
  const inventory = JSON.stringify({ summary: { commit }, rows })
  const assignments = surveyShardAssignments(rows, shards, layout)
  for (let shard = 0; shard < shards; shard++) {
    const dir = join(root, `survey-${shard}`)
    mkdirSync(join(dir, 'survey'), { recursive: true })
    writeFileSync(join(dir, 'inventory.json'), inventory)
    if (layout === balancedSurveyLayout) writeFileSync(join(dir, 'survey', 'partition.json'), JSON.stringify({layout, shardCount:shards, shard}))
    const records = rows.filter((row, index) => (layout === 'modulo' ? index % shards : assignments.get(row.file)) === shard).map(row => ({
      file: row.file, status: 'unsupported', possibleDeclarations: row.candidates.length,
      mapping: [], missing: [], rejected: [], sources: [], programs: []
    }))
    writeFileSync(join(dir, 'survey', 'results.jsonl'), records.map(record => JSON.stringify(record)).join('\n') + (records.length ? '\n' : ''))
    writeFileSync(join(dir, 'survey', 'summary.json'), JSON.stringify(records.reduce((summary, record) => {
      summary[record.status] = (summary[record.status] ?? 0) + 1
      return summary
    }, {})))
  }
}

function runReport(root, cwd) {
  return spawnSync(process.execPath, [fileURLToPath(new URL('./report.mjs', import.meta.url)), root], { cwd, encoding: 'utf8' })
}

function setupRecovery(root) {
  const file = 'tests/elab/recovery.lean'
  const mapping = ['l0 Demo.ok #[propext] false']
  const sourceTheory = 'Survey0Recovery0'
  const partTheory = `${sourceTheory}P0`
  const artifact = `${sourceTheory}.recovery-source`
  const source = `theory ${sourceTheory} imports Main\n\nlemma l0: True by simp\nML \\<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\\<close>\nend\n`
  const part = source.replace(`theory ${sourceTheory} `, `theory ${partTheory} `)
  const sourceHash = createHash('sha256').update(source).digest('hex')
  const record = {
    file, status: 'manifest-recovery-checked', possibleDeclarations: 1, theory: 'Survey0',
    mapping, sources: [[4, 'Demo.ok']], missing: [], rejected: [], programs: [], unmapped: [],
    unresolvedDiagnostics: [], guardedDiagnostics: [], unreachable: [],
    recovery: { outcomes: [{ lines: [4], status: 'ok', theory: sourceTheory,
      sourceArtifact: artifact, sourceHash }] },
    parts: [{ name: partTheory, sourceTheory, sourceArtifact: artifact, sourceHash,
      manifestLines: [4], status: 'batch-checked', map: mapping }]
  }
  const inventory = JSON.stringify({ summary: { commit }, rows: [{ file, candidates: [[4, 'theorem']] }] })
  for (let shard = 0; shard < 4; shard++) {
    const dir = join(root, `survey-${shard}`)
    mkdirSync(join(dir, 'survey'), { recursive: true })
    writeFileSync(join(dir, 'inventory.json'), inventory)
    const ownsRow = shard === 0
    writeFileSync(join(dir, 'survey', 'results.jsonl'), ownsRow ? JSON.stringify(record) + '\n' : '')
    writeFileSync(join(dir, 'survey', 'summary.json'), JSON.stringify(ownsRow ? { 'manifest-recovery-checked': 1 } : {}))
    if (ownsRow) {
      writeFileSync(join(dir, 'survey', `${sourceTheory}.thy`), source)
      writeFileSync(join(dir, 'survey', `${partTheory}.thy`), part)
      writeFileSync(join(dir, 'survey', artifact), source)
    }
  }
  return { record, source, part, sourceTheory, partTheory, artifact }
}

test('report accepts complete four, eight, and sixteen shard artifacts', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  for (const shards of [4, 8, 16]) {
    const root = join(dir, `run-${shards}`), cwd = join(dir, `out-${shards}`)
    mkdirSync(root); mkdirSync(cwd)
    setup(root, shards)
    const result = runReport(root, cwd)
    assert.equal(result.status, 0, result.stderr || result.stdout)
    assert.match(result.stdout, /unsupported: 4/)
  }
})

test('report verifies manifest recovery evidence with oracle checks', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-recovery-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const root = join(dir, 'run'), cwd = join(dir, 'out')
  mkdirSync(root); mkdirSync(cwd)
  const recovery = setupRecovery(root)
  const result = spawnSync(process.execPath,
    [fileURLToPath(new URL('./report.mjs', import.meta.url)), root, '--require-oracles'],
    { cwd, encoding: 'utf8' })
  assert.equal(result.status, 0, result.stderr || result.stdout)
  assert.match(result.stdout, /'manifest-recovery-checked': 1/)
  const coverage = JSON.parse(readFileSync(join(cwd, 'coverage.json'), 'utf8'))
  assert.equal(coverage.files[0].status, 'manifest-recovery-checked')

  const forged = recovery.source.replace(/\nML \\<open>[\s\S]*?\\<close>/, '')
  const forgedHash = createHash('sha256').update(forged).digest('hex')
  recovery.record.recovery.outcomes[0].sourceHash = forgedHash
  recovery.record.parts[0].sourceHash = forgedHash
  const surveyDir = join(root, 'survey-0', 'survey')
  writeFileSync(join(surveyDir, `${recovery.sourceTheory}.thy`), forged)
  writeFileSync(join(surveyDir, recovery.artifact), forged)
  writeFileSync(join(surveyDir, `${recovery.partTheory}.thy`),
    forged.replace(`theory ${recovery.sourceTheory} `, `theory ${recovery.partTheory} `))
  writeFileSync(join(surveyDir, 'results.jsonl'), JSON.stringify(recovery.record) + '\n')
  const forgedCwd = join(dir, 'forged-out')
  mkdirSync(forgedCwd)
  const missingGuard = spawnSync(process.execPath,
    [fileURLToPath(new URL('./report.mjs', import.meta.url)), root, '--require-oracles'],
    { cwd: forgedCwd, encoding: 'utf8' })
  assert.notEqual(missingGuard.status, 0)
  assert.match(missingGuard.stderr, /missing recovery oracle audit/)
})

test('report accepts balanced-v1 twenty-shard artifacts and rejects misplaced files', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-balanced-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const root = join(dir, 'run'), cwd = join(dir, 'out')
  mkdirSync(root); mkdirSync(cwd)
  setup(root, 20, balancedSurveyLayout)
  const result = runReport(root, cwd)
  assert.equal(result.status, 0, result.stderr || result.stdout)
  const assignments = surveyShardAssignments(rows, 20, balancedSurveyLayout)
  const sourceShard = assignments.get('a.lean')
  const targetShard = sourceShard === 19 ? 18 : 19
  const source = join(root, `survey-${sourceShard}`, 'survey', 'results.jsonl')
  const target = join(root, `survey-${targetShard}`, 'survey', 'results.jsonl')
  const record = readFileSync(source, 'utf8').trim()
  writeFileSync(source, '')
  writeFileSync(target, record + '\n')
  const misplaced = runReport(root, cwd)
  assert.notEqual(misplaced.status, 0)
})

test('report rejects a missing shard and a mismatched shard summary', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const missingRoot = join(dir, 'missing'), missingCwd = join(dir, 'missing-out')
  mkdirSync(missingRoot); mkdirSync(missingCwd)
  setup(missingRoot, 16)
  rmSync(join(missingRoot, 'survey-15'), { recursive: true })
  const missing = runReport(missingRoot, missingCwd)
  assert.notEqual(missing.status, 0)

  const summaryRoot = join(dir, 'summary'), summaryCwd = join(dir, 'summary-out')
  mkdirSync(summaryRoot); mkdirSync(summaryCwd)
  setup(summaryRoot, 16)
  writeFileSync(join(summaryRoot, 'survey-0', 'survey', 'summary.json'), '{}')
  const summary = runReport(summaryRoot, summaryCwd)
  assert.notEqual(summary.status, 0)
})

test('report credits only reachable declarations and checks the pinned exit line', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-exit-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const root = join(dir, 'run'), cwd = join(dir, 'out')
  mkdirSync(root); mkdirSync(cwd)
  setup(root, 16)
  for (let shard = 0; shard < 16; shard++) {
    const path = join(root, `survey-${shard}`, 'inventory.json')
    const value = JSON.parse(readFileSync(path, 'utf8'))
    value.rows[0].candidates = [[4, 'theorem'], [5, 'theorem'], [7, 'theorem']]
    value.rows[0].exitLine = 6
    writeFileSync(path, JSON.stringify(value))
  }
  const resultPath = join(root, 'survey-0', 'survey', 'results.jsonl')
  const records = readFileSync(resultPath, 'utf8').trim().split(/\r?\n/).map(JSON.parse)
  const record = records.find(item => item.file === 'a.lean')
  record.status = 'unreachable-batch-checked'
  record.theory = 'Survey0'
  record.possibleDeclarations = 3
  record.sources = [[4, 'sample'], [5, 'other']]
  record.mapping = ['l0 sample #[] true', 'l2 other #[] true']
  record.unreachable = [{ line: 7, kind: 'theorem', reason: 'after-#exit', exitLine: 6, name: 'hidden' }]
  const surveyDir = join(root, 'survey-0', 'survey')
  const block0 = `lemma l0: True by simp\nML \\<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\\<close>\n`
  const block2 = `lemma l2: True by simp\nML \\<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\\<close>\n`
  const header = 'theory Survey0 imports Main\n\n'
  writeFileSync(join(surveyDir, 'Survey0.thy'), header + block0 + block2 + 'end\n')
  writeFileSync(join(surveyDir, 'Survey0P0.thy'), 'theory Survey0P0 imports Main\n\n' + block0 + block2 + 'end\n')
  record.parts = [{ name: 'Survey0P0', status: 'batch-checked', map: record.mapping }]
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(root, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'unreachable-batch-checked': 1 }))
  const valid = runReport(root, cwd)
  assert.equal(valid.status, 0, valid.stderr || valid.stdout)
  const coverage = JSON.parse(readFileSync(join(cwd, 'coverage.json'), 'utf8'))
  assert.equal(coverage.files.find(item => item.file === 'a.lean').unreachableCount, 1)
  assert.equal(coverage.files.find(item => item.file === 'a.lean').proofGuided, 2)

  record.status = 'exit-not-honored'
  record.sources = [[7, 'hidden']]
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(root, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'exit-not-honored': 1 }))
  const leakedOut = join(dir, 'leaked-out')
  mkdirSync(leakedOut)
  const leaked = runReport(root, leakedOut)
  assert.equal(leaked.status, 0, leaked.stderr || leaked.stdout)

  record.status = 'unreachable-batch-checked'
  record.sources = [[4, 'sample'], [5, 'other']]
  record.unreachable[0].exitLine = 5
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  const forgedOut = join(dir, 'forged-out')
  mkdirSync(forgedOut)
  const forged = runReport(root, forgedOut)
  assert.notEqual(forged.status, 0)
})

test('report verifies diagnostic exclusions without crediting their declarations', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-guarded-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const root = join(dir, 'run'), cwd = join(dir, 'out')
  mkdirSync(root); mkdirSync(cwd)
  setup(root, 16)
  const diagnostics = [
    { line: 5, kind: 'theorem', guardedBy: 4, outcome: 'expected-error', expectedError: 'reserved name' },
    { line: 6, kind: 'example', guardedBy: 5, outcome: 'guarded-unverified', guardMode: '#guard_msgs (drop error) in' }
  ]
  for (let shard = 0; shard < 16; shard++) {
    const path = join(root, `survey-${shard}`, 'inventory.json')
    const value = JSON.parse(readFileSync(path, 'utf8'))
    value.rows[0].candidates = [[4, 'theorem'], [5, 'theorem'], [6, 'example']]
    value.rows[0].guardedDiagnostics = diagnostics
    writeFileSync(path, JSON.stringify(value))
  }
  const resultPath = join(root, 'survey-0', 'survey', 'results.jsonl')
  const records = readFileSync(resultPath, 'utf8').trim().split(/\r?\n/).map(JSON.parse)
  const record = records.find(item => item.file === 'a.lean')
  record.status = 'partial-checked'
  record.theory = 'Survey0'
  record.possibleDeclarations = 3
  record.sources = [[4, 'sample']]
  record.mapping = ['l0 sample #[] true']
  record.guardedDiagnostics = diagnostics
  record.unresolvedDiagnostics = diagnostics
  const surveyDir = join(root, 'survey-0', 'survey')
  const block = `lemma l0: True by simp\nML \\<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\\<close>\n`
  const header = 'theory Survey0 imports Main\n\n'
  writeFileSync(join(surveyDir, 'Survey0.thy'), header + block + 'end\n')
  writeFileSync(join(surveyDir, 'Survey0P0.thy'), 'theory Survey0P0 imports Main\n\n' + block + 'end\n')
  record.parts = [{ name: 'Survey0P0', status: 'batch-checked', map: record.mapping }]
  writeFileSync(resultPath, records.map(item => JSON.stringify(item)).join('\n') + '\n')
  writeFileSync(join(root, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'partial-checked': 1 }))
  const valid = runReport(root, cwd)
  assert.equal(valid.status, 0, valid.stderr || valid.stdout)
  const coverage = JSON.parse(readFileSync(join(cwd, 'coverage.json'), 'utf8'))
  const item = coverage.files.find(row => row.file === 'a.lean')
  assert.equal(item.proofGuided, 1)
  assert.equal(item.expectedDiagnosticFailureCount, 1)
  assert.equal(item.unverifiedDiagnosticCount, 1)

  record.status = 'batch-checked'
  writeFileSync(resultPath, records.map(value => JSON.stringify(value)).join('\n') + '\n')
  writeFileSync(join(root, 'survey-0', 'survey', 'summary.json'), JSON.stringify({ 'batch-checked': 1 }))
  const falseFullDir = join(dir, 'false-full-out')
  mkdirSync(falseFullDir)
  const falseFull = runReport(root, falseFullDir)
  assert.notEqual(falseFull.status, 0)

  record.status = 'partial-checked'
  record.unresolvedDiagnostics = [diagnostics[0]]
  writeFileSync(resultPath, records.map(value => JSON.stringify(value)).join('\n') + '\n')
  const forgedDir = join(dir, 'forged-out')
  mkdirSync(forgedDir)
  const forged = runReport(root, forgedDir)
  assert.notEqual(forged.status, 0)
})
