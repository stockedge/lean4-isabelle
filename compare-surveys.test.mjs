import test from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, mkdirSync, writeFileSync, rmSync, readFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { compareSurveyRuns } from './compare-surveys.mjs'

const rows = [
  { file: 'a.lean', candidates: [[4, 'theorem']] },
  { file: 'b.lean', candidates: [[7, 'example']] },
  { file: 'c.lean', candidates: [[8, 'theorem']] },
  { file: 'd.lean', candidates: [[2, 'theorem']] }
]
const inventory = { summary: { commit: 'synthetic' }, rows }

function setupRun(root, { missing = [], badTheory = false, malformed = false, summaries = true, inventoryOverride = inventory } = {}) {
  for (let shard = 0; shard < 4; shard++) {
    const dir = join(root, `survey-${shard}`)
    mkdirSync(join(dir, 'survey'), { recursive: true })
    writeFileSync(join(dir, 'inventory.json'), JSON.stringify(inventoryOverride))
    const resultFile = rows[shard]
    const candidate = resultFile.candidates.length > 0
    const records = []
    if (candidate && !missing.includes(resultFile.file)) {
      const isBad = badTheory && resultFile.file === 'a.lean'
      const body = `theory Survey${shard} imports Main\n\nlemma l0: True by simp\nend\n`
      const theoryName = `Survey${shard}`
      writeFileSync(join(dir, 'survey', `${theoryName}.thy`), isBad ? body.replace('True by simp', 'False by simp') : body)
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

test('verified artifacts and missing results stay distinct', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left'), right = join(dir, 'right')
  mkdirSync(left); mkdirSync(right)
  setupRun(left)
  setupRun(right, { missing: ['a.lean', 'summary-1', 'summary-2', 'summary-3'] })
  const result = compareSurveyRuns(left, right)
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
  const result = compareSurveyRuns(left, right)
  assert.equal(result.right.counts.error, 1)
  assert.equal(result.right.verifiedDeclarations, 3)
  assert.match(result.right.issues.find(issue => issue.includes('a.lean')), /checked mapping differs/)
})

test('malformed lines and mismatched inventory are reported', t => {
  const dir = mkdtempSync(join(tmpdir(), 'compare-surveys-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const left = join(dir, 'left'), right = join(dir, 'right')
  mkdirSync(left); mkdirSync(right)
  setupRun(left)
  setupRun(right, { malformed: true, inventoryOverride: { ...inventory, summary: { commit: 'other' } } })
  const result = compareSurveyRuns(left, right)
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
  const block0 = 'lemma l0: True by simp\n\n'
  const block1 = 'lemma l1: True by simp\n'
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
  const result = compareSurveyRuns(left, left)
  assert.equal(result.left.counts.mixed, 1)
  assert.equal(result.left.verifiedDeclarations, 4)
  assert.equal(result.left.unconfirmedDeclarations, 1)
})
