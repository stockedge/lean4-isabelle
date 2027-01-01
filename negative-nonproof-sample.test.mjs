import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { buildPinnedNegativeNonproofAudit, proofHoleDependenciesFromNegativeInventory,
  PINNED_COMMIT } from './pinned-negative-nonproof-audit.mjs'
import { buildPinned4086NegativeSample } from './negative-nonproof-sample.mjs'

const upstreamRoot = resolve(process.env.UPSTREAM_ROOT || '../upstream')
const inventoryPath = resolve('reports/negative-inventory-52734356523.json')
const negativeInventory = JSON.parse(readFileSync(inventoryPath, 'utf8'))
const source = readFileSync(resolve(upstreamRoot, 'tests/elab/4086.lean'), 'utf8')
const sourceHash = createHash('sha256').update(source).digest('hex')
const sha = value => createHash('sha256').update(value).digest('hex')

test('real pinned 4086 sample classifies only exact survey-mapped sorryAx declarations', () => {
  const report = buildPinned4086NegativeSample({ upstreamRoot, negativeInventory })
  assert.equal(report.upstreamCommit, PINNED_COMMIT)
  assert.equal(report.candidateCount, 4)
  assert.deepEqual(report.counts, {
    'kernel-proof-hole-dependency': 4,
    'official-negative-fixture': 0,
    'typed-non-proposition': 0,
    unclassified: 0
  })
  assert.equal(report.proofCredit, 0)
  assert.equal(report.coverageAdjustment, 0)
  assert.equal(report.evidenceGeneration.typedNonPropositionEvidenceUsed, false)
  assert.equal(report.evidenceGeneration.fileLevelEvidenceUsed, false)
})

test('negative evidence for one line in a file does not classify sibling candidates', () => {
  const records = negativeInventory.records.filter(row => row.file === 'tests/elab/4086.lean' && row.name === 'SurveyExample1')
  const inventory = { summary: { commit: PINNED_COMMIT, all: { files: 1, withCandidates: 1, declarations: 4 } },
    rows: [{ file: 'tests/elab/4086.lean', candidates: [[12, 'theorem'], [17, 'example'],
      [24, 'example'], [34, 'example']] }] }
  const reducedNegativeInventory = { ...negativeInventory, records }
  const readSource = file => file === 'tests/elab/4086.lean' ? source : null
  const proofHoleDependencies = proofHoleDependenciesFromNegativeInventory({ inventory,
    negativeInventory: reducedNegativeInventory, readSource })
  const report = buildPinnedNegativeNonproofAudit({ inventory, upstreamCommit: PINNED_COMMIT,
    readSource, proofHoleDependencies })
  assert.deepEqual(report.counts, {
    'kernel-proof-hole-dependency': 1,
    'official-negative-fixture': 0,
    'typed-non-proposition': 0,
    unclassified: 3
  })
  assert.equal(report.records.find(row => row.line === 17).classification, 'kernel-proof-hole-dependency')
  for (const line of [12, 24, 34]) assert.equal(report.records.find(row => row.line === line).classification, 'unclassified')
})

test('typed non-proposition evidence requires matching raw declaration and global type ASTs', () => {
  const valueSource = 'example : Nat := 1\n'
  const file = 'tests/elab/typed-value.lean'
  const valueHash = sha(valueSource)
  const inventory = { summary: { commit: PINNED_COMMIT, all: { files: 1, withCandidates: 1, declarations: 1 } },
    rows: [{ file, sourceSha256: valueHash, candidates: [[1, 'example']] }] }
  const readSource = path => path === file ? valueSource : null
  const base = { file, line: 1, kind: 'example', upstreamCommit: PINNED_COMMIT,
    candidateSourceSha256: valueHash }
  const legacyReport = buildPinnedNegativeNonproofAudit({ inventory, upstreamCommit: PINNED_COMMIT, readSource,
    typedNonPropositions: [{ ...base, isProposition: false, type: 'Nat', sort: 'Type',
      probe: 'Lean.Meta.inferType', probeRunId: '900001', probeArtifactSha256: 'd'.repeat(64),
      declarationName: 'SurveyExample1' }] })
  assert.equal(legacyReport.records[0].classification, 'unclassified')
  const report = buildPinnedNegativeNonproofAudit({ inventory, upstreamCommit: PINNED_COMMIT, readSource,
    typedNonPropositions: [{ ...base, schema: 'pinned-explicit-example-result-v1',
      declarationName: 'SurveyExample1', sourceTypeName: 'Nat', exprSchema: 'strict-raw-expr-v1',
      declarationTypeRawJson: '{"kind":"const","name":"Nat","levels":[]}', constantName: 'Nat',
      constantTypeRawJson: '{"kind":"sort","level":{"kind":"succ","of":{"kind":"zero"}}}' }] })
  assert.equal(report.records[0].classification, 'typed-non-proposition')
  assert.equal(report.proofCredit, 0)
  assert.equal(report.coverageAdjustment, 0)
})
