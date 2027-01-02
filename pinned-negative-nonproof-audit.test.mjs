import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { buildPinnedNegativeNonproofAudit, proofHoleDependenciesFromNegativeInventory,
  explicitSorryTokenLines, PINNED_COMMIT } from './pinned-negative-nonproof-audit.mjs'

function sha(text) { return createHash('sha256').update(text).digest('hex') }
const sortOneJson = '{"kind":"sort","level":{"kind":"succ","of":{"kind":"zero"}}}'
const sourceTypeEvidence = (file, type, source) => ({
  file, line: 1, kind: 'example', upstreamCommit: PINNED_COMMIT,
  candidateSourceSha256: sha(source), schema: 'pinned-explicit-example-result-v1',
  declarationName: 'SurveyExample1', sourceTypeName: type, exprSchema: 'strict-raw-expr-v1',
  declarationTypeRawJson: JSON.stringify({ kind: 'const', name: type, levels: [] }),
  constantName: type, constantTypeRawJson: sortOneJson
})

test('lexical sorry hints ignore nested comments, strings, quoted syntax, and identifier names', () => {
  const source = [
    '-- sorry',
    '/- sorry /- nested sorry -/ sorry -/',
    'def text := "sorry"',
    'def raw := """sorry"""',
    '#check `(command| theorem quoted : True := by sorry)',
    '#check `(term| fun x => sorry)',
    'def name := sorryAx',
    'theorem actual : True := by sorry'
  ].join('\n')
  assert.deepEqual([...explicitSorryTokenLines(source)], [8])
})

function fixtureInputs() {
  const sources = new Map([
    ['tests/elab/a.lean', 'theorem explicit : True := by sorry\n'],
    ['tests/elab/b.lean', 'example : Nat := 7\n'],
    ['tests/elab/c.lean', 'example : False := by exact False.elim (by trivial)\n'],
    ['tests/elab/d.lean', 'theorem multiline : True := by\n  sorry\n'],
    ['tests/elab/e.lean', 'theorem noEvidence : True := by trivial\n'],
    ['tests/elab/f.lean', 'theorem holeEvidence : True := by sorry\n'],
    ['tests/elab/g.lean', 'example : Int := 4\n'],
    ['tests/elab_fail/negative.lean', 'example : False := by exact True.intro\n'],
    ['tests/elab_fail/negative.lean.out.expected', 'negative.lean:1:25: error: type mismatch\n']
  ])
  const inventory = {
    summary: { commit: PINNED_COMMIT, all: { files: 8, withCandidates: 8, declarations: 8 } },
    rows: [
      { file: 'tests/elab/a.lean', candidates: [[1, 'theorem']] },
      { file: 'tests/elab/b.lean', sourceSha256: sha(sources.get('tests/elab/b.lean')), candidates: [[1, 'example']] },
      { file: 'tests/elab/c.lean', candidates: [[1, 'example']] },
      { file: 'tests/elab/d.lean', candidates: [[1, 'theorem']] },
      { file: 'tests/elab/e.lean', candidates: [[1, 'theorem']], status: 'unsupported' },
      { file: 'tests/elab/f.lean', candidates: [[1, 'theorem']] },
      { file: 'tests/elab/g.lean', sourceSha256: sha(sources.get('tests/elab/g.lean')), candidates: [[1, 'example']] },
      { file: 'tests/elab_fail/negative.lean', sourceSha256: sha(sources.get('tests/elab_fail/negative.lean')), candidates: [[1, 'example']] }
    ]
  }
  const readSource = file => {
    if (!sources.has(file)) throw Error(`missing fixture source ${file}`)
    return sources.get(file)
  }
  const negativeFixtures = [{
    file: 'tests/elab_fail/negative.lean', line: 1, kind: 'example',
    upstreamCommit: PINNED_COMMIT,
    candidateSourceSha256: sha(readSource('tests/elab_fail/negative.lean')),
    fixturePath: 'tests/elab_fail/negative.lean', fixtureLine: 1,
    fixtureSha256: sha(readSource('tests/elab_fail/negative.lean')),
    fixtureTestName: 'elab_fail/negative.lean', fixtureTestStatus: 'passed',
    ctestRunId: '52734356523', ctestReportSha256: 'b'.repeat(64),
    ctestResultsXmlSha256: 'c'.repeat(64), fixtureTestOutputSha256: 'd'.repeat(64),
    status: 'passed', expectedOutcome: 'failed', oracle: 'official-ctest',
    failureSourceLine: 1, failureSourceFile: 'negative.lean',
    failureDiagnostic: 'negative.lean:1:25: error: type mismatch',
    failureDiagnosticSha256: sha('negative.lean:1:25: error: type mismatch'),
    failureDiagnosticStartColumn: 25, failureDiagnosticEndColumn: 25,
    candidateSourceLineSha256: sha('example : False := by exact True.intro'),
    expectedOutputPath: 'tests/elab_fail/negative.lean.out.expected',
    expectedOutputSha256: sha(readSource('tests/elab_fail/negative.lean.out.expected'))
  }]
  const typedNonPropositions = [
    sourceTypeEvidence('tests/elab/b.lean', 'Nat', sources.get('tests/elab/b.lean')),
    sourceTypeEvidence('tests/elab/g.lean', 'Int', sources.get('tests/elab/g.lean'))
  ]
  const negativeInventory = {
    upstreamCommit: PINNED_COMMIT, surveyRunId: '52734356523', surveyArtifactSha256: 'a'.repeat(64),
    records: [{ file: 'tests/elab/f.lean', line: 1, sourceMappingCount: 1, name: 'holeEvidence',
      rejection: 'REJECT axiom holeEvidence forbidden axiom sorryAx' }]
  }
  const proofHoleDependencies = proofHoleDependenciesFromNegativeInventory({ inventory, negativeInventory, readSource })
  return { inventory, readSource, negativeFixtures, typedNonPropositions, proofHoleDependencies, negativeInventory }
}

test('classifies only proof-hole dependencies, pinned expected-failure fixtures, and typed non-propositions', () => {
  const report = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...fixtureInputs() })
  assert.equal(report.candidateCount, 8)
  assert.equal(report.outputRecordCount, 8)
  assert.deepEqual(report.counts, {
    'kernel-proof-hole-dependency': 1,
    'official-negative-fixture': 1,
    'typed-non-proposition': 2,
    unclassified: 4
  })
  assert.equal(report.proofCredit, 0)
  assert.equal(report.coverageAdjustment, 0)
  assert.equal(report.fullyClassified, false)
  assert.equal(report.records.find(row => row.file.endsWith('/a.lean')).classification, 'unclassified',
    'a lexical source sorry without actual sorryAx evidence is not an expected negative')
  assert.equal(report.records.find(row => row.file.endsWith('/b.lean')).classification, 'typed-non-proposition')
  assert.equal(report.records.find(row => row.file.endsWith('/g.lean')).classification, 'typed-non-proposition')
  assert.equal(report.records.find(row => row.file.endsWith('/negative.lean')).classification, 'official-negative-fixture')
  assert.equal(report.records.find(row => row.file.endsWith('/c.lean')).classification, 'unclassified',
    'a different file that happens to fail is not source-mapped fixture evidence')
  assert.equal(report.records.find(row => row.file.endsWith('/d.lean')).classification, 'unclassified',
    'a later-line sorry is not attributed to the candidate start line')
  assert.equal(report.records.find(row => row.file.endsWith('/e.lean')).classification, 'unclassified',
    'an unsupported status does not become expected-negative evidence')
  assert.equal(report.records.find(row => row.file.endsWith('/f.lean')).classification, 'kernel-proof-hole-dependency')
  const typed = report.records.find(row => row.file.endsWith('/b.lean')).evidence[0]
  assert.equal(typed.declarationName, 'SurveyExample1')
  assert.equal(typed.sourceTypeName, 'Nat')
  assert.equal(typed.declarationTypeRawJson, '{"kind":"const","name":"Nat","levels":[]}')
  assert.equal(typed.constantTypeRawJson, sortOneJson)
  assert.equal(typed.probe, undefined, 'typed classification cannot rely on Lean.Meta.inferType')
})

test('classification digest is deterministic across evidence input ordering', () => {
  const inputs = fixtureInputs()
  const first = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...inputs })
  const second = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT,
    ...inputs, negativeFixtures: [...inputs.negativeFixtures].reverse(),
    typedNonPropositions: [...inputs.typedNonPropositions].reverse() })
  assert.equal(first.classificationDigest, second.classificationDigest)
})

test('adapts only exact, unique sorryAx records from the pinned negative inventory', () => {
  const inputs = fixtureInputs()
  const report = {
    ...inputs.negativeInventory,
    records: [
      ...inputs.negativeInventory.records,
      { file: 'tests/elab/f.lean', line: 1, sourceMappingCount: 2, name: 'holeEvidence',
        rejection: 'REJECT axiom holeEvidence forbidden axiom sorryAx' },
      { file: 'tests/elab/f.lean', line: 2, sourceMappingCount: 1, name: 'holeEvidence',
        rejection: 'REJECT axiom holeEvidence forbidden axiom sorryAx' },
      { file: 'tests/elab/f.lean', line: 1, sourceMappingCount: 1, name: 'other',
        rejection: 'REJECT axiom other forbidden axiom customAxiom' }
    ]
  }
  const evidence = proofHoleDependenciesFromNegativeInventory({ inventory: inputs.inventory,
    negativeInventory: report, readSource: inputs.readSource })
  assert.equal(evidence.length, 1)
  assert.equal(evidence[0].declarationName, 'holeEvidence')
})

test('rejects inventory count drift, duplicate keys, and unpinned inputs', () => {
  const inputs = fixtureInputs()
  assert.throws(() => buildPinnedNegativeNonproofAudit({ ...inputs, upstreamCommit: '0'.repeat(40) }), /upstream commit/)
  assert.throws(() => buildPinnedNegativeNonproofAudit({ ...inputs,
    inventory: { ...inputs.inventory, summary: { ...inputs.inventory.summary,
      all: { files: 8, withCandidates: 8, declarations: 9 } } }, upstreamCommit: PINNED_COMMIT }), /candidate count/)
  const duplicate = fixtureInputs()
  duplicate.inventory.rows[1].candidates.push([1, 'example'])
  duplicate.inventory.summary.all.declarations++
  assert.throws(() => buildPinnedNegativeNonproofAudit({ ...duplicate, upstreamCommit: PINNED_COMMIT }), /duplicate official candidate/)
})

test('invalid or ambiguous evidence remains unclassified', () => {
  const inputs = fixtureInputs()
  inputs.negativeFixtures[0].fixtureSha256 = '0'.repeat(64)
  inputs.typedNonPropositions[0].declarationTypeRawJson = '{"kind":"const","name":"False","levels":[]}'
  const report = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...inputs })
  assert.equal(report.records.find(row => row.file.endsWith('/b.lean')).classification, 'unclassified')
  assert.match(report.records.find(row => row.file.endsWith('/negative.lean')).independentReason, /hash does not match/)
  assert.equal(report.counts.unclassified, 6)
})

test('typed classification fails closed when Bridge raw AST or source binding is tampered', () => {
  const mutations = [
    evidence => { evidence.declarationName = 'SurveyExample2' },
    evidence => { evidence.declarationTypeRawJson = '{"kind":"const","name":"Bool","levels":[]}' },
    evidence => { evidence.constantName = 'Int' },
    evidence => { evidence.constantTypeRawJson = '{"kind":"sort","level":{"kind":"zero"}}' },
    evidence => { evidence.exprSchema = 'reprStr-v0' },
    evidence => { evidence.candidateSourceSha256 = '0'.repeat(64) }
  ]
  for (const mutate of mutations) {
    const inputs = fixtureInputs()
    mutate(inputs.typedNonPropositions[0])
    const report = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...inputs })
    const record = report.records.find(row => row.file.endsWith('/b.lean'))
    assert.equal(record.classification, 'unclassified')
    assert.match(record.independentReason, /typed evidence rejected/)
  }
})

test('stale candidate hashes and unsuccessful fixture status cannot classify a candidate', () => {
  const inputs = fixtureInputs()
  inputs.negativeFixtures[0].status = 'failed'
  inputs.typedNonPropositions[0].candidateSourceSha256 = '0'.repeat(64)
  const report = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...inputs })
  const fixtureRecord = report.records.find(row => row.file.endsWith('/negative.lean'))
  const typedRecord = report.records.find(row => row.file.endsWith('/b.lean'))
  assert.equal(fixtureRecord.classification, 'unclassified')
  assert.match(fixtureRecord.independentReason, /passed official expected-failure oracle/)
  assert.equal(typedRecord.classification, 'unclassified')
  assert.match(typedRecord.independentReason, /candidate source hash does not match/)
})

test('expected-failure fixture must identify the exact candidate line in the pinned output snapshot', () => {
  const mutations = [
    evidence => { evidence.failureSourceLine = 2 },
    evidence => { evidence.failureSourceFile = 'other.lean' },
    evidence => { evidence.failureDiagnostic = 'negative.lean:2:25: error: unrelated declaration' },
    evidence => { evidence.failureDiagnosticStartColumn = 999 },
    evidence => { evidence.expectedOutputSha256 = '0'.repeat(64) }
  ]
  for (const mutate of mutations) {
    const inputs = fixtureInputs()
    mutate(inputs.negativeFixtures[0])
    const report = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...inputs })
    const record = report.records.find(row => row.file.endsWith('/negative.lean'))
    assert.equal(record.classification, 'unclassified')
    assert.match(record.independentReason, /expected-failure evidence|expected-failure diagnostic/)
  }
  const ambiguous = fixtureInputs()
  const ambiguousSource = 'example : False := by exact True.intro; #check True\n'
  const originalReadSource = ambiguous.readSource
  ambiguous.readSource = file => file === 'tests/elab_fail/negative.lean'
    ? ambiguousSource : originalReadSource(file)
  ambiguous.negativeFixtures[0].candidateSourceSha256 = sha(ambiguousSource)
  ambiguous.negativeFixtures[0].fixtureSha256 = sha(ambiguousSource)
  ambiguous.negativeFixtures[0].candidateSourceLineSha256 = sha(ambiguousSource.trimEnd())
  const ambiguousReport = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...ambiguous })
  const ambiguousRecord = ambiguousReport.records.find(row => row.file.endsWith('/negative.lean'))
  assert.equal(ambiguousRecord.classification, 'unclassified')
  assert.match(ambiguousRecord.independentReason, /not an unambiguous declaration start/)
})

test('proof-hole dependency needs a pinned rejection record and artifact provenance', () => {
  const inputs = fixtureInputs()
  inputs.proofHoleDependencies[0].sourceMappingCount = 2
  inputs.proofHoleDependencies[0].surveyArtifactSha256 = 'not-a-hash'
  const report = buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...inputs })
  const record = report.records.find(row => row.file.endsWith('/f.lean'))
  assert.equal(record.classification, 'unclassified')
  assert.match(record.independentReason, /unique source mapping/)
})

test('rejects evidence that does not name an exact official candidate', () => {
  const inputs = fixtureInputs()
  inputs.typedNonPropositions[0].line = 2
  assert.throws(() => buildPinnedNegativeNonproofAudit({ upstreamCommit: PINNED_COMMIT, ...inputs }),
    /evidence does not match an exact official candidate key/)
})
