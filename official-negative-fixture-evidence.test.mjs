import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { buildOfficialNegativeFixtureEvidence, verifyOfficialCtestJUnit } from './official-negative-fixture-evidence.mjs'
import { buildPinnedNegativeNonproofAudit } from './pinned-negative-nonproof-audit.mjs'

const commit = '6be762c4573d467cf3159beda61a8e74cc269a36'
const sha = value => createHash('sha256').update(value).digest('hex')
function fixture(reportOverrides = {}, expected = 'a.lean:1:8: error: type mismatch\n',
  source = 'example : False := by exact True.intro\ntheorem later : True := by trivial\n') {
  const files = new Map([
    ['tests/elab_fail/a.lean', source],
    ['tests/elab_fail/a.lean.out.expected', expected]
  ])
  const listing = Array.from({ length: 317 }, (_, index) =>
    `  Test #${index + 1}: elab_fail/${index === 0 ? 'a' : `case${index}`}.lean`).join('\n')
  const report = { commit, totalExpected: 317, totalRegistered: 317, missing: [], unexpected: [],
    ctestExitCode: 0, status: 'passed', ctestListing: listing, ...reportOverrides }
  const ctestXml = `<testsuite tests="317" failures="0" disabled="0" skipped="0">\n` +
    Array.from({ length: 317 }, (_, index) => `<testcase name="elab_fail/${index === 0 ? 'a' : `case${index}`}.lean"><system-out>${index === 0 ? expected.replaceAll('&', '&amp;').replaceAll('<', '&lt;') : ''}</system-out></testcase>`).join('\n') +
    '\n</testsuite>\n'
  const inventory = { rows: [
    { file: 'tests/elab_fail/a.lean', sourceSha256: sha(source), candidates: [[1, 'example'], [2, 'theorem']] },
    ...Array.from({ length: 316 }, (_, index) => ({ file: `tests/elab_fail/case${index + 1}.lean`, candidates: [] }))
  ] }
  return { inventory, report, reportBytes: Buffer.from(JSON.stringify(report)),
    ctestXmlBytes: Buffer.from(ctestXml), readSource: path => {
    if (!files.has(path)) throw Error('missing')
    return files.get(path)
  } }
}

test('produces evidence only for a candidate line named by pinned expected output and passed CTest', () => {
  const input = fixture({}, 'a.lean:1:8: error: type mismatch\n')
  const result = buildOfficialNegativeFixtureEvidence({ ...input, upstreamCommit: commit, ctestRunId: '52661682127' })
  assert.equal(result.length, 1)
  assert.deepEqual([result[0].file, result[0].line, result[0].kind],
    ['tests/elab_fail/a.lean', 1, 'example'])
  assert.equal(result[0].oracle, 'official-ctest')
  assert.equal(result[0].failureSourceLine, 1)
  assert.equal(result[0].failureDiagnosticStartColumn, 8)
  const classified = buildPinnedNegativeNonproofAudit({
    inventory: { summary: { commit, all: { files: 317, withCandidates: 1, declarations: 2 } },
      rows: input.inventory.rows }, upstreamCommit: commit, readSource: input.readSource,
    negativeFixtures: result
  })
  assert.equal(classified.records.find(row => row.line === 1).classification, 'official-negative-fixture')
  assert.equal(classified.records.find(row => row.line === 2).classification, 'unclassified',
    'the valid declaration in the same failing file remains a proof candidate')
})

test('does not infer candidate failure from fixture-level CTest success or a nearby diagnostic', () => {
  const nearby = fixture({}, 'a.lean:2:8: error: unrelated command\n')
  nearby.inventory.rows[0].candidates = [[1, 'example']]
  assert.deepEqual(buildOfficialNegativeFixtureEvidence({ ...nearby, upstreamCommit: commit, ctestRunId: '52661682127' }), [])
  const failed = fixture({ status: 'failed' })
  assert.throws(() => buildOfficialNegativeFixtureEvidence({ ...failed, upstreamCommit: commit,
    ctestRunId: '52661682127' }), /did not pass/)
})

test('rejects comments, quoted declaration text, same-line commands, and out-of-range diagnostics', () => {
  const cases = [
    ['-- example : False := by sorry\n', 'a.lean:1:8: error: unrelated\n'],
    ['def text := "example : False"\n', 'a.lean:1:8: error: unrelated\n'],
    ['example : True := by trivial; theorem second : True := by trivial\n',
      'a.lean:1:8: error: unrelated\n'],
    ['example : True := by trivial; #check True\n', 'a.lean:1:8: error: unrelated\n'],
    ['example : False := by exact True.intro\n', 'a.lean:1:999: error: unrelated\n']
  ]
  for (const [source, expected] of cases) {
    const input = fixture({}, expected, source)
    assert.deepEqual(buildOfficialNegativeFixtureEvidence({ ...input, upstreamCommit: commit,
      ctestRunId: '52661682127' }), [])
  }
})

test('fails closed on source, commit, report and CTest provenance drift', () => {
  const input = fixture()
  assert.throws(() => buildOfficialNegativeFixtureEvidence({ ...input, upstreamCommit: '0'.repeat(40),
    ctestRunId: '52661682127' }), /pinned upstream commit/)
  const changed = { ...input, readSource: path => path.endsWith('.out.expected')
    ? input.readSource(path) : 'example : True := by trivial\n' }
  assert.deepEqual(buildOfficialNegativeFixtureEvidence({ ...changed, upstreamCommit: commit,
    ctestRunId: '52661682127' }), [])
  assert.throws(() => buildOfficialNegativeFixtureEvidence({ ...input, upstreamCommit: commit,
    ctestRunId: 'bad' }), /CTest run provenance/)
})

test('binds candidate diagnostics to the exact successful CTest JUnit case output', () => {
  const input = fixture()
  const paths = input.inventory.rows.map(row => row.file)
  const cases = verifyOfficialCtestJUnit(input.ctestXmlBytes.toString('utf8'), paths)
  assert.equal(cases.get('elab_fail/a.lean'), 'a.lean:1:8: error: type mismatch\n')
  assert.throws(() => verifyOfficialCtestJUnit(input.ctestXmlBytes.toString('utf8'),
    paths, [{ fixtureTestName: 'elab_fail/a.lean', failureDiagnostic: 'a.lean:1:8: error: different\n' }]),
  /absent from its official CTest fixture output/)
  assert.throws(() => verifyOfficialCtestJUnit(input.ctestXmlBytes.toString('utf8'), paths.slice(1)),
    /exact pinned fixture set/)
  const failed = input.ctestXmlBytes.toString('utf8').replace('<system-out>', '<failure>failed</failure><system-out>')
  assert.throws(() => verifyOfficialCtestJUnit(failed, paths), /unsuccessful fixture case/)
})
