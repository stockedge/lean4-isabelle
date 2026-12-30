import test from 'node:test'
import assert from 'node:assert/strict'
import { additiveCoverageGate, auditOracleGuards, classifyLineGroups, expectedLineCounts, prepareParserSurveyInput } from './parser-survey.mjs'

test('rewrites parser-located examples inside command wrappers and on the same line', () => {
  const source = '#guard_msgs in example : True := True.intro example : True := True.intro\n'
  const first = source.indexOf('example')
  const second = source.indexOf('example', first + 1)
  const output = prepareParserSurveyInput(source, [
    { line: 1, column: first, kind: 'example' },
    { line: 1, column: second, kind: 'example' }
  ])
  assert.equal(output, '#guard_msgs in noncomputable def SurveyExample1 : True := True.intro noncomputable def SurveyExample2 : True := True.intro\n')
})

test('rejects parser columns that do not point to an example command', () => {
  assert.throws(() => prepareParserSurveyInput('theorem t : True := True.intro', [
    { line: 1, column: 0, kind: 'example' }
  ]), /does not start at recorded column/)
})

test('keeps duplicate declarations at a single line as separate expected candidates', () => {
  assert.deepEqual(expectedLineCounts([
    { line: 7, column: 0, kind: 'example' }, { line: 7, column: 31, kind: 'theorem' }, { line: 8, column: 0, kind: 'example' }
  ], [7]), { 7: 2 })
})

test('only credits an entire source line group after its oracle-checked proof replay', () => {
  const sources = [{ line: 7, name: 'A' }, { line: 7, name: 'B' }, { line: 8, name: 'C' }]
  assert.deepEqual(classifyLineGroups({ expected: { 7: 2, 8: 1 }, sources,
    rejectedNames: [], programNames: [], isabellePassed: true }).map(row => row.lineGroupStatus), ['oracle-checked', 'oracle-checked'])
  assert.deepEqual(classifyLineGroups({ expected: { 7: 2 }, sources,
    rejectedNames: ['A'], programNames: [], isabellePassed: true })[0].lineGroupStatus, 'contains-rejected-source')
  assert.deepEqual(classifyLineGroups({ expected: { 7: 2 }, sources,
    rejectedNames: [], programNames: ['B'], isabellePassed: true })[0].lineGroupStatus, 'mixed-program-and-proof')
})

test('requires an explicit oracle guard for each emitted lemma and range obligation', () => {
  const good = `theory T imports Main begin
lemma l0: "True" by simp
lemma range_1_2: "True" by simp
ML \\ <open>if null (Thm_Deps.all_oracles @{thms l0 range_1_2}) then () else error "oracle dependency: l0"\\ <close>
end
`.replace('\\ <open>', '\\<open>').replace('\\ <close>', '\\<close>')
  assert.deepEqual(auditOracleGuards(good), { expected: 1, guarded: ['l0'], missing: [], ok: true })
  assert.deepEqual(auditOracleGuards('theory T imports Main begin\nlemma l0: "True" by simp\nend\n'),
    { expected: 1, guarded: [], missing: ['l0'], ok: false })
})

test('rejects empty inventories and any count below the expected additive total', () => {
  assert.equal(additiveCoverageGate({ additions: 0, verifiedAdditions: 0 }).ok, false)
  assert.equal(additiveCoverageGate({ additions: 4, verifiedAdditions: 3 }).ok, false)
  assert.equal(additiveCoverageGate({ additions: 4, verifiedAdditions: 4, rejectedFiles: 1 }).ok, false)
  assert.equal(additiveCoverageGate({ additions: 4, verifiedAdditions: 4, rejectedFiles: 0,
    nonProofFiles: 0, unconfirmedFiles: 0 }).ok, true)
})
