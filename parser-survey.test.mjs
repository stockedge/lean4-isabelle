import test from 'node:test'
import assert from 'node:assert/strict'
import { additiveCoverageGate, auditGuidedLetUnfolding, auditOracleGuards, classifyLineGroups, classifyNoNamedTheorems,
  additionsForCohort, expectedLineCounts, prepareParserSurveyInput, validateSelectedSources } from './parser-survey.mjs'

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

test('rewrites only selected examples and preserves an existing noncomputable modifier', () => {
  const source = 'example : True := True.intro\n#guard_msgs in noncomputable example : Nat := by exact 1\n'
  const exampleColumn = source.split('\n')[1].indexOf('example')
  const output = prepareParserSurveyInput(source, [
    { line: 1, column: 0, kind: 'example' }, { line: 2, column: exampleColumn, kind: 'example' }
  ], [2])
  assert.equal(output, 'example : True := True.intro\n#guard_msgs in noncomputable def SurveyExample1 : Nat := by exact 1\n')
})

test('preserves the partial modifier without adding an incompatible noncomputable modifier', () => {
  const source = 'partial example : Nat := 1\n'
  const output = prepareParserSurveyInput(source, [{ line: 1, column: 8, kind: 'example' }], [1])
  assert.equal(output, 'partial def SurveyExample1 : Nat := 1\n')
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

test('requires Let_def before guided disjunction steps while keeping the statement unchanged', () => {
  const statement = 'lemma l15: "(let x0 = 1 in True ∨ 0 < x0)"'
  const good = `theory T imports Main begin\n${statement}\n  unfolding Let_def\n  apply (rule disjI1)\n  apply (rule TrueI)\n  done\nend\n`
  assert.deepEqual(auditGuidedLetUnfolding(good), { checked: ['l15'], missing: [], ok: true })
  assert.deepEqual(auditGuidedLetUnfolding(good, { requireGuidedLet: true }),
    { checked: ['l15'], missing: [], ok: true })
  assert.equal(good.includes(statement), true)
  const absent = good.replace('  unfolding Let_def\n', '')
  assert.deepEqual(auditGuidedLetUnfolding(absent), { checked: [], missing: ['l15'], ok: false })
  const late = good.replace('  unfolding Let_def\n', '').replace('  done\n', '  unfolding Let_def\n  done\n')
  assert.deepEqual(auditGuidedLetUnfolding(late), { checked: [], missing: ['l15'], ok: false })
  const absentFromExpectedFixture = 'theory T imports Main begin\nlemma l0: "True" by simp\nend\n'
  assert.deepEqual(auditGuidedLetUnfolding(absentFromExpectedFixture, { requireGuidedLet: true }),
    { checked: [], missing: ['no-guided-let-disjunction'], ok: false })
})

test('rejects empty inventories and any count below the expected additive total', () => {
  assert.equal(additiveCoverageGate({ additions: 0, verifiedAdditions: 0 }).ok, false)
  assert.equal(additiveCoverageGate({ additions: 4, verifiedAdditions: 3 }).ok, false)
  assert.equal(additiveCoverageGate({ additions: 4, verifiedAdditions: 4, rejectedFiles: 1 }).ok, false)
  assert.equal(additiveCoverageGate({ additions: 4, verifiedAdditions: 4, rejectedFiles: 0,
    nonProofFiles: 0, unconfirmedFiles: 0 }).ok, true)
})

test('classifies only a fully accounted no-theorem runner result as program or unsupported', () => {
  const sources = [{ line: 3, name: 'x' }]
  const log = 'SOURCE 3 x\nPROGRAM x\n\nuncaught exception: no named theorems\n'
  const validation = validateSelectedSources({ expected: { 3: 1 }, sources, programNames: ['x'] })
  assert.equal(classifyNoNamedTheorems({ log, validation, statementCount: 0, mapNames: [],
    rejectedNames: [], programNames: ['x'] }), 'program-only')
  const wrongCount = validateSelectedSources({ expected: { 3: 2 }, sources, programNames: ['x'] })
  assert.equal(classifyNoNamedTheorems({ log, validation: wrongCount, statementCount: 0, mapNames: [],
    rejectedNames: [], programNames: ['x'] }), null)
  assert.equal(classifyNoNamedTheorems({ log: 'Lean rejected input', validation, statementCount: 0,
    mapNames: [], rejectedNames: [], programNames: ['x'] }), null)
})

test('requires exact selected source names with one disjoint map, reject, or program result', () => {
  const expected = { 7: 2 }
  const sources = [{ line: 7, name: 'a' }, { line: 7, name: 'b' }]
  assert.equal(validateSelectedSources({ expected, sources, mapNames: ['a'], rejectedNames: ['b'] }).ok, true)
  assert.equal(validateSelectedSources({ expected, sources: [...sources, sources[0]], mapNames: ['a', 'a', 'b'] }).ok, false)
  assert.equal(validateSelectedSources({ expected, sources, mapNames: ['a'], rejectedNames: ['b'], unmappedNames: ['b'] }).ok, false)
  assert.equal(validateSelectedSources({ expected, sources, mapNames: ['a'], programNames: ['b', 'extra'] }).ok, false)
})

test('keeps the original candidate cohort separate from partial parser-error recoveries', () => {
  const inventory = { additions: [{ id: 'ParserAdd0' }], partialAdditions: [{ id: 'ParserPartialAdd0' }] }
  assert.deepEqual(additionsForCohort(inventory, 'baseline'), [{ id: 'ParserAdd0' }])
  assert.deepEqual(additionsForCohort(inventory, 'partial'), [{ id: 'ParserPartialAdd0' }])
  assert.throws(() => additionsForCohort(inventory, 'all'), /unsupported additive cohort/)
})
