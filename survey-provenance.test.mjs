import test from 'node:test'
import assert from 'node:assert/strict'
import { guardedDiagnosticCases, removeGeneratedSurveyLemmas, rewriteSurveyExamples,
  separateGeneratedExtIff, surveyMapDeclarationName } from './survey-provenance.mjs'

test('rewrites noncomputable, partial, visibility, and wrapped examples without dropping modifiers', () => {
  const source = [
    'noncomputable example : Nat := 1',
    'partial example : Nat := 2',
    'public example : True := True.intro',
    '#guard_msgs (drop error) in set_option trace.foo true in example : True := True.intro'
  ].join('\n')
  const candidates = source.split('\n').map((line, i) => [i + 1, 'example'])
  assert.equal(rewriteSurveyExamples(source, candidates), [
    'noncomputable def SurveyExample1 : Nat := 1',
    'partial def SurveyExample2 : Nat := 2',
    'public noncomputable def SurveyExample3 : True := True.intro',
    '#guard_msgs (drop error) in set_option trace.foo true in noncomputable def SurveyExample4 : True := True.intro'
  ].join('\n'))
})

test('rejects a selected example line when the command cannot be found', () => {
  assert.throws(() => rewriteSurveyExamples('-- example : True := True.intro', [[1, 'example']]),
    /cannot rewrite parser example at line 1/)
})

test('keeps guarded expected-error examples as diagnostic cases instead of proof candidates', () => {
  const source = '/--\nerror: Unknown constant `MyBool.true`\n-/\n#guard_msgs in\nexample := MyBool.true\n'
  const line = source.split('\n').length - 1
  assert.deepEqual(guardedDiagnosticCases(source, [[line, 'example']]), [{ line, kind: 'example',
    guardedBy: line - 1, outcome: 'expected-error', expectedError: 'Unknown constant `MyBool.true`' }])
  assert.deepEqual(guardedDiagnosticCases('example : True := True.intro\n', [[1, 'example']]), [])
  const mixed = '/--\nerror: Invalid field `every`\n-/\n#guard_msgs in\nexample := x.every\n#guard_msgs in example := x.all\n'
  assert.deepEqual(guardedDiagnosticCases(mixed, [[5, 'example'], [6, 'example']]), [
    { line: 5, kind: 'example', guardedBy: 4, outcome: 'expected-error', expectedError: 'Invalid field `every`' },
    { line: 6, kind: 'example', guardedBy: 6, outcome: 'guarded-unverified',
      guardMode: '#guard_msgs in example := x.all' }
  ])
})

test('associates expected errors through contiguous Lean command wrappers', () => {
  const source = [
    '/-- error: cannot omit referenced section variable `α` -/',
    '#guard_msgs in',
    'variable (α : Type) in',
    'omit α in',
    'theorem t12 (a : α) : True := trivial',
    '',
    '/-- error: type of theorem `g` is not a proposition -/',
    '#guard_msgs (error) in',
    'mutual',
    'theorem f (x : Nat) : x = x := rfl',
    'theorem g (x : Nat) : Nat := x + 1',
    'end'
  ].join('\n')
  assert.deepEqual(guardedDiagnosticCases(source, [[5, 'theorem'], [10, 'theorem'], [11, 'theorem']]), [
    { line: 5, kind: 'theorem', guardedBy: 2, outcome: 'expected-error',
      expectedError: 'cannot omit referenced section variable `α`' },
    { line: 10, kind: 'theorem', guardedBy: 8, outcome: 'guarded-sibling-unverified',
      diagnosticTarget: 'g', expectedError: 'type of theorem `g` is not a proposition' },
    { line: 11, kind: 'theorem', guardedBy: 8, outcome: 'expected-error',
      expectedError: 'type of theorem `g` is not a proposition' }
  ])
  const unrelated = '#guard_msgs in set_option trace.foo true in\ntheorem after : True := True.intro\n'
  assert.deepEqual(guardedDiagnosticCases(unrelated, [[2, 'theorem']]), [])
})

test('keeps drop-error declarations explicitly unverified and does not infer success', () => {
  const source = [
    '-- upstream drops errors and trace output for this command',
    '#guard_msgs (drop error, trace) in',
    'set_option trace.grind.split true in',
    'example : True := by trivial'
  ].join('\n')
  assert.deepEqual(guardedDiagnosticCases(source, [[4, 'example']]), [{ line: 4, kind: 'example',
    guardedBy: 2, outcome: 'guarded-unverified', guardMode: '#guard_msgs (drop error, trace) in' }])
})

test('plain guard wrappers mark only their immediate declaration as unverified', () => {
  const source = [
    '#guard_msgs in',
    'example : True := by trivial',
    '',
    '#guard_msgs in #check Nat',
    'theorem afterOtherCommand : True := True.intro',
    '',
    '-- #guard_msgs in',
    'theorem afterComment : True := True.intro',
    '',
    '/-- info: expected diagnostic from the wrapped command -/',
    '#guard_msgs in',
    'example : True := by trivial'
  ].join('\n')
  assert.deepEqual(guardedDiagnosticCases(source, [[2, 'example'], [5, 'theorem'], [8, 'theorem'], [12, 'example']]), [
    { line: 2, kind: 'example', guardedBy: 1, outcome: 'guarded-unverified', guardMode: '#guard_msgs in' },
    { line: 12, kind: 'example', guardedBy: 11, outcome: 'guarded-unverified', guardMode: '#guard_msgs in' }
  ])
})

test('records only same-line ext_iff declarations as generated attribute companions', () => {
  const sources = [
    { line: 45, name: 'Eval.PartialMap.ext' },
    { line: 45, name: 'Eval.PartialMap.ext_iff' },
    { line: 46, name: 'Eval.PartialMap.user_ext_iff' },
    { line: 47, name: 'Eval.PartialMap.ext_iff' }
  ]
  const sourceText = `namespace Eval\n${'\n'.repeat(43)}@[ext] theorem PartialMap.ext : True := True.intro\n`
  const result = separateGeneratedExtIff(sources, sourceText)
  assert.deepEqual(result.sources, [sources[0], sources[2], sources[3]])
  assert.deepEqual(result.generated, [{ ...sources[1], reason: 'same-line-ext-attribute-companion',
    derivedFrom: 'Eval.PartialMap.ext' }])
  assert.deepEqual(separateGeneratedExtIff(sources).generated, [])
})

test('matches full ext declaration names, supports high and structure forms, and keeps iff false', () => {
  const sources = [
    { line: 2, name: 'Fin.zero_ext' }, { line: 2, name: 'Fin.zero_ext_iff' },
    { line: 5, name: 'Eval.PartialMap.ext' }, { line: 5, name: 'Eval.PartialMap.ext_iff' },
    { line: 7, name: 'MyUnit.ext2' }, { line: 7, name: 'MyUnit.ext2_iff' },
    { line: 8, name: 'MyUnit.ext3' }, { line: 8, name: 'MyUnit.ext3_iff' },
    { line: 9, name: 'MyStruct.ext' }, { line: 9, name: 'MyStruct.ext_iff' }
  ]
  const source = [
    'namespace Fin',
    '@[ext high] theorem zero_ext (a b : Fin 0) : True := True.intro',
    'end Fin',
    'namespace Eval',
    '@[ext] theorem PartialMap.ext : True := True.intro',
    'end Eval',
    '@[ext high] theorem MyUnit.ext2 : True := True.intro',
    '@[ext (iff := false)] theorem MyUnit.ext3 : True := True.intro',
    '@[ext] structure MyStruct where'
  ].join('\n')
  const result = separateGeneratedExtIff(sources, source)
  assert.deepEqual(result.generated.map(({ name }) => name),
    ['Fin.zero_ext_iff', 'Eval.PartialMap.ext_iff', 'MyUnit.ext2_iff', 'MyStruct.ext_iff'])
  assert.ok(result.sources.some(row => row.name === 'MyUnit.ext3_iff'))
})

test('parses the theorem name separately from its oracle list in map output', () => {
  assert.equal(surveyMapDeclarationName('l7 Eval.PartialMap.ext_iff #[propext] true'), 'Eval.PartialMap.ext_iff')
  assert.equal(surveyMapDeclarationName('l7 Eval.PartialMap.ext_iff #[Classical.choice] false'), 'Eval.PartialMap.ext_iff')
  assert.equal(surveyMapDeclarationName('l7 Eval.PartialMap.ext_iff true'), undefined)
})

test('removes generated ext_iff proof blocks from source-credit theories', () => {
  const theory = `theory Replay imports Main begin
lemma l0: "True" by simp
ML guard l0
lemma l1: "True" by simp
ML guard l1
end
`
  const map = ['l0 Eval.PartialMap.ext #[propext] true', 'l1 Eval.PartialMap.ext_iff #[propext] true']
  const result = removeGeneratedSurveyLemmas(theory, map, new Set(['Eval.PartialMap.ext_iff']))
  assert.deepEqual(result.mapLines, [map[0]])
  assert.deepEqual(result.removed, ['l1'])
  assert.equal(result.theory.includes('lemma l0:'), true)
  assert.equal(result.theory.includes('lemma l1:'), false)
  assert.throws(() => removeGeneratedSurveyLemmas(theory, ['l1 malformed true'], new Set(['Eval.PartialMap.ext_iff'])),
    /cannot account for generated survey map line/)
})
