import test from 'node:test'
import assert from 'node:assert/strict'
import { removeGeneratedSurveyLemmas, rewriteSurveyExamples, separateGeneratedExtIff, surveyMapDeclarationName } from './survey-provenance.mjs'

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

test('records only same-line ext_iff declarations as generated attribute companions', () => {
  const sources = [
    { line: 45, name: 'Eval.PartialMap.ext' },
    { line: 45, name: 'Eval.PartialMap.ext_iff' },
    { line: 46, name: 'Eval.PartialMap.user_ext_iff' },
    { line: 47, name: 'Eval.PartialMap.ext_iff' }
  ]
  const sourceText = `${'\n'.repeat(44)}@[ext] theorem PartialMap.ext : True := True.intro\n`
  const result = separateGeneratedExtIff(sources, sourceText)
  assert.deepEqual(result.sources, [sources[0], sources[2], sources[3]])
  assert.deepEqual(result.generated, [{ ...sources[1], reason: 'same-line-ext-attribute-companion',
    derivedFrom: 'Eval.PartialMap.ext' }])
  assert.deepEqual(separateGeneratedExtIff(sources).generated, [])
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
