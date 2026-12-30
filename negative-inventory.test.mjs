import test from 'node:test'
import assert from 'node:assert/strict'
import { classifySorryRejection, sorryTokenLines } from './negative-inventory.mjs'

test('finds an explicit sorry token on the declaration line only', () => {
  const source = [
    'theorem explicit : True := by sorry',
    'theorem multiline : True := by',
    '  sorry',
    'theorem later : True := by trivial'
  ].join('\n')
  assert.deepEqual([...sorryTokenLines(source)], [1, 3])
  assert.equal(classifySorryRejection({ line: 1, source }).class, 'explicit-source-sorry-token')
  assert.equal(classifySorryRejection({ line: 2, source }).class, 'kernel-sorryAx-no-source-token-on-declaration-line')
})

test('ignores sorry text inside line comments, nested block comments and strings', () => {
  const source = [
    '-- sorry',
    '/- outer sorry /- nested sorry -/ tail -/',
    'def text := "sorry"',
    'theorem real : True := by trivial -- sorry',
    'theorem explicit : True := by sorryAx'
  ].join('\n')
  assert.deepEqual([...sorryTokenLines(source)], [])
})

test('keeps frontend-error evidence distinct from a source token', () => {
  const source = 'example : ¬¬True := by grind'
  const evidence = classifySorryRejection({ line: 1, source,
    diagnostics: [{ line: 1, outcome: 'expected-error', expectedError: 'unsolved goal' }] })
  assert.deepEqual(evidence, { class: 'kernel-sorryAx-with-same-line-frontend-diagnostic', sourceSorryOnLine: false, frontendDiagnosticOnLine: true })
  assert.equal(classifySorryRejection({ line: 1, source }).class,
    'kernel-sorryAx-no-source-token-on-declaration-line')
})

test('source sorry takes precedence when the same declaration has a diagnostic', () => {
  const evidence = classifySorryRejection({ line: 1, source: 'theorem t : True := by sorry',
    diagnostics: [{ line: 1, outcome: 'expected-error' }] })
  assert.equal(evidence.class, 'explicit-source-sorry-token')
  assert.equal(evidence.frontendDiagnosticOnLine, true)
})

test('missing source coordinates do not infer a source or frontend origin', () => {
  assert.equal(classifySorryRejection({ line: null, source: 'theorem t := by sorry' }).class,
    'source-location-unavailable')
})
