import test from 'node:test'
import assert from 'node:assert/strict'
import { hasLiteralStringPosGetCandidate } from './literal-string-pos-timeout.mjs'

test('recognizes the pinned literal String.Pos.get command shape', () => {
  const source = `example : ("abc".pos ⟨1⟩ (by decide_cbv)).get (by decide_cbv) = 'b' := by decide_cbv`
  assert.equal(hasLiteralStringPosGetCandidate(source, [1]), true)
})

test('does not extend ordinary string, dynamic, or unrelated commands', () => {
  assert.equal(hasLiteralStringPosGetCandidate(`example : "abc" = "abc" := by rfl`, [1]), false)
  assert.equal(hasLiteralStringPosGetCandidate(`example (s : String) : s.get ⟨1⟩ = 'b' := by sorry`, [1]), false)
  assert.equal(hasLiteralStringPosGetCandidate(`example : True := by trivial`, [1]), false)
  assert.equal(hasLiteralStringPosGetCandidate(`example : ("abc".pos ⟨1⟩ (by decide_cbv)).get = 'b' := by trivial\nexample : True := by trivial`, [2]), false)
})
