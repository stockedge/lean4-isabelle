import test from 'node:test'
import assert from 'node:assert/strict'
import { classifyRun, codeOnly, hasGuardMsgs, safeFixturePath } from './negative-suite.mjs'

test('detects Lean guard directives in code, not comments or strings', () => {
  assert.equal(hasGuardMsgs('-- #guard_msgs in a comment\n#check Nat'), false)
  assert.equal(hasGuardMsgs('def s := "#guard_msgs"'), false)
  assert.equal(hasGuardMsgs('/- outer /- #guard_msgs -/ comment -/\n#guard_msgs in\n#check Nat'), true)
})

test('strips nested comments without losing newlines or code', () => {
  const code = codeOnly('a /- x\n/- y -/ z -/ b')
  assert.match(code, /^a\s+\n\s+b$/)
})

test('accepts only repository-relative elab_fail Lean fixture paths', () => {
  assert.equal(safeFixturePath('tests/elab_fail/reject.lean'), true)
  for (const path of ['tests/elab/ok.lean', 'tests/elab_fail/../ok.lean',
    'tests/elab_fail\\reject.lean', '/tests/elab_fail/reject.lean', 'tests/elab_fail/no.txt'])
    assert.equal(safeFixturePath(path), false, path)
})

test('only successful Lean runs with guarded expectations are checked', () => {
  assert.deepEqual(classifyRun({ guarded: false, status: 0 }),
    { status: 'unsupported', reason: 'no-code-guard_msgs' })
  assert.deepEqual(classifyRun({ guarded: true, status: 0 }),
    { status: 'checked', reason: 'guarded-diagnostics-matched' })
  assert.equal(classifyRun({ guarded: true, status: 1 }).status, 'failed')
  assert.equal(classifyRun({ guarded: true, status: null, error: { code: 'ETIMEDOUT' } }).status, 'timeout')
  assert.equal(classifyRun({ guarded: true, status: null, error: { code: 'ENOENT' } }).status, 'runner-error')
})
