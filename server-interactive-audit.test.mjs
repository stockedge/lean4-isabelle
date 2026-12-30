import test from 'node:test'
import assert from 'node:assert/strict'
import { classifyHarnessRun, CANCELLATION_FIXTURES } from './server-interactive-audit.mjs'

test('the verifier covers exactly four pinned cancellation fixtures', () => {
  assert.deepEqual(CANCELLATION_FIXTURES, [
    'tests/server_interactive/cancellation.lean',
    'tests/server_interactive/cancellation_empty_by.lean',
    'tests/server_interactive/cancellation_par.lean',
    'tests/server_interactive/cancellation_try_plain.lean'
  ])
})

test('timeout retains resource-error with no translation credit', () => {
  assert.deepEqual(classifyHarnessRun({ status: null, error: { code: 'ETIMEDOUT' }, expected: 'ok\n' }),
    { status: 'resource-error', exactOutputMatch: false, proofCredit: 0 })
  assert.deepEqual(classifyHarnessRun({ status: null, error: { code: 'ENOENT' }, expected: 'ok\n' }),
    { status: 'runner-error', exactOutputMatch: false, proofCredit: 0 })
})

test('runner output must match the unchanged expected snapshot exactly', () => {
  assert.deepEqual(classifyHarnessRun({ status: 0, stdout: 'blocked\r\n', expected: 'blocked\n' }),
    { status: 'server-runner-output-matched', exactOutputMatch: true, proofCredit: 0 })
  assert.deepEqual(classifyHarnessRun({ status: 0, stdout: 'blocked \n', expected: 'blocked\n' }),
    { status: 'harness-output-mismatch', exactOutputMatch: false, proofCredit: 0 })
  assert.deepEqual(classifyHarnessRun({ status: 0, stdout: 'blocked', stderr: '\n', expected: 'blocked\n' }),
    { status: 'server-runner-output-matched', exactOutputMatch: true, proofCredit: 0 })
  assert.deepEqual(classifyHarnessRun({ status: 0, stdout: 'blocked\nextra\n', expected: 'blocked\n' }),
    { status: 'harness-output-mismatch', exactOutputMatch: false, proofCredit: 0 })
  assert.deepEqual(classifyHarnessRun({ status: 1, stdout: 'blocked\n', expected: 'blocked\n' }),
    { status: 'harness-failed', exactOutputMatch: false, proofCredit: 0 })
  assert.deepEqual(classifyHarnessRun({ status: 0,
    stdout: '?m.17 https://lean-lang.org/doc/reference/v4.37.1/a\n',
    expected: '?m REFERENCE/a\n' }),
  { status: 'server-runner-output-matched', exactOutputMatch: true, proofCredit: 0 })
})
