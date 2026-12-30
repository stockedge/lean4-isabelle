import test from 'node:test'
import assert from 'node:assert/strict'
import { manifestRecoveryAccounting, recoverTimedOutManifest } from './survey-manifest-recovery.mjs'

test('timeout bisection preserves original global line ids and isolates a slow declaration', async () => {
  const calls = []
  const result = await recoverTimedOutManifest([78, 115, 167, 170], async lines => {
    calls.push(lines)
    return lines.includes(167) ? { timedOut: true } : { ok: true, value: lines.join(',') }
  }, { maxAttempts: 8, maxDurationMs: 1000, perAttemptTimeoutMs: 100, now: (() => { let n = 0; return () => n++ })() })
  assert.deepEqual(calls, [[78, 115], [167, 170], [167], [170]])
  assert.deepEqual(result.outcomes.map(x => [x.lines, x.status]), [
    [[78, 115], 'ok'], [[167], 'timeout'], [[170], 'ok']
  ])
  const accounting = manifestRecoveryAccounting([78, 115, 167, 170], result.outcomes)
  assert.equal(accounting.exact, true)
  assert.deepEqual(accounting.recovered, [78, 115, 170])
  assert.deepEqual(accounting.unresolved, [167])
})

test('retry cap leaves every unattempted input unresolved exactly once', async () => {
  const result = await recoverTimedOutManifest([10, 20, 30, 40, 50, 60], async () => ({ timedOut: true }), {
    maxAttempts: 3, maxDurationMs: 1000, perAttemptTimeoutMs: 100
  })
  assert.equal(result.attempts, 3)
  const accounting = manifestRecoveryAccounting([10, 20, 30, 40, 50, 60], result.outcomes)
  assert.equal(accounting.exact, true)
  assert.deepEqual(accounting.recovered, [])
  assert.deepEqual(accounting.unresolved.sort((a, b) => a - b), [10, 20, 30, 40, 50, 60])
})

test('a successful initial retry keeps whole manifest indices and does not invent retries', async () => {
  const result = await recoverTimedOutManifest([12, 90], async lines => ({ ok: true, value: lines }), {
    initialTimedOut: false, maxAttempts: 2, maxDurationMs: 1000
  })
  assert.equal(result.attempts, 1)
  assert.deepEqual(result.outcomes, [{ lines: [12, 90], status: 'ok', value: [12, 90] }])
})

test('accounting rejects duplicate or missing line credit', () => {
  assert.equal(manifestRecoveryAccounting([1, 2], [
    { lines: [1], status: 'ok' }, { lines: [1], status: 'ok' }
  ]).exact, false)
  assert.equal(manifestRecoveryAccounting([1, 2], [{ lines: [1], status: 'ok' }]).exact, false)
})
