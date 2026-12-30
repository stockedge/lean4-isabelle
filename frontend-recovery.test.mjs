import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { planFrontendRecovery, verifiedRecoveryCount } from './frontend-recovery.mjs'

const digest = text => createHash('sha256').update(text).digest('hex')

test('parser error in notation or shadowing context keeps the unchanged source uncredited', () => {
  const source = [
    'namespace N',
    'local infixl:65 " ⊗ " => Nat.add',
    'def shadowed : Nat := 7',
    'theorem bad : False := by omega',
    'theorem later : shadowed ⊗ 1 = 8 := by omega',
    'end N', ''
  ].join('\n')
  const row = { file: 'tests/lean/recovery-fixture.lean', status: 'parse-error',
    parseErrorCount: 1, parseErrors: [{ line: 2, message: 'parser context unavailable' }], candidates: [
    { line: 4, column: 0, kind: 'theorem' }, { line: 5, column: 0, kind: 'theorem' }
  ] }
  const plan = planFrontendRecovery({ file: row.file, source, parserRow: row })
  assert.deepEqual(plan.lines, [4, 5])
  assert.equal(plan.status, 'parser-row-has-errors')
  assert.equal(plan.sourceHash, digest(source))
  assert.equal(plan.sourceBytes, Buffer.byteLength(source))
  assert.match(source, /local infixl:65/)
  assert.match(source, /def shadowed/)
  assert.equal(verifiedRecoveryCount({ plan, frontend: { frontendHasErrors: true, environmentAvailable: true },
    sourceAccounting: [{ line: 4, accounted: true }, { line: 5, accounted: true }],
    sources: [{ line: 4, name: 'N.bad' }, { line: 5, name: 'N.later' }],
    mapRows: [{ id: 'l0', name: 'N.bad' }, { id: 'l1', name: 'N.later' }],
    oracle: { ok: true, guarded: ['l0', 'l1'] }, isabelle: { passed: true } }), 0)
})

test('negative and interactive fixtures are explicit non-runnable exclusions', () => {
  const source = 'theorem x : True := by trivial\n'
  const candidates = [{ line: 1, column: 0, kind: 'theorem' }]
  assert.equal(planFrontendRecovery({ file: 'tests/elab_fail/1007.lean', source,
    parserRow: { file: 'tests/elab_fail/1007.lean', candidates } }).status, 'excluded-negative-suite')
  assert.equal(planFrontendRecovery({ file: 'tests/server_interactive/cancellation_par.lean', source,
    parserRow: { file: 'tests/server_interactive/cancellation_par.lean', candidates } }).status,
    'interactive-harness-required')
})

test('guarded diagnostics and ambiguous same-line declarations receive no recovery line', () => {
  const source = [
    '#guard_msgs in',
    'theorem guarded : True := by trivial',
    'theorem first : True := by trivial; theorem second : True := by trivial', ''
  ].join('\n')
  const file = 'tests/elab/recovery.lean'
  const plan = planFrontendRecovery({ file, source, parserRow: { file, status: 'parsed', candidates: [
    { line: 2, column: 0, kind: 'theorem' },
    { line: 3, column: 0, kind: 'theorem' }, { line: 3, column: 39, kind: 'theorem' }
  ] } })
  assert.deepEqual(plan.lines, [])
  assert.equal(plan.candidates.find(row => row.line === 2).reason, 'guarded-outcome-unverified')
  assert.equal(plan.candidates.find(row => row.line === 3).reason, 'ambiguous-same-line-declarations')
})

test('recovery credit requires failed original frontend, exact mapping, oracle guard and Isabelle pass', () => {
  const plan = { status: 'eligible-for-partial-frontend', lines: [12], candidates: [{ line: 12, count: 1 }] }
  const base = { plan, frontend: { frontendHasErrors: true, environmentAvailable: true },
    sourceAccounting: [{ line: 12, expected: 1, actual: 1, accounted: true }],
    sources: [{ line: 12, name: 'Demo.ok' }], mapRows: [{ id: 'l0', name: 'Demo.ok' }],
    oracle: { ok: true, guarded: ['l0'] }, isabelle: { passed: true } }
  assert.equal(verifiedRecoveryCount(base), 1)
  assert.equal(verifiedRecoveryCount({ ...base, frontend: { frontendHasErrors: false, environmentAvailable: true } }), 0)
  assert.equal(verifiedRecoveryCount({ ...base, rejected: ['Demo.ok'] }), 0)
  assert.equal(verifiedRecoveryCount({ ...base, oracle: { ok: false } }), 0)
  assert.equal(verifiedRecoveryCount({ ...base, isabelle: { passed: false } }), 0)
  assert.equal(verifiedRecoveryCount({ ...base, sourceAccounting: [{ accounted: false }] }), 0)
  assert.equal(verifiedRecoveryCount({ ...base, sources: [{ line: 12, name: 'Demo.ok' }, { line: 12, name: 'Demo.ok' }] }), 0)
})

test('a proven line can be credited while rejected and missing sibling lines remain unverified', () => {
  const plan = { status: 'eligible-for-partial-frontend', lines: [10, 11, 12], candidates: [
    { line: 10, count: 1 }, { line: 11, count: 1 }, { line: 12, count: 1 }
  ] }
  const count = verifiedRecoveryCount({ plan,
    frontend: { frontendHasErrors: true, environmentAvailable: true },
    sourceAccounting: [
      { line: 10, expected: 1, actual: 1, accounted: true },
      { line: 11, expected: 1, actual: 1, accounted: true },
      { line: 12, expected: 1, actual: 0, accounted: false }
    ],
    sources: [{ line: 10, name: 'Demo.ok' }, { line: 11, name: 'Demo.bad' }],
    mapRows: [{ id: 'l0', name: 'Demo.ok' }], rejected: ['Demo.bad'],
    oracle: { ok: true, guarded: ['l0'] }, isabelle: { passed: true }
  })
  assert.equal(count, 1)
})

test('duplicate source names and reused Isabelle ids cannot receive credit', () => {
  const plan = { status: 'eligible-for-partial-frontend', lines: [10, 11], candidates: [
    { line: 10, count: 1 }, { line: 11, count: 1 }
  ] }
  const base = { plan, frontend: { frontendHasErrors: true, environmentAvailable: true },
    sourceAccounting: [{ line: 10, accounted: true }, { line: 11, accounted: true }],
    sources: [{ line: 10, name: 'Demo.same' }, { line: 11, name: 'Demo.other' }],
    oracle: { ok: true, guarded: ['l0', 'l1'] }, isabelle: { passed: true } }
  assert.equal(verifiedRecoveryCount({ ...base,
    mapRows: [{ id: 'l0', name: 'Demo.same' }, { id: 'l0', name: 'Demo.other' }] }), 0)
  assert.equal(verifiedRecoveryCount({ ...base,
    sources: [{ line: 10, name: 'Demo.same' }, { line: 11, name: 'Demo.same' }],
    mapRows: [{ id: 'l0', name: 'Demo.same' }, { id: 'l1', name: 'Demo.same' }] }), 0)
})
