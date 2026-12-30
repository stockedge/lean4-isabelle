import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { isRecoveryProofFailure, partitionRecoveryTheory, planFrontendRecovery, verifiedRecoveryCount } from './frontend-recovery.mjs'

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
  assert.deepEqual(plan.lines, [])
  assert.equal(plan.status, 'parser-errors-present')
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

test('parser diagnostics exclude overlapping declaration spans but retain clean later commands', () => {
  const source = [
    'theorem broken : True := by',
    '  exact True.intro #bad',
    'theorem later : True := by trivial', ''
  ].join('\n')
  const file = 'tests/lean/recovery-spans.lean'
  const plan = planFrontendRecovery({ file, source, parserRow: { file, status: 'parse-error',
    parseErrorCount: 1, parseErrors: [{ line: 2, column: 18, message: 'bad token' }], candidates: [
      { line: 1, column: 0, endLine: 2, endColumn: 26, kind: 'theorem' },
      { line: 3, column: 0, endLine: 3, endColumn: 33, kind: 'theorem' }
    ] } })
  assert.deepEqual(plan.lines, [3])
  assert.equal(plan.candidates.find(row => row.line === 1).reason, 'parser-diagnostic-overlap')
  assert.equal(plan.status, 'parser-errors-present')
})

test('clean anonymous examples are eligible, while diagnostics on their own command still exclude them', () => {
  const source = [
    'example : True := by trivial',
    'example : False := by exact True.intro',
    'example (n : Nat) : n = n := rfl', ''
  ].join('\n')
  const file = 'tests/lean/recovery-examples.lean'
  const row = { file, status: 'parse-error', parseErrorCount: 1,
    parseErrors: [{ line: 2, column: 27, message: 'type mismatch' }], candidates: [
      { line: 1, column: 0, endLine: 1, endColumn: 28, kind: 'example' },
      { line: 2, column: 0, endLine: 2, endColumn: 42, kind: 'example' },
      { line: 3, column: 0, endLine: 3, endColumn: 32, kind: 'example' }
    ] }
  const plan = planFrontendRecovery({ file, source, parserRow: row })
  assert.deepEqual(plan.lines, [1, 3])
  assert.equal(plan.candidates.find(candidate => candidate.line === 2).reason, 'parser-diagnostic-overlap')
  assert.equal(plan.candidates.find(candidate => candidate.line === 3).kind, 'example')
})

test('truncated, coordinate-less, or runner-error parser rows cannot authorize recovery', () => {
  const file = 'tests/lean/incomplete-parser-row.lean'
  const source = 'theorem clean : True := by trivial\n'
  const candidate = { line: 1, column: 0, endLine: 1, endColumn: 34, kind: 'theorem' }
  for (const row of [
    { file, status: 'parse-error', parseErrorCount: 26,
      parseErrors: Array.from({ length: 25 }, (_, i) => ({ line: i + 1, column: 0 })), candidates: [candidate] },
    { file, status: 'parse-error', parseErrorCount: 1,
      parseErrors: [{ line: 1, message: 'missing coordinate' }], candidates: [candidate] },
    { file, status: 'parsed', parseErrorCount: 1,
      parseErrors: [{ line: 1, column: 1 }], candidates: [candidate] },
    { file, status: 'parse-error', parseErrorCount: 1,
      parseErrors: [{ line: 1, column: 1 }], candidates: [{ ...candidate, endLine: 0 }] },
    { file, status: 'runner-error', parseErrorCount: 0, parseErrors: [], candidates: [candidate] }
  ]) {
    const plan = planFrontendRecovery({ file, source, parserRow: row })
    assert.deepEqual(plan.lines, [])
    assert.equal(verifiedRecoveryCount({ plan, frontend: { frontendHasErrors: true, environmentAvailable: true },
      sourceAccounting: [{ line: 1, accounted: true }], sources: [{ line: 1, name: 'N.clean' }],
      mapRows: [{ id: 'l0', name: 'N.clean' }], oracle: { ok: true, guarded: ['l0'] },
      isabelle: { passed: true } }), 0)
  }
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

test('recovery credit requires a saved environment, exact mapping, oracle guard and Isabelle pass', () => {
  const plan = { status: 'eligible-for-partial-frontend', lines: [12], candidates: [{ line: 12, count: 1 }] }
  const base = { plan, frontend: { frontendHasErrors: true, environmentAvailable: true },
    sourceAccounting: [{ line: 12, expected: 1, actual: 1, accounted: true }],
    sources: [{ line: 12, name: 'Demo.ok' }], mapRows: [{ id: 'l0', name: 'Demo.ok' }],
    oracle: { ok: true, guarded: ['l0'] }, isabelle: { passed: true } }
  assert.equal(verifiedRecoveryCount(base), 1)
  assert.equal(verifiedRecoveryCount({ ...base, frontend: { frontendHasErrors: false, environmentAvailable: true } }), 1)
  assert.equal(verifiedRecoveryCount({ ...base, frontend: { frontendHasErrors: false, environmentAvailable: false } }), 0)
  assert.equal(verifiedRecoveryCount({ ...base, frontend: { environmentAvailable: true } }), 0)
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

test('split replay chunks preserve source theorem blocks byte-for-byte', () => {
  const theory = 'theory Replay imports Main begin\n' +
    'definition helper where "helper = (1::nat)"\n' +
    'lemma l0: "True" by simp\n' +
    'lemma l1: "(1::nat) = 1" by simp\n' +
    'end\n'
  const parts = partitionRecoveryTheory(theory, 1)
  assert.equal(parts.chunks.length, 2)
  assert.deepEqual(parts.chunks.flat().join(''), theory.slice(theory.indexOf('lemma l0:'))
    .replace(/\nend\s*$/, '\n'))
  assert.match(parts.header, /definition helper/)
})

test('only individually Isabelle-checked mapped declarations receive partial credit', () => {
  const plan = { status: 'eligible-for-partial-frontend', lines: [10, 11], candidates: [
    { line: 10, count: 1 }, { line: 11, count: 1 }
  ] }
  const verified = verifiedRecoveryCount({ plan,
    frontend: { frontendHasErrors: true, environmentAvailable: true },
    sourceAccounting: [{ line: 10, accounted: true }, { line: 11, accounted: true }],
    sources: [{ line: 10, name: 'Demo.first' }, { line: 11, name: 'Demo.second' }],
    mapRows: [{ id: 'l0', name: 'Demo.first' }, { id: 'l1', name: 'Demo.second' }],
    oracle: { ok: true, guarded: ['l0', 'l1'] },
    isabelle: { passed: false, checkedLemmaIds: ['l1'] }
  })
  assert.equal(verified, 1)
})

test('failed proofs and failed method application trigger bisection, while runner errors do not', () => {
  assert.equal(isRecoveryProofFailure('*** Failed to finish proof:\n*** goal (1 subgoal)'), true)
  assert.equal(isRecoveryProofFailure('Failed to apply method: blast'), true)
  assert.equal(isRecoveryProofFailure('Timeout after 180 seconds'), false)
  assert.equal(isRecoveryProofFailure('Native exception: resource exhausted'), false)
})
