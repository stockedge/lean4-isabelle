import test from 'node:test'
import assert from 'node:assert/strict'
import { compareFixtureSets, expectedCtestNames, parseCtestListing, safeFixturePath } from './negative-suite.mjs'

test('selects registered elab_fail Lean files and respects upstream .no_test exclusions', () => {
  const files = [
    'tests/elab_fail/alpha.lean', 'tests/elab_fail/alpha.lean.no_test',
    'tests/elab_fail/beta.lean', 'tests/elab_fail/beta.lean.out.expected',
    'tests/elab/positive.lean', 'tests/elab_fail/readme.txt'
  ]
  assert.deepEqual(expectedCtestNames(files), ['tests/elab_fail/beta.lean'])
})

test('rejects unsafe or out-of-suite fixture paths', () => {
  assert.equal(safeFixturePath('tests/elab_fail/ok.lean'), true)
  for (const path of ['tests/elab/ok.lean', 'tests/elab_fail/../ok.lean',
    'tests/elab_fail\\ok.lean', '/tests/elab_fail/ok.lean', 'tests/elab_fail/no.txt'])
    assert.equal(safeFixturePath(path), false, path)
})

test('parses only exact official elab_fail CTest names', () => {
  const listing = `Test project C:/lean/build/stage1\n  Test #1: tests/elab_fail/1007.lean\n  Test #2: tests/elab_fail/other case\n  Test #3: tests/elab/positive.lean\n`
  assert.deepEqual(parseCtestListing(listing), [])
  const official = `Test project /lean/build/stage1\n  Test #1: elab_fail/1007.lean\n  Test #2: elab_fail/other case\n  Test #3: elab/positive.lean\n`
  assert.deepEqual(parseCtestListing(official), ['tests/elab_fail/1007.lean'])
})

test('detects missing and unexpected CTest registrations', () => {
  assert.deepEqual(compareFixtureSets(['a.lean', 'b.lean'], ['a.lean', 'extra.lean']), {
    missing: ['b.lean'], unexpected: ['extra.lean']
  })
})
