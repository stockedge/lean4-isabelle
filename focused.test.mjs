import test from 'node:test'
import assert from 'node:assert/strict'
import { selectFixtures } from './focused.mjs'

const inventory = { rows: [
  { file: 'tests/elab/alpha.lean', candidates: [[2, 'theorem']] },
  { file: 'tests/elab/beta.lean', candidates: [] },
  { file: 'doc/examples/example.lean', candidates: [[8, 'example']] }
] }

test('accepts exact candidate paths from inventory', () => {
  assert.deepEqual(selectFixtures('tests/elab/alpha.lean\ndoc/examples/example.lean', inventory).map(row => row.file),
    ['tests/elab/alpha.lean', 'doc/examples/example.lean'])
})

test('rejects substring matches, unknown paths and non-candidate fixtures', () => {
  assert.throws(() => selectFixtures('alpha.lean', inventory), /not in the pinned Lean inventory/)
  assert.throws(() => selectFixtures('tests/elab/beta.lean', inventory), /no theorem candidates/)
  assert.throws(() => selectFixtures('../tests/elab/alpha.lean', inventory), /invalid repository-relative/)
})

test('rejects empty, duplicate and oversized selections', () => {
  assert.throws(() => selectFixtures('', inventory), /at least one/)
  assert.throws(() => selectFixtures('tests/elab/alpha.lean\ntests/elab/alpha.lean', inventory), /unique/)
  assert.throws(() => selectFixtures('a\nb', inventory, 1), /at most 1/)
})
