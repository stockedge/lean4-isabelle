import test from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, mkdirSync, writeFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { selectFixtures, verifyFocusedResult } from './focused.mjs'

const inventory = { rows: [
  { file: 'tests/elab/alpha.lean', candidates: [[2, 'theorem']] },
  { file: 'tests/elab/beta.lean', candidates: [] },
  { file: 'doc/examples/example.lean', candidates: [[8, 'example']] }
] }

test('accepts exact candidate paths from inventory', () => {
  assert.deepEqual(selectFixtures('tests/elab/alpha.lean\ndoc/examples/example.lean', inventory).map(item => item.path),
    ['tests/elab/alpha.lean', 'doc/examples/example.lean'])
})

test('preserves a nonzero global candidate index in the theory name check', t => {
  const selected = selectFixtures('doc/examples/example.lean', inventory)[0]
  assert.equal(selected.index, 1)
  const root = mkdtempSync(join(tmpdir(), 'focused-check-'))
  t.after(() => rmSync(root, { recursive: true, force: true }))
  mkdirSync(join(root, 'survey'))
  const guard = 'ML \\<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\\<close>'
  writeFileSync(join(root, 'survey', 'Survey1.thy'), `theory Survey1 imports Main\n\nlemma l0: True by simp\n${guard}\nend\n`)
  const record = {
    file: selected.path, status: 'batch-checked', possibleDeclarations: 1,
    sources: [[8, 'sample']], missing: [], rejected: [], programs: [],
    theory: 'Survey1', mapping: ['l0 sample #[] true'],
    parts: [{ name: 'Survey1', status: 'batch-checked', map: ['l0 sample #[] true'] }]
  }
  const checked = verifyFocusedResult(JSON.stringify(record) + '\n', selected, root)
  assert.equal(checked.ok, true)
  assert.equal(checked.verified, 1)
})

test('missing result data is rejected', () => {
  const selected = selectFixtures('tests/elab/alpha.lean', inventory)[0]
  assert.match(verifyFocusedResult('', selected, '.').reason, /expected one result record, found 0/)
})

test('rejects substring matches, unknown paths and non-candidate fixtures', () => {
  assert.throws(() => selectFixtures('alpha.lean', inventory), /not in the pinned Lean inventory/)
  assert.throws(() => selectFixtures('tests/elab/beta.lean', inventory), /no theorem candidates/)
  assert.throws(() => selectFixtures('../tests/elab/alpha.lean', inventory), /invalid repository-relative/)
  const ambiguous = { rows: [...inventory.rows, { file: 'tests/elab/alpha.lean-extra', candidates: [[3, 'theorem']] }] }
  assert.throws(() => selectFixtures('tests/elab/alpha.lean', ambiguous), /match exactly one inventory entry/)
})

test('rejects empty, duplicate and oversized selections', () => {
  assert.throws(() => selectFixtures('', inventory), /at least one/)
  assert.throws(() => selectFixtures('tests/elab/alpha.lean\ntests/elab/alpha.lean', inventory), /unique/)
  assert.throws(() => selectFixtures('a\nb', inventory, 1), /at most 1/)
})
