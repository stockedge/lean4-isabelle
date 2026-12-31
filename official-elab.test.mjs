import test from 'node:test'
import assert from 'node:assert/strict'
import {
  PINNED_OFFICIAL_ELAB_COMMIT,
  isTrustedOfficialElabFile,
  isTrustedOfficialElabHash,
  officialElabFixtureHash,
  trustedOfficialElabFiles
} from './official-elab.mjs'

test('official elab mode is limited to the pinned fixture allowlist and exact source hashes', () => {
  const file = 'tests/elab/grind_mon_order.lean'
  const hash = officialElabFixtureHash(file)
  assert.equal(hash, '8c6499deef187caf508f5d15d64ea09d2707e4f090a817ca287f27c1312a3ab0')
  assert.equal(trustedOfficialElabFiles().length, 7)
  assert.equal(isTrustedOfficialElabHash({ file, sourceHash: hash,
    revision: PINNED_OFFICIAL_ELAB_COMMIT, clean: true, enabled: true }), true)
  assert.equal(isTrustedOfficialElabHash({ file, sourceHash: hash,
    revision: PINNED_OFFICIAL_ELAB_COMMIT, clean: true }), false)
  assert.equal(isTrustedOfficialElabHash({ file, sourceHash: '0'.repeat(64),
    revision: PINNED_OFFICIAL_ELAB_COMMIT, clean: true, enabled: true }), false)
  assert.equal(isTrustedOfficialElabHash({ file: 'tests/elab/other.lean', sourceHash: hash,
    revision: PINNED_OFFICIAL_ELAB_COMMIT, clean: true, enabled: true }), false)
  assert.equal(isTrustedOfficialElabHash({ file, sourceHash: hash,
    revision: '0'.repeat(40), clean: true, enabled: true }), false)
  assert.equal(isTrustedOfficialElabHash({ file, sourceHash: hash,
    revision: PINNED_OFFICIAL_ELAB_COMMIT, clean: false, enabled: true }), false)
  assert.equal(isTrustedOfficialElabFile({ file, source: 'altered source bytes',
    revision: PINNED_OFFICIAL_ELAB_COMMIT, clean: true, enabled: true }), false)
})
