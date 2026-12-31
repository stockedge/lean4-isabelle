import { createHash } from 'node:crypto'
import { spawnSync } from 'node:child_process'

export const PINNED_OFFICIAL_ELAB_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'

const fixtures = new Map([
  ['tests/elab/library_suggestions_sine_qua_non.lean', 'c3427040734d2671463563ece10d7a319327dd7b949ff728f676cc14ea41e71f'],
  ['tests/elab/errorExplanationElab.lean', '48a93add353e7319dcecea0a19161c539c7c5ed64bfb2e52381038491c64afcd'],
  ['tests/elab/grind_mon_order.lean', '8c6499deef187caf508f5d15d64ea09d2707e4f090a817ca287f27c1312a3ab0'],
  ['tests/elab/symbolFrequency_foldRelevantConsts.lean', 'c8c1cd659de047f8127293659661f38d03c3b2678b867f94709fe91993112a3f'],
  ['tests/elab/treeMapIteratorLoop.lean', 'd5dfec27a59f7aacb8650328c267e7af1352582c390dec91be3481cbfa36efc9'],
  ['tests/elab/hasExposedBody.lean', '32b1a65211c50ff62464b2bfdda99ba71fe2492933e7faf2448929b0486fb58c'],
  ['tests/elab/grind_9825.lean', '0eac30b8ccc882633e4924e89833d19623c9995a59e899e53ee3e611b9bdfc24']
])

export function inspectOfficialElabCheckout(root) {
  const revision = spawnSync('git', ['-C', root, 'rev-parse', 'HEAD'], { encoding: 'utf8' })
  const status = spawnSync('git', ['-C', root, 'status', '--porcelain', '--untracked-files=all'], { encoding: 'utf8' })
  if (revision.error || status.error || revision.status !== 0 || status.status !== 0) {
    return { revision: '', clean: false }
  }
  return { revision: revision.stdout.trim(), clean: status.stdout.trim() === '' }
}

export function isTrustedOfficialElabFile({ file, source, revision, clean, enabled = false }) {
  const actualHash = createHash('sha256').update(Buffer.from(source, 'utf8')).digest('hex')
  return isTrustedOfficialElabHash({ file, sourceHash: actualHash, revision, clean, enabled })
}

export function isTrustedOfficialElabHash({ file, sourceHash, revision, clean, enabled = false }) {
  if (enabled !== true) return false
  const expectedHash = fixtures.get(file)
  return !!expectedHash && revision === PINNED_OFFICIAL_ELAB_COMMIT && clean && sourceHash === expectedHash
}

export function officialElabFixtureHash(file) {
  return fixtures.get(file)
}

export function trustedOfficialElabFiles() {
  return [...fixtures.keys()]
}
