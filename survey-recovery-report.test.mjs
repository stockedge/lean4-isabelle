import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { verifyRecoveryEvidence } from './survey-recovery-report.mjs'

const sourceName = 'Survey7Recovery0'
const name = `${sourceName}P0`
const theory = `theory ${sourceName} imports Main begin\nlemma l0: \"True\" by simp\nend\n`
const replay = theory.replace(`theory ${sourceName} `, `theory ${name} `)
const sourceArtifact = 'Survey7Recovery0.recovery-source'
const sourceHash = createHash('sha256').update(theory).digest('hex')
const map = ['l0 Demo.ok #[propext] false']
const files = new Map([[name, replay], [sourceName, theory], [sourceArtifact, theory]])
const readFile = key => {
  if (!files.has(key)) throw Object.assign(new Error(`missing ${key}`), { code: 'ENOENT' })
  return files.get(key)
}
const base = {
  theory: 'Survey7', status: 'manifest-recovery-checked',
  recovery: { outcomes: [{ lines: [4], status: 'ok', theory: sourceName, sourceArtifact, sourceHash }] },
  parts: [{ name, sourceTheory: sourceName, sourceArtifact, sourceHash, manifestLines: [4], status: 'batch-checked', map }],
  mapping: map, sources: [[4, 'Demo.ok']], missing: [], unresolvedDiagnostics: [], rejected: [],
  expectedLines: [4], readTheory: readFile, readArtifact: readFile
}

test('complete recovery validates exact per-chunk source and replay files', () => {
  assert.doesNotThrow(() => verifyRecoveryEvidence(base))
})

test('legacy recovery theory fallback is explicit and hash pinned', () => {
  files.delete(sourceArtifact)
  assert.throws(() => verifyRecoveryEvidence(base), /missing independent recovery source snapshot/)
  assert.doesNotThrow(() => verifyRecoveryEvidence({ ...base, allowLegacyRecoverySource: true }))
  files.set(sourceName, theory + '\n')
  assert.throws(() => verifyRecoveryEvidence({ ...base, allowLegacyRecoverySource: true }), /snapshot hash mismatch/)
  files.set(sourceName, theory)
  assert.throws(() => verifyRecoveryEvidence({ ...base, allowLegacyRecoverySource: true,
    parts: [{ ...base.parts[0], sourceArtifact: `${sourceName}Other.recovery-source` }],
    recovery: { outcomes: [{ lines: [4], status: 'ok', theory: sourceName,
      sourceArtifact: `${sourceName}Other.recovery-source`, sourceHash }] } }), /independent original output snapshot/)
  files.set(sourceArtifact, theory)
})

test('partial recovery keeps a failed manifest leaf unconfirmed and out of mapping', () => {
  const partial = {
    ...base, status: 'manifest-recovery-partial',
    recovery: { outcomes: [{ lines: [4], status: 'ok', theory: sourceName, sourceArtifact, sourceHash }, { lines: [8], status: 'timeout' }] },
    parts: [...base.parts, { name: 'Survey7Timeout1', status: 'batch-unconfirmed', map: [], manifestLines: [8] }],
    sources: [[4, 'Demo.ok']], missing: [8], expectedLines: [4, 8]
  }
  assert.doesNotThrow(() => verifyRecoveryEvidence(partial))
  assert.throws(() => verifyRecoveryEvidence({ ...partial, status: 'manifest-recovery-checked' }), /partial recovery labeled fully checked/)
})

test('tampered statements and incorrect source theory references are rejected', () => {
  files.set(name, replay.replace('by simp', 'by blast'))
  assert.throws(() => verifyRecoveryEvidence(base), /differs from its source theory/)
  files.set(name, replay)
  assert.throws(() => verifyRecoveryEvidence({ ...base, parts: [{ ...base.parts[0], sourceHash: 'bad' }] }), /independent original output snapshot/)
  files.set(sourceArtifact, theory + '\n')
  assert.throws(() => verifyRecoveryEvidence(base), /snapshot hash mismatch/)
  files.set(sourceArtifact, theory)
})

test('tampered mappings cannot be assigned to a different source or duplicate an existing source', () => {
  assert.throws(() => verifyRecoveryEvidence({ ...base,
    mapping: ['l0 Demo.other #[propext] false'],
    parts: [{ ...base.parts[0], map: ['l0 Demo.other #[propext] false'] }] }), /unique source in its manifest chunk/)
  assert.throws(() => verifyRecoveryEvidence({ ...base, sources: [[4, 'Demo.ok'], [4, 'Demo.ok']] }), /duplicate recovery source name/)
})

test('empty synthetic markers never count as checked proof coverage', () => {
  const partial = {
    ...base, status: 'manifest-recovery-partial',
    recovery: { outcomes: [{ lines: [4], status: 'ok', theory: sourceName, sourceArtifact, sourceHash }, { lines: [8], status: 'retry-cap' }] },
    parts: [...base.parts, { name: 'Survey7Timeout1', status: 'batch-unconfirmed', map: [], manifestLines: [8] }],
    sources: [[4, 'Demo.ok']], missing: [8], expectedLines: [4, 8], mapping: map
  }
  const evidence = verifyRecoveryEvidence(partial)
  assert.deepEqual(evidence.checkedRows, map)
  assert.equal(evidence.checkedRows.length, 1)
})

test('partial recovery with no checked theorem is rejected as coverage', () => {
  const noProof = {
    ...base, status: 'manifest-recovery-partial',
    recovery: { outcomes: [{ lines: [4], status: 'ok', theory: sourceName, sourceArtifact, sourceHash }] },
    parts: [{ ...base.parts[0], status: 'batch-unconfirmed' }], mapping: [], missing: [], rejected: [],
    sources: [[4, 'Demo.ok']]
  }
  assert.throws(() => verifyRecoveryEvidence(noProof), /no checked theorem/)
})
