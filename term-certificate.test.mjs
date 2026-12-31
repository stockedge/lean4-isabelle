import test from 'node:test'
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { bindCertificateToSource, renderReplayTheory, verifyCertificateBinding } from './term-certificate-e2e.mjs'

const root = process.cwd()
const sourceText = readFileSync(resolve(root, 'TermCertificateFixture.lean'), 'utf8')
const sourceCommit = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: root, encoding: 'utf8' }).trim()

function bound(name) {
  const envelope = JSON.parse(readFileSync(resolve(root, `term-certificate-${name}.json`), 'utf8'))
  return bindCertificateToSource(envelope, sourceText, sourceCommit)
}

test('Lean extraction retains source binder names and de Bruijn assumption slots', () => {
  const identity = bound('source_identity')
  const second = bound('source_second')
  assert.deepEqual(identity.atoms.map(atom => atom.sourceName), ['P', 'Q'])
  assert.deepEqual(second.assumptions.map(row => row.sourceName), ['hP', 'hQ'])
  assert.deepEqual(second.proof, { lam: { lam: { hyp: 0 } } })
  const theory = renderReplayTheory(identity, second)
  assert.match(theory, /Lam \(Lam \(Hyp 0\)\)/)
  assert.match(theory, /Hyp 1/)
  assert.match(theory, /rejects_swapped_ill_typed_reference/)
  assert.doesNotMatch(theory, /sorry|by simp|by auto/)
})

test('runner-side certificate translation rejects malformed proof ASTs', () => {
  const identity = bound('source_identity')
  const valid = bound('source_second')
  const malformed = { ...valid, proof: { lam: { lam: { app: ['hP', 'hQ'] } } } }
  assert.throws(() => renderReplayTheory(identity, malformed), /unsupported extracted proof/)
})

test('source, declaration, and expression digests bind the exported theorem to its inventory row', () => {
  const certificate = bound('source_second')
  const record = certificate.binding.inventoryRecord
  assert.equal(record.sourceName, 'source_second')
  assert.equal(record.file, 'TermCertificateFixture.lean')
  assert.match(certificate.binding.typeExprSha256, /^[0-9a-f]{64}$/)
  assert.match(certificate.binding.valueExprSha256, /^[0-9a-f]{64}$/)
  assert.equal(verifyCertificateBinding(certificate, sourceText, sourceCommit, record), true)
  const crlfBound = bindCertificateToSource({
    sourcePath: 'TermCertificateFixture.lean', sourceLine: certificate.binding.sourceLine,
    certificate: JSON.parse(readFileSync(resolve(root, 'term-certificate-source_second.json'), 'utf8')).certificate
  }, sourceText.replaceAll('\r\n', '\n').replaceAll('\n', '\r\n'), sourceCommit)
  assert.equal(crlfBound.binding.sourceFileSha256, certificate.binding.sourceFileSha256)
})

test('tampered unrelated theorem, source metadata, and assumption slot fail binding verification', () => {
  const certificate = bound('source_second')
  const record = certificate.binding.inventoryRecord
  const unrelated = { ...certificate, conclusion: { atom: 0 }, proof: { lam: { lam: { hyp: 1 } } } }
  const wrongName = { ...certificate, sourceName: 'source_identity' }
  const wrongPath = { ...certificate, binding: { ...certificate.binding, sourcePath: 'other.lean' } }
  const wrongLine = { ...certificate, binding: { ...certificate.binding, sourceLine: record.line + 1 } }
  const wrongHash = { ...certificate, binding: { ...certificate.binding, sourceFileSha256: '0'.repeat(64) } }
  const wrongSlot = { ...certificate, assumptions: certificate.assumptions.map((row, i) =>
    i === 1 ? { ...row, sourceIndex: 0 } : row), proof: { lam: { lam: { hyp: 1 } } } }
  for (const mutated of [unrelated, wrongName, wrongPath, wrongLine, wrongHash, wrongSlot])
    assert.throws(() => verifyCertificateBinding(mutated, sourceText, sourceCommit, record), /binding verification|inventory record|digest mismatch/)
})
