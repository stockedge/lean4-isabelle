import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'

const root = process.cwd()
const sessionDir = resolve(root, 'term-certificate-session')

function run(command, args, options = {}) {
  try {
    return execFileSync(command, args, { cwd: root, encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'pipe'], shell: process.platform === 'win32', ...options })
  } catch (error) {
    const stdout = error.stdout?.toString?.() ?? ''
    const stderr = error.stderr?.toString?.() ?? ''
    throw Error(`${command} failed\n${stdout}${stderr}`)
  }
}

function digest(value) {
  return createHash('sha256').update(typeof value === 'string' ? value : JSON.stringify(value)).digest('hex')
}

function normalizeSource(text) {
  return text.replaceAll('\r\n', '\n')
}

function declarationLine(source, name) {
  const escaped = name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
  const lines = source.split(/\r?\n/)
  const matches = []
  for (let index = 0; index < lines.length; index++)
    if (new RegExp(`^\\s*(?:theorem|lemma)\\s+${escaped}\\b`).test(lines[index])) matches.push(index + 1)
  if (matches.length !== 1) throw Error(`expected one source declaration line for ${name}, found ${matches.length}`)
  return matches[0]
}

const certificatePayload = certificate => ({
  schema: certificate.schema,
  sourceName: certificate.sourceName,
  atoms: certificate.atoms,
  assumptions: certificate.assumptions,
  conclusion: certificate.conclusion,
  proof: certificate.proof,
  typeExpr: certificate.typeExpr,
  valueExpr: certificate.valueExpr
})

export function bindCertificateToSource(envelope, sourceText, sourceCommit) {
  const certificate = envelope?.certificate
  if (!certificate || typeof envelope.sourcePath !== 'string' || !Number.isSafeInteger(envelope.sourceLine) ||
      typeof certificate.sourceName !== 'string' || typeof certificate.typeExpr !== 'string' ||
      typeof certificate.valueExpr !== 'string' || typeof sourceText !== 'string' ||
      !/^[0-9a-f]{40}$/i.test(sourceCommit || ''))
    throw Error('Lean exporter envelope is missing source, declaration, or expression provenance')
  sourceText = normalizeSource(sourceText)
  const actualLine = declarationLine(sourceText, certificate.sourceName)
  if (actualLine !== envelope.sourceLine)
    throw Error(`Lean declaration range ${envelope.sourceLine} does not match source line ${actualLine}`)
  const sourceFileSha256 = digest(sourceText)
  const typeExprSha256 = digest(certificate.typeExpr)
  const valueExprSha256 = digest(certificate.valueExpr)
  const payloadSha256 = digest(certificatePayload(certificate))
  const inventoryRecord = { file: envelope.sourcePath, line: envelope.sourceLine,
    kind: 'theorem', sourceName: certificate.sourceName }
  const binding = { sourceCommit, sourcePath: envelope.sourcePath, sourceLine: envelope.sourceLine,
    sourceFileSha256, typeExprSha256, valueExprSha256, payloadSha256,
    inventoryRecord, inventoryRecordSha256: digest(inventoryRecord) }
  binding.bindingSha256 = digest(binding)
  const bound = { ...certificate, binding }
  verifyCertificateBinding(bound, sourceText, sourceCommit, inventoryRecord)
  return bound
}

export function verifyCertificateBinding(bound, sourceText, sourceCommit, expectedInventoryRecord) {
  const { binding } = bound || {}
  sourceText = normalizeSource(sourceText)
  if (!binding || binding.sourceCommit !== sourceCommit ||
      binding.sourceFileSha256 !== digest(sourceText) ||
      binding.typeExprSha256 !== digest(bound.typeExpr) ||
      binding.valueExprSha256 !== digest(bound.valueExpr) ||
      binding.payloadSha256 !== digest(certificatePayload(bound)) ||
      binding.inventoryRecordSha256 !== digest(expectedInventoryRecord) ||
      JSON.stringify(binding.inventoryRecord) !== JSON.stringify(expectedInventoryRecord))
    throw Error('certificate source or expression binding verification failed')
  const actualLine = declarationLine(sourceText, bound.sourceName)
  if (binding.sourceLine !== actualLine || binding.inventoryRecord.file !== binding.sourcePath ||
      binding.inventoryRecord.line !== actualLine || binding.inventoryRecord.sourceName !== bound.sourceName)
    throw Error('certificate declaration does not match its exact source inventory record')
  const expectedBindingDigest = digest({ ...binding, bindingSha256: undefined })
  if (binding.bindingSha256 !== expectedBindingDigest)
    throw Error('certificate binding digest mismatch')
  return true
}

function holFormula(value) {
  if (Number.isSafeInteger(value?.atom) && value.atom >= 0) return `Atom ${value.atom}`
  if (Array.isArray(value?.imp) && value.imp.length === 2)
    return `Imp (${holFormula(value.imp[0])}) (${holFormula(value.imp[1])})`
  throw Error(`unsupported extracted formula: ${JSON.stringify(value)}`)
}

function holProof(value) {
  if (Number.isSafeInteger(value?.hyp) && value.hyp >= 0) return `Hyp ${value.hyp}`
  if (value?.lam) return `Lam (${holProof(value.lam)})`
  throw Error(`unsupported extracted proof: ${JSON.stringify(value)}`)
}

function sourceLemma(certificate) {
  const formula = certificate.assumptions.reduceRight((result, assumption) =>
    ({ imp: [assumption.formula, result] }), certificate.conclusion)
  const statement = holFormula(formula)
  const term = holProof(certificate.proof)
  const name = certificate.sourceName.replaceAll('.', '_')
  return `lemma certificate_${name}: "check [] (${term}) (${statement})" by (simp add: check.simps)\n\n` +
    `lemma semantic_${name}: "holds rho (${statement})" for rho :: "nat \\<Rightarrow> bool"\n` +
    `  using checked_certificate_sound[OF certificate_${name}] .\n\n`
}

export function renderReplayTheory(identity, second) {
  if (identity.schema !== 'lean-implication-assumption-v1' || second.schema !== identity.schema)
    throw Error('unexpected certificate schema')
  if (identity.atoms.map(row => row.sourceName).join(',') !== 'P,Q' ||
      identity.assumptions.map(row => row.sourceName).join(',') !== 'hP' ||
      second.assumptions.map(row => row.sourceName).join(',') !== 'hP,hQ')
    throw Error('certificate lost exact Lean source binder names')
  const secondFormula = second.assumptions.reduceRight((result, assumption) =>
    ({ imp: [assumption.formula, result] }), second.conclusion)
  const invalid = { lam: { lam: { hyp: 1 } } }
  const text = `theory TermCertificateReplay\n  imports MinimalTermCertificate\nbegin\n\n` +
    sourceLemma(identity) + sourceLemma(second) +
    `lemma rejects_swapped_ill_typed_reference:\n` +
    `  "check [] (${holProof(invalid)}) (${holFormula(secondFormula)}) = False" by (simp add: check.simps)\n\n` +
    `ML \\<open>\n` +
    `val source_thms = [@{thm check_sound}, @{thm has_type_sound}, @{thm checked_certificate_sound},\n` +
    `  @{thm certificate_source_identity}, @{thm semantic_source_identity},\n` +
    `  @{thm certificate_source_second}, @{thm semantic_source_second},\n` +
    `  @{thm rejects_swapped_ill_typed_reference}];\n` +
    `val source_oracles = Thm_Deps.all_oracles source_thms;\n` +
    `if null source_oracles then () else error "oracle dependency in term certificate replay"\n` +
    `\\<close>\n\n` +
    `end\n`
  return text
}

export function runTermCertificateE2E() {
  const outputPaths = ['term-certificate-source_identity.json', 'term-certificate-source_second.json']
  for (const path of outputPaths) rmSync(resolve(root, path), { force: true })
  run('lean', ['TermCertificateFixture.lean'])
  for (const path of outputPaths)
    if (!existsSync(resolve(root, path))) throw Error(`Lean exporter did not write required certificate ${path}`)
  const sourceText = normalizeSource(readFileSync(resolve(root, 'TermCertificateFixture.lean'), 'utf8'))
  const sourceCommit = run('git', ['rev-parse', 'HEAD']).trim()
  const committedSource = normalizeSource(run('git', ['show', `${sourceCommit}:TermCertificateFixture.lean`]))
  if (sourceText !== committedSource)
    throw Error('checked-out Lean fixture differs from its committed source bytes after CRLF normalization')
  const identityEnvelope = JSON.parse(readFileSync(resolve(root, 'term-certificate-source_identity.json'), 'utf8'))
  const secondEnvelope = JSON.parse(readFileSync(resolve(root, 'term-certificate-source_second.json'), 'utf8'))
  for (const envelope of [identityEnvelope, secondEnvelope])
    if (envelope.sourcePath !== 'TermCertificateFixture.lean') throw Error('unexpected Lean exporter source path')
  const identity = bindCertificateToSource(identityEnvelope, sourceText, sourceCommit)
  const second = bindCertificateToSource(secondEnvelope, sourceText, sourceCommit)
  const manifest = { schema: 'lean-implication-assumption-manifest-v1', sourceCommit,
    certificates: [identity, second].map(certificate => ({ sourceName: certificate.sourceName,
      binding: certificate.binding })) }
  writeFileSync(resolve(root, 'term-certificate-bound-manifest.json'), JSON.stringify(manifest, null, 2) + '\n')
  const theory = renderReplayTheory(identity, second)
  if (theory.includes('sorry') || theory.includes('by simp') || theory.includes('by auto'))
    throw Error('generated Isabelle theory contains a proof hole or tactic reproof')
  writeFileSync(resolve(sessionDir, 'TermCertificateReplay.thy'), theory)
  const logPath = resolve(root, 'build/term-certificate-ci/runner.log')
  mkdirSync(resolve(root, 'build/term-certificate-ci'), { recursive: true })
  let output
  try {
    output = run(process.platform === 'win32' ? 'isabelle.cmd' : 'isabelle',
      ['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-D', 'term-certificate-session'],
      { maxBuffer: 8 * 1024 * 1024 })
  } catch (error) {
    writeFileSync(logPath, error instanceof Error ? error.message + '\n' : String(error) + '\n')
    throw error
  }
  writeFileSync(logPath, `isabelleExitCode=0\n${output}`)
  if (!/^Finished TermCertificate \(\d+:\d+:\d+ elapsed time(?:, .*? cpu time, factor \d+(?:\.\d+)?)?\)$/m.test(output))
    throw Error(`Isabelle did not freshly finish the TermCertificate session: ${output}`)
  return { identity, second, output, theory, manifest }
}

if (process.argv[1] && resolve(process.argv[1]) === resolve(root, 'term-certificate-e2e.mjs')) {
  try {
    const result = runTermCertificateE2E()
    console.log(JSON.stringify({
      accepted: [result.identity.sourceName, result.second.sourceName],
      rejected: ['source_second with hP/hQ reference swapped'],
      sourceNames: result.second.assumptions.map(row => row.sourceName),
      proofTerms: [result.identity.proof, result.second.proof],
      boundSource: result.manifest.certificates.map(row => ({ sourceName: row.sourceName,
        sourcePath: row.binding.sourcePath, sourceLine: row.binding.sourceLine,
        sourceFileSha256: row.binding.sourceFileSha256,
        typeExprSha256: row.binding.typeExprSha256, valueExprSha256: row.binding.valueExprSha256 })),
      noTacticReproof: true,
      isabelle: result.output.trim()
    }, null, 2))
  } catch (error) {
    console.error(error instanceof Error ? error.stack : String(error))
    process.exitCode = 1
  }
}
