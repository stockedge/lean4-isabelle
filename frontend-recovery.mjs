#!/usr/bin/env node
// Experimental recovery for files whose original Lean frontend reports errors.
// The source is copied byte-for-byte; candidates are never credited from a
// repaired or rewritten source file.
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync, mkdirSync, existsSync, rmSync } from 'node:fs'
import { delimiter, posix, resolve } from 'node:path'
import { spawnSync, execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { readFixture } from './fixture.mjs'
import { guardedDiagnosticCases, removeGeneratedSurveyLemmas, separateGeneratedExtIff } from './survey-provenance.mjs'
import { exitPosition, PINNED_COMMIT } from './parser-inventory.mjs'
import { usesVerifLakeProject, verifProjectRoot } from './verif-survey.mjs'
import { auditOracleGuards } from './parser-survey.mjs'
import { inspectOfficialElabCheckout, isTrustedOfficialElabFile } from './official-elab.mjs'

const here = fileURLToPath(new URL('.', import.meta.url))
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex')

export function planFrontendRecovery({ file, source, parserRow }) {
  if (!file || typeof source !== 'string' || !parserRow || parserRow.file !== file)
    throw Error('recovery requires an exact fixture path, source, and matching parser row')
  const candidates = parserRow.parserCandidates ?? parserRow.candidates
  if (!Array.isArray(candidates)) throw Error('parser row has no candidate array')
  if (file.startsWith('tests/elab_fail/'))
    return { file, status: 'excluded-negative-suite', sourceHash: sha256(source), sourceBytes: Buffer.byteLength(source), lines: [], candidates: [] }
  if (file.startsWith('tests/server_interactive/'))
    return { file, status: 'interactive-harness-required', sourceHash: sha256(source), sourceBytes: Buffer.byteLength(source), lines: [], candidates: [] }

  const diagnostics = guardedDiagnosticCases(source, candidates.map(c => [c.line, c.kind]))
  const parseErrors = parserRow.parseErrors ?? []
  const parseErrorCount = parserRow.parseErrorCount ?? parseErrors.length
  const trustedStatus = (parserRow.status === 'parsed' && parseErrorCount === 0) ||
    (parserRow.status === 'parse-error' && parseErrorCount > 0)
  const diagnosticsComplete = trustedStatus && Number.isSafeInteger(parseErrorCount) &&
    parseErrorCount === parseErrors.length && parseErrors.every(error =>
      Number.isSafeInteger(error?.line) && error.line > 0 &&
      Number.isSafeInteger(error?.column) && error.column >= 0)
  const diagnosticByLine = new Map(diagnostics.map(row => [row.line, row]))
  const counts = new Map()
  for (const c of candidates) counts.set(c.line, (counts.get(c.line) || 0) + 1)
  const sourceLines = source.split(/\r?\n/)
  const exit = parserRow.exitLine ?? exitPosition(source)?.line ?? null
  const excludedAfterExit = exit == null ? new Set() : new Set(candidates.filter(c => c.line > exit).map(c => c.line))
  const lineRows = [...counts.keys()].sort((a, b) => a - b).map(line => {
    const sameLine = candidates.filter(c => c.line === line)
    const diagnosticsHere = diagnostics.filter(c => c.line === line)
    const kinds = [...new Set(sameLine.map(c => c.kind))]
    let reason
    const candidate = sameLine[0]
    if (excludedAfterExit.has(line)) reason = 'after-exit-unreachable'
    else if (sameLine.length !== 1) reason = 'ambiguous-same-line-declarations'
    else if (diagnosticByLine.has(line)) reason = diagnosticsHere[0]?.outcome === 'expected-error'
      ? 'guarded-expected-error' : 'guarded-outcome-unverified'
    else if (!trustedStatus) reason = 'parser-row-status-untrusted'
    else if (!diagnosticsComplete) reason = 'parser-diagnostics-incomplete'
    else if (!validCandidateSpan(candidate)) reason = 'parser-span-invalid'
    else if (parseErrors.some(error => parserDiagnosticOverlaps(error, candidate))) reason = 'parser-diagnostic-overlap'
    else if (!['theorem', 'lemma', 'example'].includes(kinds[0])) reason = 'unsupported-candidate-kind'
    return { line, count: sameLine.length, kind: kinds[0], column: candidate?.column,
      endLine: candidate?.endLine, endColumn: candidate?.endColumn,
      sourceLine: sourceLines[line - 1] ?? null,
      eligible: !reason, ...(reason ? { reason } : {}) }
  })
  return { file, status: parserRow.status === 'parsed' ? 'eligible-for-partial-frontend' : 'parser-errors-present',
    parserStatus: parserRow.status, exitLine: exit,
    parseErrorCount,
    parseErrors, sourceHash: sha256(source), sourceBytes: Buffer.byteLength(source),
    candidates: lineRows, lines: lineRows.filter(row => row.eligible).map(row => row.line) }
}

function validCandidateSpan(candidate) {
  return Number.isSafeInteger(candidate?.line) && candidate.line > 0 &&
    Number.isSafeInteger(candidate?.column) && candidate.column >= 0 &&
    Number.isSafeInteger(candidate?.endLine) && candidate.endLine >= candidate.line &&
    Number.isSafeInteger(candidate?.endColumn) && candidate.endColumn >= 0 &&
    (candidate.endLine > candidate.line || candidate.endColumn >= candidate.column)
}

function parserDiagnosticOverlaps(error, candidate) {
  if (!Number.isSafeInteger(error?.line) || !Number.isSafeInteger(error?.column)) return true
  const start = [candidate.line, candidate.column ?? 0]
  const end = [candidate.endLine, candidate.endColumn]
  const point = [error.line, error.column]
  const compare = (a, b) => a[0] - b[0] || a[1] - b[1]
  return compare(point, start) >= 0 && compare(point, end) <= 0
}

export function verifiedRecoveryCount({ plan, frontend, sourceAccounting, sources, rejected = [],
  programs = [], unmapped = [], mapRows = [], oracle, isabelle }) {
  if (!plan || typeof frontend?.frontendHasErrors !== 'boolean' || !frontend.environmentAvailable || !oracle?.ok ||
      !(isabelle?.passed || (isabelle?.checkedLemmaIds?.length ?? 0) > 0))
    return 0
  if (!['eligible-for-partial-frontend', 'parser-errors-present'].includes(plan.status)) return 0
  const guarded = new Set(oracle.guarded || [])
  const byName = new Map()
  const sourceNameCounts = new Map()
  const idOwners = new Map()
  const checkedIds = new Set(isabelle.checkedLemmaIds ?? (isabelle.passed ? oracle.guarded : []))
  for (const row of sources) sourceNameCounts.set(row.name, (sourceNameCounts.get(row.name) || 0) + 1)
  for (const row of mapRows) {
    if (!byName.has(row.name)) byName.set(row.name, [])
    byName.get(row.name).push(row.id)
    idOwners.set(row.id, (idOwners.get(row.id) || 0) + 1)
  }
  let verified = 0
  for (const line of plan.lines) {
    const expected = plan.candidates.find(row => row.line === line)?.count
    const accounting = sourceAccounting.find(row => row.line === line)
    const lineSources = sources.filter(row => row.line === line)
    if (!accounting?.accounted || lineSources.length !== expected) continue
    if (new Set(lineSources.map(row => row.name)).size !== expected) continue
    const lineGood = lineSources.every(({ name }) => {
      const mapped = byName.get(name) || []
      const rejectedCount = rejected.filter(item => item === name).length
      const programCount = programs.filter(item => item === name).length
      const unmappedCount = unmapped.filter(item => item === name).length
      const categoryCount = mapped.length + rejectedCount + programCount + unmappedCount
      return mapped.length === 1 && guarded.has(mapped[0]) &&
        checkedIds.has(mapped[0]) && categoryCount === 1 &&
        sourceNameCounts.get(name) === 1 && idOwners.get(mapped[0]) === 1
    })
    if (lineGood) verified += expected
  }
  return verified
}

export function partitionRecoveryTheory(theory, width = 20) {
  if (!Number.isSafeInteger(width) || width < 1) throw Error('recovery chunk width must be positive')
  const pieces = theory.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
  const header = pieces.shift()
  if (!header?.startsWith('theory Replay imports ')) throw Error('recovery theory has an unexpected header')
  const blocks = pieces.filter(block => /^lemma l\d+:/m.test(block))
  if (blocks.length !== (theory.match(/^lemma l\d+:/gm) || []).length)
    throw Error('recovery theory contains unaccounted material between lemma blocks')
  return { header, blocks, chunks: Array.from({ length: Math.ceil(blocks.length / width) }, (_, index) =>
    blocks.slice(index * width, (index + 1) * width)) }
}

function recoverySummary(results) {
  return { files: results.length,
    frontendErrors: results.filter(row => row.frontend?.frontendHasErrors).length,
    parserDiagnostics: results.reduce((count, row) => count + (row.parseErrorCount || 0), 0),
    parserCandidates: results.reduce((count, row) => count + row.candidates.reduce((n, candidate) => n + candidate.count, 0), 0),
    eligibleCandidateLines: results.reduce((count, row) => count + row.candidates.filter(candidate => candidate.eligible).length, 0),
    verifiedDeclarations: results.reduce((count, row) => count + (row.verifiedDeclarations || 0), 0),
    failedIsabelleProofs: results.reduce((count, row) => count + (row.isabelle?.failedLemmaIds?.length || 0), 0),
    isabelleUnconfirmedLemmas: results.reduce((count, row) => count + (row.isabelle?.unconfirmedLemmaIds?.length || 0), 0),
    fullFileChecked: false }
}

export function isRecoveryProofFailure(log) {
  return /\*\*\* Failed to finish proof|Failed to apply(?: method| this method)?|Failed to refine|proof failed|Unsolved goals/i.test(log)
}

function replayRecoveryTheory({ dir, theory, isabelle, timeoutMs, onProgress = () => {} }) {
  const partition = partitionRecoveryTheory(theory, 20)
  const outcomes = new Map()
  const attemptLogs = []
  let attempt = 0
  const build = blocks => {
    const name = `FrontendRecoveryPart${String(attempt++).padStart(4, '0')}`
    const ids = blocks.map(block => block.match(/^lemma (l\d+):/m)?.[1])
    if (ids.some(id => !id)) throw Error('recovery partition contains an unlabelled lemma')
    const part = partition.header.replace('theory Replay ', `theory ${name} `) + blocks.join('') + 'end\n'
    writeFileSync(resolve(dir, `${name}.thy`), part)
    const rootText = `session FrontendRecovery = HOL +\n  theories\n    ${name}\n`
    writeFileSync(resolve(dir, 'ROOT'), rootText)
    writeFileSync(resolve(dir, `isabelle-root-${String(attempt - 1).padStart(4, '0')}.txt`), rootText)
    const proc = run(isabelle, ['build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=180', '-D', dir],
      { cwd: dir, timeout: timeoutMs, env: { ...process.env,
        _JAVA_OPTIONS: '-Xms64m -Xmx768m -XX:ActiveProcessorCount=2' } })
    const log = `${proc.stdout || ''}\n${proc.stderr || ''}${proc.error ? `\n${proc.error.message}` : ''}`
    writeFileSync(resolve(dir, `isabelle-part-${String(attempt - 1).padStart(4, '0')}.log`), log)
    const proofFailure = isRecoveryProofFailure(log)
    attemptLogs.push({ theory: name, statementCount: blocks.length, exitCode: proc.status,
      runnerError: proc.error?.code ?? null, proofFailure })
    if (proc.status === 0 && !proc.error) {
      for (const id of ids) outcomes.set(id, 'checked')
      onProgress({ currentTheory: name, outcomes: Object.fromEntries(outcomes), attempts: attemptLogs })
      return
    }
    if (proofFailure && blocks.length > 1) {
      onProgress({ currentTheory: name, currentStatus: 'failed-proof-splitting',
        outcomes: Object.fromEntries(outcomes), attempts: attemptLogs })
      const middle = Math.floor(blocks.length / 2)
      build(blocks.slice(0, middle))
      build(blocks.slice(middle))
      return
    }
    for (const id of ids) outcomes.set(id, proofFailure ? 'failed-proof' : 'unconfirmed-runner-or-theory-error')
    onProgress({ currentTheory: name, outcomes: Object.fromEntries(outcomes), attempts: attemptLogs })
  }
  for (const chunk of partition.chunks) build(chunk)
  const allIds = partition.blocks.map(block => block.match(/^lemma (l\d+):/m)[1])
  const checkedLemmaIds = allIds.filter(id => outcomes.get(id) === 'checked')
  const failedLemmaIds = allIds.filter(id => outcomes.get(id) === 'failed-proof')
  const unconfirmedLemmaIds = allIds.filter(id => outcomes.get(id) === 'unconfirmed-runner-or-theory-error')
  return { passed: allIds.length > 0 && checkedLemmaIds.length === allIds.length,
    checkedLemmaIds, failedLemmaIds, unconfirmedLemmaIds, attempts: attemptLogs }
}

function run(bin, args, opts = {}) {
  return spawnSync(bin, args, { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, ...opts })
}

function pinnedBlobBytes(root, commit, file) {
  const entry = execFileSync('git', ['-C', root, 'ls-tree', commit, '--', file], { encoding: 'utf8' }).trim()
  const match = entry.match(/^(\d+) blob ([0-9a-f]+)\t/)
  if (!match) throw Error(`fixture is not a pinned Git blob: ${file}`)
  const bytes = execFileSync('git', ['-C', root, 'cat-file', 'blob', match[2]])
  if (match[1] !== '120000') return bytes
  const target = bytes.toString('utf8').replaceAll('\\', '/')
  const resolved = posix.normalize(posix.join(posix.dirname(file), target))
  if (resolved.startsWith('../') || resolved === '..') throw Error(`pinned symlink escapes checkout: ${file}`)
  return pinnedBlobBytes(root, commit, resolved)
}

export function runFrontendRecovery({ upstreamRoot, translatorRoot = here, parserReport, outDir, files,
  lean = 'lean', lake = 'lake', isabelle = 'isabelle', timeoutMs = 600_000 }) {
  const commit = execFileSync('git', ['-C', upstreamRoot, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim()
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned upstream ${PINNED_COMMIT}, got ${commit}`)
  const officialElabCheckout = inspectOfficialElabCheckout(upstreamRoot)
  if (parserReport.commit !== PINNED_COMMIT || !Array.isArray(parserReport.results))
    throw Error('parser report is not pinned to the required upstream commit')
  if (!Array.isArray(files) || !files.length || new Set(files).size !== files.length)
    throw Error('provide one or more unique fixture paths')
  const rows = new Map(parserReport.results.map(row => [row.file, row]))
  const out = resolve(outDir)
  mkdirSync(out, { recursive: true })
  const driverDir = resolve(out, 'driver')
  mkdirSync(driverDir, { recursive: true })
  const bridgeObject = resolve(driverDir, 'Bridge.olean')
  const bridgePath = resolve(translatorRoot, 'Bridge.lean')
  const bridgeHash = sha256(readFileSync(bridgePath))
  const hashPath = resolve(driverDir, 'Bridge.source.sha256')
  if (!existsSync(bridgeObject) || !existsSync(hashPath) || readFileSync(hashPath, 'utf8').trim() !== bridgeHash) {
    const compile = run(lean, ['-o', bridgeObject, bridgePath], { cwd: translatorRoot, timeout: 600_000 })
    writeFileSync(resolve(out, 'bridge-build.log'), `${compile.stdout || ''}\n${compile.stderr || ''}`)
    if (compile.status !== 0) throw Error(`Bridge compile failed: ${compile.error?.message || (compile.stderr || compile.stdout).slice(-3000)}`)
    writeFileSync(hashPath, bridgeHash + '\n')
  }
  const launch = resolve(driverDir, 'Launch.lean')
  writeFileSync(launch, 'import Bridge\n')
  const leanEnv = { ...process.env, LEAN_PATH: [driverDir, process.env.LEAN_PATH].filter(Boolean).join(delimiter) }
  const results = []
  for (const file of files) {
    const row = rows.get(file)
    if (!row) throw Error(`parser report does not contain ${file}`)
    const sourceOverride = parserReport.sourceOverrides?.[file]
    const source = typeof sourceOverride === 'string' ? sourceOverride : readFixture(upstreamRoot, file)
    if (typeof sourceOverride !== 'string' && !pinnedBlobBytes(upstreamRoot, commit, file).equals(Buffer.from(source, 'utf8')))
      throw Error(`working source differs from pinned Git blob: ${file}`)
    const officialElab = process.env.OFFICIAL_ELAB_PARITY === '1' && typeof sourceOverride !== 'string' &&
      isTrustedOfficialElabFile({ file, source, ...officialElabCheckout, enabled: true })
    const plan = planFrontendRecovery({ file, source, parserRow: row })
    const dir = resolve(out, file.replaceAll('/', '__'))
    if (!dir.startsWith(out + '\\') && !dir.startsWith(out + '/')) throw Error('fixture output escaped recovery directory')
    rmSync(dir, { recursive: true, force: true })
    mkdirSync(dir, { recursive: true })
    if (!plan.lines.length) { results.push({ ...plan, status: plan.status === 'eligible-for-partial-frontend' ? 'no-safe-candidates' : plan.status }); continue }
    const input = resolve(dir, 'Input.lean'), output = resolve(dir, 'Replay.thy')
    const manifest = resolve(dir, 'lines'), statusPath = resolve(dir, 'frontend-status.json')
    writeFileSync(input, source)
    if (sha256(readFileSync(input)) !== plan.sourceHash) throw Error(`input copy changed source bytes: ${file}`)
    writeFileSync(manifest, plan.lines.join(','))
    const mode = officialElab ? '--survey-recovery-official' : '--survey-recovery'
    const args = ['--run', launch, mode, input, output, manifest, statusPath]
    const cwd = usesVerifLakeProject(file) ? verifProjectRoot(upstreamRoot) : dir
    const command = usesVerifLakeProject(file) ? [lake, ['env', 'lean', ...args]] : [lean, args]
    const proc = run(command[0], command[1], { cwd, env: leanEnv, timeout: timeoutMs })
    const log = `${proc.stdout || ''}\n${proc.stderr || ''}${proc.error ? `\n${proc.error.message}` : ''}`
    writeFileSync(resolve(dir, 'runner.log'), log)
    if (sha256(readFileSync(input)) !== plan.sourceHash) throw Error(`runner modified copied source: ${file}`)
    if (!existsSync(statusPath)) {
      results.push({ ...plan, status: 'frontend-runner-failed', exitCode: proc.status,
        error: proc.error?.message || log.slice(-2000) })
      continue
    }
    const frontend = JSON.parse(readFileSync(statusPath, 'utf8'))
    const rawSources = [...log.matchAll(/^SOURCE (\d+) (.+)$/gm)].map(m => ({ line: Number(m[1]), name: m[2] }))
    const rejectNames = log.split(/\r?\n/).filter(x => x.startsWith('REJECT ')).map(x => x.trim().split(/\s+/)[2]).filter(Boolean)
    const programNames = log.split(/\r?\n/).filter(x => x.startsWith('PROGRAM ')).map(x => x.slice(8).trim())
    const unmappedNames = log.split(/\r?\n/).filter(x => x.startsWith('UNMAPPED ')).map(x => x.slice(9).trim())
    const mapLines = log.split(/\r?\n/).filter(x => /^l\d+ .* (true|false)$/.test(x))
    const mapNames = mapLines.map(line => line.match(/^l\d+ (.+?) #\[/)?.[1]).filter(Boolean)
    const mapRows = mapLines.map(line => ({ id: line.match(/^(l\d+)/)?.[1],
      name: line.match(/^l\d+ (.+?) #\[/)?.[1] })).filter(row => row.id && row.name)
    const generated = separateGeneratedExtIff(rawSources, source)
    const expected = new Map(plan.lines.map(line => [line, plan.candidates.find(c => c.line === line).count]))
    const seen = new Map()
    for (const sourceRow of generated.sources) seen.set(sourceRow.line, (seen.get(sourceRow.line) || 0) + 1)
    const sourceAccounting = [...expected].map(([line, count]) => ({ line, expected: count, actual: seen.get(line) || 0,
      accounted: (seen.get(line) || 0) === count }))
    const statuses = [...mapNames, ...rejectNames, ...programNames]
    const selectedNames = rawSources.map(x => x.name)
    const generatedNamesSet = new Set(generated.generated.map(x => x.name))
    const accountingOk = new Set(selectedNames).size === selectedNames.length &&
      statuses.length === selectedNames.length && new Set(statuses).size === statuses.length &&
      selectedNames.every(name => statuses.includes(name)) && unmappedNames.every(name => !selectedNames.includes(name))
    let theory = existsSync(output) ? readFileSync(output, 'utf8') : ''
    const generatedNames = generated.generated.map(x => x.name)
    try { theory = removeGeneratedSurveyLemmas(theory, mapLines, new Set(generatedNames)).theory }
    catch (error) { results.push({ ...plan, status: 'generated-proof-accounting-error', frontend, detail: error.message }); continue }
    const oracle = auditOracleGuards(theory)
    let isabelleResult = { passed: false, status: 'not-run', checkedLemmaIds: [], failedLemmaIds: [], unconfirmedLemmaIds: [] }
    if (proc.status === 0 && existsSync(output) && frontend.environmentAvailable && oracle.ok) {
      if (theory !== readFileSync(output, 'utf8')) writeFileSync(output, theory)
      isabelleResult = replayRecoveryTheory({ dir, theory, isabelle, timeoutMs,
        onProgress: progress => writeFileSync(resolve(dir, 'replay-progress.json'), JSON.stringify({
          file, frontend, sourceHash: plan.sourceHash, progress
        }, null, 2) + '\n') })
    }
    const verifiedDeclarations = verifiedRecoveryCount({ plan, frontend, sourceAccounting,
      sources: generated.sources, rejected: rejectNames.filter(name => !generatedNamesSet.has(name)),
      programs: programNames.filter(name => !generatedNamesSet.has(name)),
      unmapped: unmappedNames.filter(name => !generatedNamesSet.has(name)),
      mapRows: mapRows.filter(row => !generatedNamesSet.has(row.name)), oracle, isabelle: isabelleResult })
    results.push({ ...plan, planStatus: plan.status,
      ...(officialElab ? { officialElab: 'pinned-upstream' } : {}),
      sourceOrigin: typeof sourceOverride === 'string' ? 'repository-regression-fixture' : 'pinned-upstream',
      status: frontend.frontendHasErrors ? 'frontend-error-partial-environment' : 'frontend-clean',
      frontend, exitCode: proc.status, sourceAccounting, sources: rawSources, rejected: rejectNames,
      programs: programNames, unmapped: unmappedNames, generatedExtIff: generatedNames,
      mapRows: mapRows.filter(row => !generatedNamesSet.has(row.name)),
      accountingOk, statementCount: (theory.match(/^lemma l\d+:/gm) || []).length, oracle, isabelle: isabelleResult,
      verifiedDeclarations,
      fullFileChecked: false })
  }
  const report = { upstreamCommit: commit, bridgeSha256: bridgeHash, totals: recoverySummary(results), results }
  writeFileSync(resolve(out, 'recovery-report.json'), JSON.stringify(report, null, 2) + '\n')
  return report
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, parserReport, outDir, ...files] = process.argv.slice(2)
    if (!upstreamRoot || !parserReport || !outDir || !files.length)
      throw Error('usage: node frontend-recovery.mjs <upstream> <parser-report.json> <output-dir> <fixture.lean>...')
    const report = runFrontendRecovery({ upstreamRoot, parserReport: JSON.parse(readFileSync(parserReport, 'utf8')),
      outDir, files, timeoutMs: Number(process.env.FRONTEND_RECOVERY_TIMEOUT_MS || 600_000) })
    console.log(JSON.stringify(report.results.map(r => ({ file: r.file, status: r.status,
      verifiedDeclarations: r.verifiedDeclarations || 0, fullFileChecked: false })), null, 2))
  } catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode = 1 }
}
