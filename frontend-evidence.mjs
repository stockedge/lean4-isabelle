#!/usr/bin/env node
import { readFileSync, writeFileSync, mkdirSync, existsSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { resolve, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { auditFiles } from './declaration-audit.mjs'
import { partitionRecoveryTheory, runFrontendRecovery, verifiedRecoveryCount } from './frontend-recovery.mjs'
import { auditOracleGuards } from './parser-survey.mjs'

export const FRONTEND_EVIDENCE_PIN = '6be762c4573d467cf3159beda61a8e74cc269a36'
export const FRONTEND_EVIDENCE_SHARDS = 8

function executionIdentity() {
  return { sourceCommit: process.env.FRONTEND_NORMAL_SOURCE_COMMIT ?? process.env.GITHUB_SHA ?? null,
    workflowCommit: process.env.GITHUB_SHA ?? null,
    translatorCommit: process.env.FRONTEND_TRANSLATOR_COMMIT ?? process.env.GITHUB_SHA ?? null,
    normalWorkflowRunId: process.env.FRONTEND_NORMAL_RUN_ID ?? null,
    workflowRunId: process.env.GITHUB_RUN_ID ?? null,
    workflowAttempt: process.env.GITHUB_RUN_ATTEMPT ?? null }
}

export function validateFrontendEvidenceManifest(manifest) {
  if (!manifest || manifest.schema !== 1 || manifest.upstreamCommit !== FRONTEND_EVIDENCE_PIN ||
      !manifest.baseline || !Array.isArray(manifest.files)) throw Error('invalid pinned frontend evidence manifest')
  const base = manifest.baseline
  if (!Number.isSafeInteger(base.runId) || base.runId <= 0 || !Number.isSafeInteger(base.attempt) || base.attempt <= 0 ||
      !/^[0-9a-f]{64}$/.test(base.inventorySha256) || !Number.isSafeInteger(base.files) || base.files < 0 ||
      !Number.isSafeInteger(base.candidates) || base.candidates < 0 || manifest.files.length !== base.files)
    throw Error('invalid pinned baseline metadata')
  const seenFiles = new Set(), seenCandidates = new Set()
  let candidates = 0
  for (const row of manifest.files) {
    if (!row || typeof row.file !== 'string' || !/^(?:tests|doc\/examples)\/(?:[A-Za-z0-9_.-]+\/)*[A-Za-z0-9_.-]+\.lean$/.test(row.file) ||
        seenFiles.has(row.file) || row.status !== 'frontend-or-driver-error' || row.previouslyMappedSources !== 0 ||
        !Number.isSafeInteger(row.possibleDeclarations) || !Array.isArray(row.candidates) ||
        row.candidates.length !== row.possibleDeclarations) throw Error('invalid or duplicate baseline file row')
    seenFiles.add(row.file)
    for (const candidate of row.candidates) {
      if (!candidate || !Number.isSafeInteger(candidate.line) || candidate.line < 1 || typeof candidate.kind !== 'string' ||
          !Number.isSafeInteger(candidate.occurrence) || candidate.occurrence < 0)
        throw Error(`invalid baseline candidate in ${row.file}`)
      const key = `${row.file}\0${candidate.line}\0${candidate.kind}\0${candidate.occurrence}`
      if (seenCandidates.has(key)) throw Error(`duplicate baseline candidate in ${row.file}`)
      seenCandidates.add(key)
      candidates++
    }
  }
  if (candidates !== base.candidates) throw Error('baseline candidate total mismatch')
  return { fileCount: base.files, candidateCount: candidates }
}

export function matchBaselineCandidates(baseline, parserRow) {
  if (!baseline || !parserRow || baseline.file !== parserRow.file || !Array.isArray(baseline.candidates) ||
      !Array.isArray(parserRow.parserCandidates)) throw Error('baseline and parser rows must match exactly')
  const used = new Set(), matched = [], unmatchedBaseline = []
  for (const expected of baseline.candidates) {
    const index = parserRow.parserCandidates.findIndex((candidate, i) => !used.has(i) &&
      candidate.line === expected.line && candidate.kind === expected.kind)
    if (index < 0) unmatchedBaseline.push(expected)
    else { used.add(index); matched.push(parserRow.parserCandidates[index]) }
  }
  return { matched, unmatchedBaseline,
    parserOnly: parserRow.parserCandidates.filter((_, index) => !used.has(index)) }
}

export function partitionFrontendEvidence(manifest, shardCount = FRONTEND_EVIDENCE_SHARDS) {
  validateFrontendEvidenceManifest(manifest)
  if (!Number.isSafeInteger(shardCount) || shardCount < 1 || shardCount > 32)
    throw Error('frontend evidence shard count must be between 1 and 32')
  const isolatedFile = 'tests/lean/grind/experiments/bitvec.lean'
  const isolated = manifest.files.filter(row => row.file === isolatedFile)
  if (isolated.length > 1) throw Error('pinned large bitvec fixture is duplicated')
  const groups = Array.from({ length: shardCount }, () => [])
  const loads = Array(shardCount).fill(0)
  const start = isolated.length ? 1 : 0
  if (isolated.length) {
    groups[0].push(isolated[0])
    loads[0] = isolated[0].possibleDeclarations
  }
  const rest = manifest.files.filter(row => row.file !== isolatedFile)
    .sort((a, b) => b.possibleDeclarations - a.possibleDeclarations || a.file.localeCompare(b.file))
  for (const row of rest) {
    let target = start
    for (let i = start + 1; i < shardCount; i++) if (loads[i] < loads[target]) target = i
    groups[target].push(row)
    loads[target] += row.possibleDeclarations
  }
  for (const group of groups.slice(1)) group.sort((a, b) => a.file.localeCompare(b.file))
  return groups
}

export function verifyFrontendRecoveryArtifacts(row, artifactRoot) {
  if (!row || !Array.isArray(row.isabelle?.checkedLemmaIds) || !Array.isArray(row.isabelle?.attempts) ||
      typeof row.artifactDirectory !== 'string') throw Error('recovery report is missing build artifact references')
  const checked = new Set(row.isabelle.checkedLemmaIds)
  const reproduced = new Set()
  const dir = resolve(artifactRoot, row.artifactDirectory)
  const replayPath = join(dir, 'Replay.thy')
  if (!existsSync(replayPath)) throw Error('missing original recovery Replay theory')
  const replay = partitionRecoveryTheory(readFileSync(replayPath, 'utf8'))
  const sourceBlocks = new Map()
  for (const block of replay.blocks) {
    const id = block.match(/^lemma (l\d+):/m)?.[1]
    if (!id || sourceBlocks.has(id)) throw Error('original recovery Replay has invalid or duplicate lemma ids')
    sourceBlocks.set(id, block)
  }
  for (const [index, attempt] of row.isabelle.attempts.entries()) {
    if (!attempt || typeof attempt.theory !== 'string' || !Number.isSafeInteger(attempt.statementCount) || attempt.statementCount < 1)
      throw Error('invalid Isabelle recovery attempt')
    const theoryPath = join(dir, `${attempt.theory}.thy`)
    const logPath = join(dir, `isabelle-part-${String(index).padStart(4, '0')}.log`)
    const rootPath = join(dir, `isabelle-root-${String(index).padStart(4, '0')}.txt`)
    if (!existsSync(theoryPath) || !existsSync(logPath) || !existsSync(rootPath))
      throw Error('missing Isabelle theory, session input, or build log artifact')
    const theory = readFileSync(theoryPath, 'utf8')
    const log = readFileSync(logPath, 'utf8')
    const rootText = readFileSync(rootPath, 'utf8')
    if (rootText !== `session FrontendRecovery = HOL +\n  theories\n    ${attempt.theory}\n`)
      throw Error('saved Isabelle session root does not build the reported theory')
    const ids = [...theory.matchAll(/^lemma (l\d+):/gm)].map(match => match[1])
    if (ids.length !== attempt.statementCount) throw Error('Isabelle theory lemma count differs from recovery attempt')
    const prefix = `theory ${attempt.theory} imports `
    if (!theory.startsWith(prefix)) throw Error('Isabelle attempt theory name differs from its saved file')
    const normalized = `theory Replay imports ${theory.slice(prefix.length)}`
    const attemptParts = partitionRecoveryTheory(normalized)
    if (attemptParts.blocks.length !== ids.length || new Set(ids).size !== ids.length ||
        ids.some((id, blockIndex) => sourceBlocks.get(id) !== attemptParts.blocks[blockIndex]))
      throw Error('Isabelle attempt statements differ from the original Replay theory')
    const expectedTheory = replay.header.replace('theory Replay ', `theory ${attempt.theory} `) +
      ids.map(id => sourceBlocks.get(id)).join('') + 'end\n'
    if (theory !== expectedTheory) throw Error('Isabelle attempt theory is not an exact Replay partition')
    const oracle = auditOracleGuards(theory)
    if (!oracle.ok) throw Error('emitted Isabelle theory lacks a per-lemma oracle guard')
    if (attempt.exitCode === 0 && !attempt.runnerError) {
      if (!new RegExp(`Finished FrontendRecovery\\s*\\(`).test(log))
        throw Error('successful Isabelle attempt has no finished session in its build log')
      for (const id of ids) {
        if (reproduced.has(id)) throw Error('duplicate checked lemma across recovery theories')
        reproduced.add(id)
      }
    }
  }
  if (checked.size !== reproduced.size || [...checked].some(id => !reproduced.has(id)))
    throw Error('reported checked lemmas differ from successful theory builds')
  return { checkedLemmaIds: [...reproduced].sort(), attemptCount: row.isabelle.attempts.length }
}

export function validateFrontendEvidenceReport(report, manifest, { artifactRoot } = {}) {
  const baseline = validateFrontendEvidenceManifest(manifest)
  if (!report || report.schema !== 1 || report.upstreamCommit !== FRONTEND_EVIDENCE_PIN ||
      report.baseline?.runId !== manifest.baseline.runId || report.baseline?.attempt !== manifest.baseline.attempt ||
      report.baseline?.inventorySha256 !== manifest.baseline.inventorySha256 ||
      !/^[0-9a-f]{64}$/.test(report.parserAuditSha256 || '') || !Array.isArray(report.results) ||
      !/^[0-9a-f]{64}$/.test(report.bridgeSha256 || '') || typeof report.leanVersion !== 'string' ||
      !report.scope || !Number.isSafeInteger(report.scope.shardCount) || !Array.isArray(report.scope.files) ||
      JSON.stringify(report.scope.files) !== JSON.stringify(manifest.files.map(row => row.file)) ||
      report.results.length !== baseline.fileCount) throw Error('report is not bound to the exact pinned baseline and parser audit')
  const expected = new Map(manifest.files.map(row => [row.file, row]))
  const seen = new Set()
  let recovered = 0, candidates = 0
  for (const row of report.results) {
    const source = expected.get(row?.file)
    if (!source || seen.has(row.file) || row.baselineCandidateCount !== source.possibleDeclarations ||
        row.previouslyMappedSources !== 0 || !Number.isSafeInteger(row.matchedBaselineCandidates) ||
        row.matchedBaselineCandidates < 0 || row.matchedBaselineCandidates > source.possibleDeclarations ||
        !Number.isSafeInteger(row.unmatchedBaselineCandidates) ||
        row.matchedBaselineCandidates + row.unmatchedBaselineCandidates !== source.possibleDeclarations ||
        !Number.isSafeInteger(row.verifiedDeclarations) || row.verifiedDeclarations < 0 ||
        row.verifiedDeclarations > row.matchedBaselineCandidates || row.fullFileChecked !== false)
      throw Error('invalid or duplicate per-file frontend evidence')
    seen.add(row.file)
    if (row.verifiedDeclarations > 0 && (!row.frontend?.environmentAvailable || !row.oracle?.ok ||
        !Array.isArray(row.isabelle?.checkedLemmaIds) || row.verifiedDeclarations > row.isabelle.checkedLemmaIds.length))
      throw Error('credited evidence lacks environment, oracle, or Isabelle checks')
    const generated = new Set(row.generatedExtIff || [])
    const rejected = (row.rejected || []).filter(value => !generated.has(value.trim().split(/\s+/)[2]))
    const programs = (row.programs || []).filter(name => !generated.has(name))
    const unmapped = (row.unmapped || []).filter(name => !generated.has(name))
    const mapped = (row.mapRows || []).filter(item => !generated.has(item.name))
    const sourceRows = (row.sources || []).filter(item => !generated.has(item.name))
    const recomputed = verifiedRecoveryCount({ plan: { status: row.planStatus, lines: row.lines, candidates: row.candidates }, frontend: row.frontend,
      sourceAccounting: row.sourceAccounting, sources: sourceRows, rejected, programs, unmapped,
      mapRows: mapped, oracle: row.oracle, isabelle: row.isabelle })
    if (recomputed !== row.verifiedDeclarations) throw Error('per-lemma credit does not match saved mapping and oracle evidence')
    if (row.verifiedDeclarations > 0) {
      if (!artifactRoot) throw Error('credited recovery requires independent Isabelle theory and log artifacts')
      verifyFrontendRecoveryArtifacts(row, artifactRoot)
    }
    recovered += row.verifiedDeclarations
    candidates += source.possibleDeclarations
  }
  if (candidates !== baseline.candidateCount || recovered > candidates ||
      report.totals?.baselineCandidates !== candidates || report.totals?.verifiedDeclarations !== recovered ||
      report.totals?.previouslyMappedSources !== 0 || report.totals?.fullFilesChecked !== 0)
    throw Error('frontend evidence totals do not match its rows')
  return { files: seen.size, baselineCandidates: candidates, verifiedDeclarations: recovered }
}

function totals(results, manifest) {
  return { baselineFiles: manifest.baseline.files, baselineCandidates: manifest.baseline.candidates,
    parserMatchedBaselineCandidates: results.reduce((n, r) => n + r.matchedBaselineCandidates, 0),
    parserUnmatchedBaselineCandidates: results.reduce((n, r) => n + r.unmatchedBaselineCandidates, 0),
    parserOnlyCandidates: results.reduce((n, r) => n + r.parserOnlyCandidates, 0),
    eligibleBaselineLines: results.reduce((n, r) => n + r.eligibleBaselineLines, 0),
    verifiedDeclarations: results.reduce((n, r) => n + r.verifiedDeclarations, 0),
    failedIsabelleProofs: results.reduce((n, r) => n + (r.isabelle?.failedLemmaIds?.length || 0), 0),
    unconfirmedIsabelleLemmas: results.reduce((n, r) => n + (r.isabelle?.unconfirmedLemmaIds?.length || 0), 0),
    previouslyMappedSources: 0, fullFilesChecked: 0 }
}

export function runFrontendEvidence({ upstreamRoot, manifest, outDir, lean = 'lean', lake = 'lake',
  isabelle = 'isabelle', translatorRoot = fileURLToPath(new URL('.', import.meta.url)),
  parserTimeoutMs = 900_000, recoveryTimeoutMs = 6_600_000,
  shard = null, shardCount = FRONTEND_EVIDENCE_SHARDS }) {
  validateFrontendEvidenceManifest(manifest)
  const groups = partitionFrontendEvidence(manifest, shardCount)
  const shardIndex = shard === null ? null : Number(shard)
  if (shardIndex !== null && (!Number.isSafeInteger(shardIndex) || shardIndex < 0 || shardIndex >= shardCount))
    throw Error('invalid frontend evidence shard index')
  const selectedRows = shardIndex === null ? manifest.files : groups[shardIndex]
  const runManifest = { ...manifest, files: selectedRows,
    baseline: { ...manifest.baseline, files: selectedRows.length,
      candidates: selectedRows.reduce((n, row) => n + row.possibleDeclarations, 0) } }
  validateFrontendEvidenceManifest(runManifest)
  const files = selectedRows.map(row => row.file)
  const out = resolve(outDir)
  mkdirSync(out, { recursive: true })
  const parser = auditFiles({ root: upstreamRoot, files, lean, timeoutMs: parserTimeoutMs })
  if (parser.commit !== FRONTEND_EVIDENCE_PIN) throw Error('parser audit commit differs from the pinned baseline')
  const parserText = JSON.stringify(parser, null, 2) + '\n'
  writeFileSync(join(out, 'parser-report.json'), parserText)
  const parserAuditSha256 = createHash('sha256').update(parserText).digest('hex')
  const parserRows = new Map(parser.results.map(row => [row.file, row]))
  if (parserRows.size !== runManifest.files.length) throw Error('parser audit returned duplicate or missing file rows')
  const results = []
  const saveProgress = () => {
    const report = { schema: 1, upstreamCommit: parser.commit, leanVersion: parser.leanVersion,
      parserAuditSha256, bridgeSha256: results[0]?.bridgeSha256 ?? null,
      execution: executionIdentity(),
      baseline: runManifest.baseline, scope: { shard: shardIndex, shardCount, files },
      totals: totals(results, runManifest), results }
    writeFileSync(join(out, 'progress.json'), JSON.stringify(report, null, 2) + '\n')
    writeFileSync(join(out, 'progress.jsonl'), results.map(row => JSON.stringify({ file: row.file,
      status: row.status, verifiedDeclarations: row.verifiedDeclarations || 0 })).join('\n') + '\n')
  }
  for (const baseline of runManifest.files) {
    const parserRow = parserRows.get(baseline.file)
    if (!parserRow) throw Error(`parser audit omitted ${baseline.file}`)
    const matching = matchBaselineCandidates(baseline, parserRow)
    const scopedRow = { ...parserRow, parserCandidates: matching.matched, parserCount: matching.matched.length }
    const recovery = runFrontendRecovery({ upstreamRoot, translatorRoot,
      parserReport: { commit: parser.commit, results: [scopedRow] },
      outDir: join(out, 'recovery'), files: [baseline.file], lean, lake, isabelle, timeoutMs: recoveryTimeoutMs })
    const result = recovery.results[0]
    const record = { ...result, baselineCandidateCount: baseline.possibleDeclarations,
      previouslyMappedSources: baseline.previouslyMappedSources,
      matchedBaselineCandidates: matching.matched.length,
      unmatchedBaselineCandidates: matching.unmatchedBaseline.length,
      unmatchedBaseline: matching.unmatchedBaseline,
      parserOnlyCandidates: matching.parserOnly.length, parserOnly: matching.parserOnly,
      artifactDirectory: baseline.file.replaceAll('/', '__'),
      verifiedDeclarations: result.verifiedDeclarations || 0,
      fullFileChecked: false,
      bridgeSha256: recovery.bridgeSha256,
      eligibleBaselineLines: result.candidates.filter(candidate => candidate.eligible).length }
    if (record.verifiedDeclarations > 0) verifyFrontendRecoveryArtifacts(record, join(out, 'recovery'))
    results.push(record)
    saveProgress()
  }
  const report = { schema: 1, upstreamCommit: parser.commit, leanVersion: parser.leanVersion,
    parserAuditSha256, bridgeSha256: results[0]?.bridgeSha256 ?? null,
    execution: executionIdentity(),
    baseline: runManifest.baseline, scope: { shard: shardIndex, shardCount, files },
    totals: totals(results, runManifest), results }
  validateFrontendEvidenceReport(report, runManifest, { artifactRoot: join(out, 'recovery') })
  writeFileSync(join(out, 'frontend-evidence-report.json'), JSON.stringify(report, null, 2) + '\n')
  return report
}

export function aggregateFrontendEvidenceReports({ manifest, shards, shardCount = FRONTEND_EVIDENCE_SHARDS }) {
  validateFrontendEvidenceManifest(manifest)
  const expectedGroups = partitionFrontendEvidence(manifest, shardCount)
  if (!Array.isArray(shards) || shards.length !== shardCount) throw Error('all frontend evidence shards are required')
  const byIndex = new Map()
  for (const item of shards) {
    const index = item?.report?.scope?.shard
    if (!Number.isSafeInteger(index) || index < 0 || index >= shardCount || byIndex.has(index) ||
        typeof item.artifactRoot !== 'string') throw Error('duplicate or invalid frontend evidence shard report')
    const rows = expectedGroups[index]
    const scoped = { ...manifest, files: rows,
      baseline: { ...manifest.baseline, files: rows.length,
        candidates: rows.reduce((n, row) => n + row.possibleDeclarations, 0) } }
    if (item.report.scope.shardCount !== shardCount ||
        JSON.stringify(item.report.scope.files) !== JSON.stringify(rows.map(row => row.file)))
      throw Error(`shard ${index} does not match the pinned partition`)
    validateFrontendEvidenceReport(item.report, scoped, { artifactRoot: item.artifactRoot })
    byIndex.set(index, item)
  }
  for (let index = 0; index < shardCount; index++) if (!byIndex.has(index))
    throw Error(`missing frontend evidence shard ${index}`)
  const first = byIndex.get(0).report
  const results = []
  const shardRows = []
  for (let index = 0; index < shardCount; index++) {
    const item = byIndex.get(index)
    if (!item) throw Error(`missing frontend evidence shard ${index}`)
    const report = item.report
    if (report.upstreamCommit !== first.upstreamCommit || report.leanVersion !== first.leanVersion ||
        report.bridgeSha256 !== first.bridgeSha256 || report.baseline.runId !== manifest.baseline.runId ||
        report.baseline.attempt !== manifest.baseline.attempt ||
        report.baseline.inventorySha256 !== manifest.baseline.inventorySha256 ||
        report.execution?.sourceCommit !== first.execution?.sourceCommit ||
        report.execution?.workflowCommit !== first.execution?.workflowCommit ||
        report.execution?.translatorCommit !== first.execution?.translatorCommit ||
        report.execution?.normalWorkflowRunId !== first.execution?.normalWorkflowRunId ||
        report.execution?.workflowRunId !== first.execution?.workflowRunId)
      throw Error('frontend evidence shards came from different compiler, bridge, or baseline runs')
    shardRows.push({ shard: index, parserAuditSha256: report.parserAuditSha256,
      files: report.results.length, verifiedDeclarations: report.totals.verifiedDeclarations,
      workflowAttempt: report.execution?.workflowAttempt ?? null })
    for (const row of report.results) results.push({ ...row, shard: index,
      artifactDirectory: `frontend-evidence-shard-${index}/recovery/${row.artifactDirectory}` })
  }
  const expectedFiles = manifest.files.map(row => row.file)
  results.sort((a, b) => expectedFiles.indexOf(a.file) - expectedFiles.indexOf(b.file))
  if (results.length !== expectedFiles.length || results.some((row, index) => row.file !== expectedFiles[index]))
    throw Error('shards do not form the exact pinned file sequence')
  const parserAuditSha256 = createHash('sha256').update(shardRows.map(row =>
    `${row.shard}:${row.parserAuditSha256}`).join('\n')).digest('hex')
  const report = { schema: 1, upstreamCommit: first.upstreamCommit, leanVersion: first.leanVersion,
    parserAuditSha256, bridgeSha256: first.bridgeSha256, baseline: manifest.baseline,
    execution: first.execution ? { ...first.execution,
      shardAttempts: shardRows.map(row => ({ shard: row.shard, attempt: row.workflowAttempt })) } : null,
    scope: { shardCount, shards: shardRows }, totals: totals(results, manifest), results }
  if (report.totals.baselineFiles !== manifest.baseline.files ||
      report.totals.baselineCandidates !== manifest.baseline.candidates || report.totals.fullFilesChecked !== 0 ||
      report.totals.previouslyMappedSources !== 0) throw Error('aggregate frontend totals violate pinned baseline')
  return report
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, manifestPath, outDir, ...options] = process.argv.slice(2)
    if (!upstreamRoot || !manifestPath || !outDir)
      throw Error('usage: node frontend-evidence.mjs <pinned-upstream> <manifest.json> <output-dir> [--shard N --shards N --translator-root PATH]')
    const manifest = JSON.parse(readFileSync(manifestPath, 'utf8'))
    let shard = null, shardCount = FRONTEND_EVIDENCE_SHARDS
    let translatorRoot = fileURLToPath(new URL('.', import.meta.url))
    for (let i = 0; i < options.length; i++) {
      if (options[i] === '--shard') shard = Number(options[++i])
      else if (options[i] === '--shards') shardCount = Number(options[++i])
      else if (options[i] === '--translator-root') translatorRoot = resolve(options[++i])
      else throw Error(`unknown frontend evidence option: ${options[i]}`)
    }
    const report = runFrontendEvidence({ upstreamRoot, manifest, outDir,
      lean: process.env.LEAN_BIN || 'lean', lake: process.env.LAKE_BIN || 'lake',
      isabelle: process.env.ISABELLE_BIN || 'isabelle',
      parserTimeoutMs: Number(process.env.PARSER_TIMEOUT_MS || 900_000),
      recoveryTimeoutMs: Number(process.env.FRONTEND_RECOVERY_TIMEOUT_MS || 6_600_000),
      translatorRoot, shard, shardCount })
    console.log(JSON.stringify(report.totals, null, 2))
  } catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode = 1 }
}
