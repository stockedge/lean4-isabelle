#!/usr/bin/env node
// Join the ordinary 20-shard survey with validated recovery evidence for files
// whose ordinary run actually failed in the frontend and mapped no sources.
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync, readdirSync, mkdtempSync, rmSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { tmpdir } from 'node:os'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { aggregateFrontendEvidenceReports, validateFrontendEvidenceManifest } from './frontend-evidence.mjs'
import { balancedSurveyLayout, balancedSurveyShardCount } from './survey-sharding.mjs'
import { PINNED_COMMIT } from './parser-inventory.mjs'
import { assertGeneratedDatatypeClosure } from './generated-datatype-closure.mjs'

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex')
const here = fileURLToPath(new URL('.', import.meta.url))

export const APPROVED_FRONTEND_RECOVERY_RUNS = new Map([
  ['52849232608', 'df7304cc8647b517b83ef0e5d78dda78f436d0b5'],
  ['52871565445', '3d25fbc8f0f7093053cc0de65a498bd22b56c6fa'],
])

export function validateApprovedSurveyRun(run, expectedRunId, workflowCommit = null) {
  const runId = String(expectedRunId)
  const historicalCommit = APPROVED_FRONTEND_RECOVERY_RUNS.get(runId)
  if (!run || String(run.id) !== runId || run.path !== '.github/workflows/survey.yml' ||
      run.status !== 'completed' || !/^[0-9a-f]{40}$/.test(run.head_sha || ''))
    throw Error(`normal survey run ${runId} does not match its pinned workflow and source commit`)
  const sameCommit = /^[0-9a-f]{40}$/.test(workflowCommit || '') && run.head_sha === workflowCommit
  if (!sameCommit && run.head_sha !== historicalCommit)
    throw Error(`normal survey run ${runId} is neither same-commit nor an approved historical pair`)
  return { runId, sourceCommit: run.head_sha, translatorCommit: run.head_sha }
}

function requiredSha(value, label) {
  if (!/^[0-9a-f]{64}$/.test(value || '')) throw Error(`invalid ${label} SHA-256`)
}

export function validateNormalRunMetadata(metadata, expectedShard, inventorySha256) {
  if (!metadata || metadata.schema !== 1 || metadata.upstreamCommit !== PINNED_COMMIT ||
      !/^[0-9a-f]{40}$/.test(metadata.sourceCommit || '') ||
      typeof metadata.workflowRunId !== 'string' || !/^\d+$/.test(metadata.workflowRunId) ||
      typeof metadata.workflowAttempt !== 'string' || !/^\d+$/.test(metadata.workflowAttempt) ||
      metadata.shard !== expectedShard || metadata.shardCount !== balancedSurveyShardCount ||
      metadata.shardLayout !== balancedSurveyLayout)
    throw Error(`survey shard ${expectedShard} has missing or invalid run metadata`)
  requiredSha(metadata.inventorySha256, 'survey inventory')
  requiredSha(metadata.bridgeSha256, 'survey Bridge')
  if (metadata.inventorySha256 !== inventorySha256)
    throw Error(`survey shard ${expectedShard} metadata inventory hash mismatch`)
  return metadata
}

export function validateSurveyShardIdentity(metadataRows, { expectedRunId = null, expectedSourceCommit = null } = {}) {
  if (!Array.isArray(metadataRows) || metadataRows.length !== balancedSurveyShardCount)
    throw Error('joint coverage requires metadata for all 20 ordinary shards')
  const first = metadataRows[0]
  for (let i = 1; i < metadataRows.length; i++) {
    const current = metadataRows[i]
    for (const field of ['upstreamCommit', 'sourceCommit', 'workflowRunId',
      'inventorySha256', 'bridgeSha256', 'shardCount', 'shardLayout'])
      if (current[field] !== first[field]) throw Error(`ordinary survey shards disagree on ${field}`)
  }
  if (expectedRunId != null && first.workflowRunId !== String(expectedRunId))
    throw Error('ordinary survey artifact run ID differs from the selected workflow run')
  if (expectedSourceCommit != null && first.sourceCommit !== expectedSourceCommit)
    throw Error('ordinary survey artifact source commit differs from the selected workflow commit')
  return { ...first, shardAttempts: metadataRows.map(row => ({ shard: row.shard, attempt: row.workflowAttempt })) }
}

export function verifySessionEvidenceRecords(records, { readArtifact, checkedParts = [], sharedTheoryNames = [],
  sharedRootSha256 } = {}) {
  if (!Array.isArray(records) || typeof readArtifact !== 'function' || !Array.isArray(checkedParts)||
      !Array.isArray(sharedTheoryNames))
    throw Error('ordinary survey has no immutable Isabelle session evidence')
  const sharedNames=new Set(sharedTheoryNames)
  if(sharedNames.size!==sharedTheoryNames.length||sharedTheoryNames.some(name=>
    typeof name!=='string'||!/^StrictProofCertificate$/.test(name)))
    throw Error('invalid shared Isabelle theory allowlist')
  if(sharedNames.size)requiredSha(sharedRootSha256,'shared certificate ROOT')
  if (records.length === 0) {
    if (checkedParts.length) throw Error('checked ordinary theories have no session evidence')
    return { sessions: 0, successfulSessions: 0, checkedTheoryParts: 0 }
  }
  const sessionIds = new Set()
  const successfulTheoryHashes = new Map()
  for (const record of records) {
    if (!record || !Number.isSafeInteger(record.sessionId) || record.sessionId < 0 || sessionIds.has(record.sessionId) ||
        record.rootSnapshot !== `session${record.sessionId}.root.json` || record.logPath !== `session${record.sessionId}.log` ||
        !Array.isArray(record.theories) || record.theories.length === 0 || !Number.isSafeInteger(record.exitCode) && record.exitCode !== null)
      throw Error('invalid or duplicate ordinary session evidence row')
    sessionIds.add(record.sessionId)
    requiredSha(record.rootSha256, 'ROOT snapshot')
    requiredSha(record.logSha256, 'session log')
    const snapshotBytes = readArtifact(record.rootSnapshot)
    const snapshot = JSON.parse(snapshotBytes.toString('utf8'))
    if (snapshot.sessionId !== record.sessionId || snapshot.rootSha256 !== record.rootSha256 ||
        typeof snapshot.rootText !== 'string' || sha256(Buffer.from(snapshot.rootText)) !== record.rootSha256)
      throw Error('ordinary session ROOT snapshot hash mismatch')
    const sharedTheories=record.sharedTheories??[]
    if(!Array.isArray(sharedTheories)||JSON.stringify(sharedTheories.map(row=>row?.name))!==
      JSON.stringify(sharedNames.size?[...sharedNames]:[]))
      throw Error('ordinary session shared theory rows differ from run provenance')
    const childNames=record.theories.map(row=>row?.name)
    const expectedRootText=sharedNames.size
      ?`session LeanSurvey = LeanCertSupport +\n  theories\n${childNames.map(name=>'    '+name).join('\n')}\n`
      :`session LeanSurvey = HOL +\n  theories\n${childNames.map(name=>'    '+name).join('\n')}\n`
    if(snapshot.rootText!==expectedRootText)
      throw Error('ordinary session ROOT does not name its recorded theories in order')
    const logBytes = readArtifact(record.logPath)
    if (sha256(logBytes) !== record.logSha256) throw Error('ordinary session log hash mismatch')
    const log = logBytes.toString('utf8')
    const finishedLog=/Finished LeanSurvey\s*\(/.test(log)||
      (/^Session .+\/LeanSurvey(?:\s|$)/m.test(log)&&/^Finished at .+$/m.test(log))
    const finished = record.exitCode === 0 && record.runnerError == null && finishedLog
    if (record.finished !== finished) throw Error('ordinary session completion marker differs from its build log')
    for (const theory of record.theories) {
      if (!theory || typeof theory.name !== 'string' || !/^Survey[0-9]+[A-Za-z0-9]*$/.test(theory.name))
        throw Error('invalid theory identity in ordinary session evidence')
      requiredSha(theory.sha256, 'theory')
      if (finished) {
        const hashes = successfulTheoryHashes.get(theory.name) ?? new Set()
        hashes.add(theory.sha256)
        successfulTheoryHashes.set(theory.name, hashes)
      }
    }
    if(sharedNames.size){
      if(record.sharedRootSnapshot!==`session${record.sessionId}.support-root.json`||
         record.sharedRootSha256!==sharedRootSha256)
        throw Error('ordinary session shared ROOT binding differs from run provenance')
      const sharedSnapshot=JSON.parse(readArtifact(record.sharedRootSnapshot).toString('utf8'))
      const expectedSharedRoot=`session LeanCertSupport = HOL +\n  theories\n    ${[...sharedNames][0]}\n`
      if(sharedSnapshot.sessionId!==record.sessionId||sharedSnapshot.rootText!==expectedSharedRoot||
         sharedSnapshot.rootSha256!==record.sharedRootSha256||sha256(Buffer.from(sharedSnapshot.rootText))!==record.sharedRootSha256)
        throw Error('ordinary session shared ROOT snapshot hash mismatch')
    }else if(record.sharedRootSnapshot!==undefined||record.sharedRootSha256!==undefined)
      throw Error('ordinary session has an unbound shared ROOT snapshot')
    for(const theory of sharedTheories){
      if(!theory||!sharedNames.has(theory.name))throw Error('invalid shared theory identity in session evidence')
      if(theory.artifact!==`certificate-support/${theory.name}.thy`)
        throw Error('unsafe shared theory artifact path')
      requiredSha(theory.sha256,'shared Isabelle theory')
      const sharedBytes=readArtifact(theory.artifact)
      if(sha256(sharedBytes)!==theory.sha256)throw Error('shared Isabelle theory hash mismatch')
    }
    for(const theory of record.theories){
      const source=readArtifact(`${theory.name}.thy`).toString('utf8')
      const importsShared=/^theory \S+ imports LeanCertSupport\.StrictProofCertificate begin$/m.test(source)
      const hasCertificateChecker=/^lemma strict_cert_checked_l\d+:/m.test(source)
      if(importsShared&&!sharedNames.size||hasCertificateChecker&&sharedNames.size&&!importsShared)
        throw Error('shared Isabelle theory session binding differs from checked imports')
    }
  }
  const checkedNames = new Set()
  for (const part of checkedParts) {
    if (!part || part.status !== 'batch-checked' || typeof part.name !== 'string' || checkedNames.has(part.name))
      throw Error('invalid or duplicate checked ordinary theory part')
    checkedNames.add(part.name)
    const currentTheory = readArtifact(`${part.name}.thy`)
    assertGeneratedDatatypeClosure(Buffer.from(currentTheory).toString('utf8'), part.name)
    const currentHash = sha256(currentTheory)
    if (!successfulTheoryHashes.get(part.name)?.has(currentHash))
      throw Error(`checked theory ${part.name} has no matching finished session ROOT/log and source hash`)
  }
  return { sessions: records.length, successfulSessions: records.filter(row => row.finished).length,
    checkedTheoryParts: checkedNames.size }
}

function runOrdinaryReport(normalRoot, reportScript) {
  const temp = mkdtempSync(join(tmpdir(), 'lean-survey-report-'))
  try {
    const proc = spawnSync(process.execPath, ordinaryReportArgs(reportScript, normalRoot), { cwd: temp,
      encoding: 'utf8', maxBuffer: 32_000_000 })
    if (proc.error || proc.status !== 0)
      throw Error(`ordinary survey report validation failed: ${proc.error?.message || (proc.stderr || proc.stdout).slice(-4000)}`)
    return JSON.parse(readFileSync(join(temp, 'coverage.json'), 'utf8'))
  } finally { rmSync(temp, { recursive: true, force: true }) }
}

export function ordinaryReportArgs(reportScript, normalRoot) {
  return [reportScript, normalRoot, '--require-oracles']
}

export function assignSurveyShard(row, shard) {
  if (!row || typeof row !== 'object' || Object.hasOwn(row, 'shard') ||
      !Number.isSafeInteger(shard) || shard < 0 || shard >= balancedSurveyShardCount)
    throw Error('invalid ordinary result shard provenance')
  return { ...row, shard }
}

export function loadNormalSurveyArtifacts(normalRoot, { reportScript = join(here, 'report.mjs'),
  expectedRunId = null, expectedSourceCommit = null } = {}) {
  const root = resolve(normalRoot)
  const names = readdirSync(root).filter(name => /^survey-\d+$/.test(name))
    .sort((a, b) => Number(a.slice(7)) - Number(b.slice(7)))
  if (names.length !== balancedSurveyShardCount || names.some((name, i) => name !== `survey-${i}`))
    throw Error('joint coverage requires all 20 ordinary survey shards')
  const firstBytes = readFileSync(join(root, names[0], 'inventory.json'))
  const inventory = JSON.parse(firstBytes.toString('utf8'))
  const inventorySha256 = sha256(firstBytes)
  if (inventory.summary?.commit !== PINNED_COMMIT || !Array.isArray(inventory.rows))
    throw Error('ordinary survey inventory is not the pinned official inventory')
  const metadata = []
  const results = []
  for (let shard = 0; shard < names.length; shard++) {
    const dir = join(root, names[shard])
    const bytes = readFileSync(join(dir, 'inventory.json'))
    if (!bytes.equals(firstBytes)) throw Error('ordinary survey shards used different inventories')
    const meta = validateNormalRunMetadata(JSON.parse(readFileSync(join(dir, 'survey', 'run-metadata.json'), 'utf8')),
      shard, inventorySha256)
    metadata.push(meta)
    const lines = readFileSync(join(dir, 'survey', 'results.jsonl'), 'utf8').split(/\r?\n/).filter(Boolean)
    for (const line of lines) {
      const row = JSON.parse(line)
      results.push(assignSurveyShard(row, shard))
    }
  }
  const runIdentity = validateSurveyShardIdentity(metadata, { expectedRunId, expectedSourceCommit })
  const coverage = runOrdinaryReport(root, reportScript)
  if (coverage.commit !== PINNED_COMMIT) throw Error('ordinary coverage report commit mismatch')
  const byFile = new Map()
  for (const row of results) {
    if (!row || typeof row.file !== 'string' || byFile.has(row.file))
      throw Error('ordinary survey has duplicate or invalid file rows')
    byFile.set(row.file, row)
  }
  for (const shard of names) {
    const dir = join(root, shard, 'survey')
    const evidence = readFileSync(join(dir, 'session-evidence.jsonl'), 'utf8').split(/\r?\n/).filter(Boolean)
      .map(line => JSON.parse(line))
    const shardParts = [...byFile.values()].filter(row => row.shard === Number(shard.slice(7)))
      .flatMap(row => (row.parts || []).filter(part => part.status === 'batch-checked'))
    verifySessionEvidenceRecords(evidence, { readArtifact: name => readFileSync(join(dir, name)), checkedParts: shardParts })
  }
  return { root, inventory, inventorySha256,
    metadata: runIdentity,
    coverage, results: byFile }
}

function candidateMultiset(candidates) {
  const counts = new Map()
  for (const row of candidates) {
    const line = Array.isArray(row) ? row[0] : row.line
    const kind = Array.isArray(row) ? row[1] : row.kind
    if (!Number.isSafeInteger(line) || line < 1 || typeof kind !== 'string') throw Error('invalid source candidate')
    const key = `${line}\0${kind}`
    counts.set(key, (counts.get(key) || 0) + 1)
  }
  return [...counts].sort(([a], [b]) => a.localeCompare(b))
}

export function buildFrontendJointCoverage({ normal, frontend, manifest }) {
  if (!normal?.metadata || !normal?.coverage || !normal?.inventory || !(normal.results instanceof Map))
    throw Error('joint coverage requires validated ordinary survey artifacts')
  const surveyedFiles = validateSurveyCandidateFiles(normal)
  const baseline = validateFrontendEvidenceManifest(manifest)
  const meta = normal.metadata
  const historicalTranslator = APPROVED_FRONTEND_RECOVERY_RUNS.get(String(meta.workflowRunId))
  const sameCommit = /^[0-9a-f]{40}$/.test(meta.sourceCommit || '') &&
    frontend?.execution?.workflowCommit === meta.sourceCommit &&
    frontend?.execution?.translatorCommit === meta.sourceCommit
  const approvedTranslator = sameCommit ? meta.sourceCommit : historicalTranslator
  if (meta.upstreamCommit !== PINNED_COMMIT || frontend?.upstreamCommit !== PINNED_COMMIT ||
      frontend.baseline?.inventorySha256 !== normal.inventorySha256 ||
      frontend.baseline?.files !== baseline.fileCount || frontend.baseline?.candidates !== baseline.candidateCount ||
      frontend.bridgeSha256 !== meta.bridgeSha256 || frontend.execution?.sourceCommit !== meta.sourceCommit ||
      frontend.execution?.normalWorkflowRunId !== String(meta.workflowRunId) ||
      frontend.execution?.translatorCommit !== approvedTranslator ||
      (!sameCommit && (historicalTranslator !== meta.sourceCommit || frontend.execution?.workflowCommit === meta.sourceCommit)) ||
      !/^[0-9a-f]{40}$/.test(frontend.execution?.workflowCommit || '') ||
      !/^[0-9a-f]{40}$/.test(frontend.execution?.translatorCommit || '') ||
      frontend.execution?.workflowRunId == null)
    throw Error('normal and frontend evidence do not share the same source, Bridge, and inventory hashes')
  if (!Array.isArray(frontend.results) || frontend.results.length !== manifest.files.length)
    throw Error('frontend evidence does not cover the exact manifest')
  if (frontend.execution?.workflowRunId == null)
    throw Error('frontend evidence lacks workflow identity metadata')

  const expectedInventory = new Map(normal.inventory.rows.map(row => [row.file, row]))
  const normalCoverageByFile = new Map(normal.coverage.files.map(row => [row.file, row]))
  const frontByFile = new Map()
  let recovered = 0
  const fileRows = normal.coverage.files.map(summary => {
    const original = normal.results.get(summary.file)
    if (!original) throw Error(`ordinary survey omitted ${summary.file}`)
    return { file: summary.file, normal: original, summary, frontendRecovery: null }
  })
  const fileRowsByFile = new Map(fileRows.map(row => [row.file, row]))
  for (let i = 0; i < frontend.results.length; i++) {
    const row = frontend.results[i]
    const expected = manifest.files[i]
    if (!row || row.file !== expected.file || frontByFile.has(row.file))
      throw Error('frontend evidence rows differ from the pinned manifest order')
    const raw = normal.results.get(row.file)
    const inventoryRow = expectedInventory.get(row.file)
    const summary = normalCoverageByFile.get(row.file)
    if (!raw || !inventoryRow || !summary || summary.status !== raw.status ||
        raw.status !== 'frontend-or-driver-error' ||
        (raw.mapping || []).length !== 0)
      throw Error(`frontend recovery is not tied to an actual zero-mapping frontend failure: ${row.file}`)
    if (row.baselineCandidateCount !== inventoryRow.candidates.length ||
        JSON.stringify(candidateMultiset(expected.candidates)) !== JSON.stringify(candidateMultiset(inventoryRow.candidates)))
      throw Error(`frontend candidates differ from the ordinary inventory for ${row.file}`)
    if (row.previouslyMappedSources !== 0 || row.fullFileChecked !== false ||
        !Number.isSafeInteger(row.verifiedDeclarations) || row.verifiedDeclarations < 0 ||
        row.verifiedDeclarations > inventoryRow.candidates.length)
      throw Error(`frontend recovery overclaims source or file coverage for ${row.file}`)
    if (row.verifiedDeclarations && (!Array.isArray(row.isabelle?.checkedLemmaIds) ||
        row.verifiedDeclarations > row.isabelle.checkedLemmaIds.length || row.oracle?.ok !== true))
      throw Error(`frontend proof credit lacks independent Isabelle/oracle checks for ${row.file}`)
    recovered += row.verifiedDeclarations
    fileRowsByFile.get(row.file).frontendRecovery = row
    frontByFile.set(row.file, row)
  }
  const normalVerified = normal.coverage.guided + normal.coverage.reproved
  const total = normal.inventory.rows.reduce((sum, row) => sum + row.candidates.length, 0)
  if (!Number.isSafeInteger(normalVerified) || normalVerified < 0 || normalVerified + recovered > total)
    throw Error('combined proof credit exceeds the official candidate denominator')
  return { schema: 1, source: 'same-commit-joint-survey-and-frontend-evidence',
    upstreamCommit: PINNED_COMMIT,
    execution: { sourceCommit: meta.sourceCommit, normalWorkflowRunId: meta.workflowRunId,
      translatorCommit: frontend.execution.translatorCommit,
      frontendWorkflowCommit: frontend.execution.workflowCommit,
      normalShardAttempts: meta.shardAttempts, frontendWorkflowRunId: frontend.execution.workflowRunId,
      frontendShardAttempts: frontend.execution.shardAttempts ??
        [{ shard: null, attempt: frontend.execution.workflowAttempt }] },
    hashes: { inventorySha256: normal.inventorySha256, bridgeSha256: meta.bridgeSha256 },
    scope: { inventoryFiles: normal.inventory.rows.length, officialFiles: surveyedFiles.size,
      surveyedCandidateFiles: surveyedFiles.size, frontendRecoveryFiles: frontByFile.size,
      allOfficialSurveyFilesRetained: true, fullFileCheckedByFrontendRecovery: false },
    totals: { officialCandidates: total, ordinaryVerified: normalVerified,
      frontendSupplementalVerified: recovered, combinedVerified: normalVerified + recovered,
      unverified: total - normalVerified - recovered },
    ordinaryStatuses: normal.coverage.counts,
    files: fileRows }
}

function validateSurveyCandidateFiles(normal) {
  if (!Array.isArray(normal.inventory.rows) || !Array.isArray(normal.coverage.files))
    throw Error('ordinary survey inventory or coverage file list is invalid')
  const candidateFiles = new Set()
  const inventoryFiles = new Set()
  for (const row of normal.inventory.rows) {
    if (!row || typeof row.file !== 'string' || !row.file || inventoryFiles.has(row.file) ||
        !Array.isArray(row.candidates)) throw Error('ordinary inventory has invalid or duplicate file rows')
    inventoryFiles.add(row.file)
    if (row.candidates.length) candidateFiles.add(row.file)
  }
  if (normal.results.size !== candidateFiles.size || normal.coverage.files.length !== candidateFiles.size ||
      [...candidateFiles].some(file => !normal.results.has(file)))
    throw Error('ordinary results and coverage must contain exactly the candidate-bearing inventory files')
  const summaryFiles = new Set()
  for (const row of normal.coverage.files) {
    if (!row || typeof row.file !== 'string' || summaryFiles.has(row.file) || !candidateFiles.has(row.file))
      throw Error('ordinary coverage contains a duplicate or non-candidate file')
    summaryFiles.add(row.file)
  }
  for (const [file, result] of normal.results) {
    if (!candidateFiles.has(file) || !result || result.file !== file)
      throw Error('ordinary results contain a non-candidate or mismatched file')
  }
  return candidateFiles
}

export function selectCurrentFrontendFailures(normal, pinnedManifest) {
  if (!normal?.metadata || !normal?.inventory || !(normal.results instanceof Map))
    throw Error('frontend selection requires validated current ordinary survey artifacts')
  validateSurveyCandidateFiles(normal)
  validateFrontendEvidenceManifest(pinnedManifest)
  const pinnedByFile = new Map(pinnedManifest.files.map(row => [row.file, row]))
  const files = []
  for (const inventoryRow of normal.inventory.rows) {
    const result = normal.results.get(inventoryRow.file)
    if (!result || result.status !== 'frontend-or-driver-error' || (result.mapping || []).length !== 0 ||
        !Array.isArray(inventoryRow.candidates) || inventoryRow.candidates.length === 0) continue
    const pinned = pinnedByFile.get(inventoryRow.file)
    if (pinned && JSON.stringify(candidateMultiset(pinned.candidates)) !==
        JSON.stringify(candidateMultiset(inventoryRow.candidates)))
      throw Error(`current survey and pinned frontend candidates differ for ${inventoryRow.file}`)
    const candidates = pinned?.candidates ?? inventoryRow.candidates.map(([line, kind], occurrence) =>
      ({ line, kind, occurrence }))
    files.push({ file: inventoryRow.file, status: result.status, previouslyMappedSources: 0,
      possibleDeclarations: inventoryRow.candidates.length, candidates })
  }
  const runId = Number(normal.metadata.workflowRunId)
  const attempt = Number(normal.metadata.workflowAttempt)
  if (!Number.isSafeInteger(runId) || runId <= 0 || !Number.isSafeInteger(attempt) || attempt <= 0)
    throw Error('current survey run identity is invalid')
  const selected = { ...pinnedManifest, baseline: { runId, attempt,
    inventorySha256: normal.inventorySha256, files: files.length,
    candidates: files.reduce((sum, row) => sum + row.possibleDeclarations, 0) }, files }
  validateFrontendEvidenceManifest(selected)
  return selected
}

export function loadFrontendEvidenceArtifacts(frontendRoot, manifest, normal) {
  const root = resolve(frontendRoot)
  const names = readdirSync(root).filter(name => /^frontend-evidence-shard-\d+$/.test(name))
    .sort((a, b) => Number(a.slice('frontend-evidence-shard-'.length)) - Number(b.slice('frontend-evidence-shard-'.length)))
  if (!names.length && manifest.files.length === 0) return { schema: 1, upstreamCommit: PINNED_COMMIT,
    bridgeSha256: normal.metadata.bridgeSha256,
    execution: { sourceCommit: normal.metadata.sourceCommit,
      workflowRunId: process.env.GITHUB_RUN_ID ?? normal.metadata.workflowRunId,
      workflowAttempt: process.env.GITHUB_RUN_ATTEMPT ?? '1', shardAttempts: [] },
    baseline: manifest.baseline, results: [] }
  if (!names.length || names.some((name, i) => name !== `frontend-evidence-shard-${i}`))
    throw Error('frontend recovery artifacts must be a contiguous shard set')
  const shards = []
  for (let shard = 0; shard < names.length; shard++) {
    const dir = join(root, names[shard])
    const report = JSON.parse(readFileSync(join(dir, 'frontend-evidence-report.json'), 'utf8'))
    shards.push({ report, artifactRoot: join(dir, 'recovery') })
  }
  return aggregateFrontendEvidenceReports({ manifest, shards, shardCount: names.length })
}

function parseExpectedOptions(args) {
  const positional = [], expected = { expectedRunId: null, expectedSourceCommit: null }
  for (let i = 0; i < args.length; i++) {
    if (args[i] === '--expect-run-id') expected.expectedRunId = args[++i]
    else if (args[i] === '--expect-source-commit') expected.expectedSourceCommit = args[++i]
    else positional.push(args[i])
  }
  if ((expected.expectedRunId === null) !== (expected.expectedSourceCommit === null))
    throw Error('--expect-run-id and --expect-source-commit must be supplied together')
  return { positional, expected }
}

function main(args) {
  const { positional, expected } = parseExpectedOptions(args)
  if (positional[0] === '--select') {
    if (positional.length !== 4) throw Error('usage: node frontend-joint-coverage.mjs --select <normal-20-shard-artifacts> <manifest.json> <selected-manifest.json> [--expect-run-id ID --expect-source-commit SHA]')
    const [normalRoot, manifestPath, outputPath] = positional.slice(1).map(arg => resolve(arg))
    const normal = loadNormalSurveyArtifacts(normalRoot, expected)
    const selected = selectCurrentFrontendFailures(normal, JSON.parse(readFileSync(manifestPath, 'utf8')))
    writeFileSync(outputPath, JSON.stringify(selected, null, 2) + '\n')
    console.log(JSON.stringify({ files: selected.baseline.files, candidates: selected.baseline.candidates }, null, 2))
    return
  }
  if (positional.length !== 4) throw Error('usage: node frontend-joint-coverage.mjs <normal-20-shard-artifacts> <frontend-shards-dir> <manifest.json> <output.json> [--expect-run-id ID --expect-source-commit SHA]')
  const [normalRoot, frontendRoot, manifestPath, outputPath] = positional.map(arg => resolve(arg))
  const manifest = JSON.parse(readFileSync(manifestPath, 'utf8'))
  const normal = loadNormalSurveyArtifacts(normalRoot, expected)
  const frontend = loadFrontendEvidenceArtifacts(frontendRoot, manifest, normal)
  const coverage = buildFrontendJointCoverage({ normal, frontend, manifest })
  writeFileSync(resolve(outputPath), JSON.stringify(coverage, null, 2) + '\n')
  console.log(JSON.stringify(coverage.totals, null, 2))
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { main(process.argv.slice(2)) }
  catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode = 2 }
}
