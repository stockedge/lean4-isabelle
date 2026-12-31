#!/usr/bin/env node
import { readFileSync, writeFileSync, appendFileSync, mkdirSync, rmSync, copyFileSync, renameSync, existsSync, mkdtempSync, readdirSync, statSync } from 'node:fs'
import { resolve, join, dirname, relative, basename } from 'node:path'
import { spawn, spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { tmpdir } from 'node:os'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { verifyRecoveryEvidence } from './survey-recovery-report.mjs'

const here = dirname(fileURLToPath(import.meta.url))
export const focusedWorkspaceFiles = [
  'survey.mjs', 'survey-sharding.mjs', 'survey-batch.mjs', 'literal-string-pos-timeout.mjs', 'survey-provenance.mjs',
  'survey-manifest-recovery.mjs', 'survey-recovery-report.mjs', 'survey-large-arithmetic.mjs',
  'fixture.mjs', 'negative.mjs', 'verif-survey.mjs', 'survey-status.mjs', 'official-elab.mjs',
  'parser-inventory.mjs', 'declaration-audit.mjs', 'Bridge.lean'
]
const pinnedCommit = '6be762c4573d467cf3159beda61a8e74cc269a36'
export const focusedDatatypePruningRegressionFixtures = [
  'tests/elab/structPrivateFieldBug2.lean',
  'tests/elab/diamond12.lean',
  'tests/elab/simp_proj_transparency_issue.lean',
  'tests/elab/toFieldNameIssue.lean',
  'tests/elab/zetaDeltaIssue.lean',
  'tests/elab/415.lean',
  'tests/elab/simpVarHead.lean'
]
const allowedNegativeFixtures = new Set([
  'tests/lake/tests/challenge-olean-issue/Solution.lean',
  'tests/lake/tests/check-audit-reject/Solution.lean'
])

export function selectFixtures(input, inventory, limit = 10) {
  const paths = input.split(/\r?\n/).map(path => path.trim()).filter(Boolean)
  if (!paths.length) throw new Error('provide at least one exact fixture path')
  if (paths.length > limit) throw new Error(`at most ${limit} fixture paths are allowed`)
  if (new Set(paths).size !== paths.length) throw new Error('fixture paths must be unique')
  const candidates = inventory.rows.filter(row => row.candidates?.length)
  return paths.map(path => {
    if (path.includes('\\') || path.startsWith('/') || path.split('/').includes('..'))
      throw new Error(`invalid repository-relative fixture path: ${path}`)
    const row = inventory.rows.find(candidate => candidate.file === path)
    if (!row) throw new Error(`fixture path is not in the pinned Lean inventory: ${path}`)
    if (!row.candidates?.length) throw new Error(`fixture has no theorem candidates: ${path}`)
    const matches = candidates.filter(row => row.file.includes(path))
    if (matches.length !== 1 || matches[0].file !== path)
      throw new Error(`fixture path must match exactly one inventory entry: ${path}`)
    return { path, row, index: candidates.indexOf(row) }
  })
}

export function selectFocusedFixtures(input, inventory) {
  const requestedPaths = input.split(/\r?\n/).map(path => path.trim()).filter(Boolean)
  const requiredPaths = focusedDatatypePruningRegressionFixtures.filter(path => !requestedPaths.includes(path))
  return selectFixtures([...requestedPaths, ...requiredPaths].join('\n'), inventory, 17)
}

function theoryBlocks(text) {
  const blocks = text.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
  return { header: blocks.shift() ?? '', blocks }
}

function hasOracleGuard(block, id) {
  const ranges = Array.from(block.matchAll(/^lemma (range_\d+_\d+):/gm), match => match[1])
  const names = [id, ...ranges].join(' ')
  const audit = `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${names}}) then () else error "oracle dependency: ${id}"\\<close>`
  return block.trimEnd().endsWith('\n' + audit)
}

export function verifyGeneratedDatatypeClosure(text) {
  const declarationLines = text.split(/\r?\n/).filter(line => /^datatype bridge_data\d+\b/.test(line))
  const declared = new Set()
  for (const line of declarationLines) {
    for (const pattern of [/\bbridge_data\d+\b/g, /\bBridgeC\d+_\d+\b/g, /\bbridge_field\d+_\d+\b/g])
      for (const match of line.matchAll(pattern)) declared.add(match[0])
  }
  for (const pattern of [/\bbridge_data\d+\b/g, /\bBridgeC\d+_\d+\b/g, /\bbridge_field\d+_\d+\b/g]) {
    for (const match of text.matchAll(pattern)) {
      if (!declared.has(match[0])) return { ok: false, reason: `generated datatype identifier is undeclared: ${match[0]}` }
    }
  }
  return { ok: true }
}

export function verifyFocusedResult(text, selected, artifactDir) {
  const fail = reason => ({ ok: false, reason })
  const lines = text.split(/\r?\n/).filter(line => line.trim())
  if (lines.length !== 1) return fail(`expected one result record, found ${lines.length}`)
  let record
  try { record = JSON.parse(lines[0]) }
  catch (error) { return fail(`invalid result JSON: ${error.message}`) }
  if (record.file !== selected.path) return fail(`result path mismatch: ${record.file}`)
  if (record.status === 'expected-hol-rejection' && allowedNegativeFixtures.has(record.file))
    return { ok: true, status: record.status, verified: 0 }
  const recoveredComplete = record.status === 'manifest-recovery-checked'
  if (record.status !== 'batch-checked' && !recoveredComplete)
    return fail(`focused fixture did not fully check: ${record.status}`)
  if (record.theory !== `Survey${selected.index}`) return fail('theory name does not preserve the inventory index')
  if (record.possibleDeclarations !== selected.row.candidates.length) return fail('declaration count differs from inventory')
  if (!Array.isArray(record.sources) || record.sources.some(source => !Array.isArray(source) || typeof source[0] !== 'number' || typeof source[1] !== 'string') ||
      !Array.isArray(record.missing) || record.missing.length || !Array.isArray(record.rejected))
    return fail('source, missing, or rejected fields are invalid')
  const sourceLines = record.sources.map(source => source?.[0]).sort((a, b) => a - b)
  const candidateLines = selected.row.candidates.map(candidate => candidate[0])
  if (JSON.stringify(sourceLines) !== JSON.stringify(candidateLines)) return fail('source lines differ from inventory')
  if (record.rejected.length) return fail('fully checked result contains rejected declarations')
  const theoryDir = join(artifactDir, 'survey')
  const theoryFiles = readdirSync(theoryDir).filter(name => /^Survey.*\.thy$/.test(name))
  if (!theoryFiles.length) return fail('focused survey produced no generated theory')
  for (const name of theoryFiles) {
    const closure = verifyGeneratedDatatypeClosure(readFileSync(join(theoryDir, name), 'utf8'))
    if (!closure.ok) return fail(`${name}: ${closure.reason}`)
  }
  if (recoveredComplete) {
    try {
      const evidence = verifyRecoveryEvidence({theory:record.theory,status:record.status,recovery:record.recovery,
        parts:record.parts||[],mapping:record.mapping||[],sources:record.sources,missing:record.missing,
        unresolvedDiagnostics:record.unresolvedDiagnostics||[],rejected:record.rejected,programs:record.programs||[],
        expectedLines:selected.row.candidates.map(candidate=>candidate[0]),
        readTheory:name=>{if(basename(name)!==name)throw Error('invalid recovery theory path');return readFileSync(join(artifactDir,'survey',`${name}.thy`),'utf8')},
        readArtifact:name=>{if(basename(name)!==name)throw Error('invalid recovery snapshot path');return readFileSync(join(artifactDir,'survey',name),'utf8')},requireOracles:true})
      const remaining = new Set(record.sources.map(source=>source[1]))
      const names = evidence.mapRows.map(item=>item.match(/^l\d+ (.+) #\[/)?.[1]).filter(Boolean)
      for (const program of record.programs||[]) names.push(program.slice('PROGRAM '.length))
      for (const name of names) if (!remaining.delete(name)) return fail(`recovered mapping contains unknown source: ${name}`)
      if (remaining.size) return fail('some recovered source names are not mapped')
      return {ok:true,status:record.status,verified:evidence.checkedRows.length}
    } catch (error) { return fail(error instanceof Error ? error.message : String(error)) }
  }
  if (!Array.isArray(record.parts) || !record.parts.length || !Array.isArray(record.mapping) || !record.mapping.length)
    return fail('checked theory parts or mapping are missing')

  const theoryPath = join(artifactDir, 'survey', `${record.theory}.thy`)
  if (!existsSync(theoryPath)) return fail(`missing ${record.theory}.thy`)
  const { header, blocks } = theoryBlocks(readFileSync(theoryPath, 'utf8'))
  if (!header.startsWith(`theory ${record.theory} imports `)) return fail('invalid theory header')
  const all = []
  const names = []
  for (const part of record.parts) {
    if (!part || typeof part.name !== 'string' || !part.name.startsWith(record.theory) || part.status !== 'batch-checked' || !Array.isArray(part.map))
      return fail('focused fixture contains an unconfirmed or invalid theory part')
    if (!new RegExp(`^Survey${selected.index}(P[0-9]+[LR]*)?$`).test(part.name)) return fail('invalid theory part name')
    const partPath = join(artifactDir, 'survey', `${part.name}.thy`)
    if (!existsSync(partPath)) return fail(`missing ${part.name}.thy`)
    const partText = readFileSync(partPath, 'utf8')
    const ids = Array.from(partText.matchAll(/^lemma (l\d+):/gm), match => match[1])
    if (JSON.stringify(ids) !== JSON.stringify(part.map.map(item => item.split(' ')[0]))) return fail(`${part.name} lemma IDs differ from result mapping`)
    const segment = blocks.slice(all.length, all.length + ids.length)
    const partHeader = header.replace(`theory ${record.theory} `, `theory ${part.name} `)
    if (partText !== partHeader + segment.join('') + 'end\n') return fail(`${part.name} differs from the original theory`)
    for (const [i, id] of ids.entries()) {
      if (!hasOracleGuard(segment[i], id)) return fail(`${id} is missing its oracle guard`)
      const match = part.map[i].match(/^l\d+ (.+) #\[.*\] (?:true|false)$/)
      if (!match) return fail(`invalid statement mapping for ${id}`)
      names.push(match[1])
    }
    all.push(...part.map)
  }
  if (all.length !== blocks.length) return fail('parts do not cover original theory')
  if (JSON.stringify(record.mapping) !== JSON.stringify(all)) return fail('mapping differs from checked parts')
  for (const program of record.programs ?? []) names.push(program.slice('PROGRAM '.length))
  const remaining = new Set(record.sources.map(source => source[1]))
  for (const name of names) if (!remaining.delete(name)) return fail(`mapping contains an unknown source name: ${name}`)
  if (remaining.size) return fail('some source names are not mapped')
  return { ok: true, status: record.status, verified: all.length }
}

function run(command, args, cwd, env = process.env) {
  return spawnSync(command, args, { cwd, env, encoding: 'utf8', maxBuffer: 8_000_000 })
}

function writeFailure(root, message) {
  mkdirSync(root, { recursive: true })
  writeFileSync(join(root, 'failure.json'), JSON.stringify({ error: message }, null, 2) + '\n')
}

function makeWorkspace(inventory, upstream) {
  const workspace = mkdtempSync(join(tmpdir(), 'focused-survey-'))
  for (const name of focusedWorkspaceFiles)
    copyFileSync(join(here, name), join(workspace, name))
  mkdirSync(join(workspace, 'build'), { recursive: true })
  writeFileSync(join(workspace, 'build', 'inventory.json'), JSON.stringify(inventory))
  return { workspace, upstream }
}

export function focusedTimeoutMs(value = 75) {
  const minutes = Number(value)
  if (!Number.isSafeInteger(minutes) || minutes < 1 || minutes > 300)
    throw new RangeError('focused timeout must be between 1 and 300 minutes')
  return minutes * 60_000
}

export function copySurveyOutput(workspace, destination, copied = new Map(), force = false) {
  const source = join(workspace, 'build', 'survey')
  if (!existsSync(source)) return copied
  const target = join(destination, 'survey')
  mkdirSync(target, { recursive: true })
  function visit(directory) {
    for (const entry of readdirSync(directory, { withFileTypes: true })) {
      const path = join(directory, entry.name)
      if (entry.isDirectory()) { visit(path); continue }
      if (!entry.isFile()) continue
      let stat
      try { stat = statSync(path) }
      catch (error) { if (error.code === 'ENOENT') continue; throw error }
      const stamp = `${stat.size}:${stat.mtimeMs}`
      if (!force && copied.get(path) === stamp) continue
      const destinationPath = join(target, relative(source, path))
      mkdirSync(dirname(destinationPath), { recursive: true })
      const temporaryPath = `${destinationPath}.tmp`
      try {
        copyFileSync(path, temporaryPath)
        renameSync(temporaryPath, destinationPath)
        const after = statSync(path)
        if (after.size === stat.size && after.mtimeMs === stat.mtimeMs)
          copied.set(path, `${after.size}:${after.mtimeMs}`)
        else copied.delete(path)
      } catch (error) {
        rmSync(temporaryPath, { force: true })
        if (error.code === 'ENOENT') continue
        throw error
      }
    }
  }
  visit(source)
  return copied
}

export function runSurveyAndPersist(command, args, cwd, env, timeoutMs, workspace, artifactDir, syncIntervalMs = 5000, readyMarker = null) {
  return new Promise(resolvePromise => {
    const logPath = join(artifactDir, 'runner.log')
    const copied = new Map()
    let timedOut = false
    let spawnError
    let settled = false
    let forceKill
    let timeout
    let syncInterval
    let readyOutput = ''
    const startTimeout = () => {
      if (timeout) return
      timeout = setTimeout(() => {
        timedOut = true
        child.kill('SIGTERM')
        forceKill = setTimeout(() => child.kill('SIGKILL'), 10000)
      }, timeoutMs)
      timeout.unref?.()
    }
    const finish = (status, signal) => {
      if (settled) return
      settled = true
      clearTimeout(timeout)
      clearTimeout(forceKill)
      if (syncInterval) clearInterval(syncInterval)
      copySurveyOutput(workspace, artifactDir, copied, true)
      resolvePromise({ status: timedOut ? null : status, signal,
        error: timedOut ? { code: 'ETIMEDOUT', message: 'focused survey timed out' } : spawnError })
    }
    writeFileSync(logPath, '')
    copySurveyOutput(workspace, artifactDir, copied)
    const child = spawn(command, args, { cwd, env, stdio: ['ignore', 'pipe', 'pipe'] })
    child.stdout.on('data', chunk => {
      appendFileSync(logPath, chunk)
      if (readyMarker && !timeout) {
        readyOutput += chunk.toString()
        if (readyOutput.includes(readyMarker)) startTimeout()
      }
    })
    child.stderr.on('data', chunk => appendFileSync(logPath, chunk))
    child.once('error', error => { spawnError = error; finish(null, null) })
    child.once('close', finish)
    syncInterval = setInterval(() => copySurveyOutput(workspace, artifactDir, copied), syncIntervalMs)
    if (!readyMarker) startTimeout()
  })
}

export async function runFocused({ fixtureInput, repo = here, upstream = join(repo, 'upstream'), timeoutMinutes = process.env.FOCUSED_TIMEOUT_MINUTES ?? 75 }) {
  const limitMs = focusedTimeoutMs(timeoutMinutes)
  const timeoutMs = Math.max(1, limitMs - Math.min(60_000, Math.floor(limitMs * 0.05)))
  const outputRoot = join(repo, 'build', 'focused')
  rmSync(outputRoot, { recursive: true, force: true })
  mkdirSync(outputRoot, { recursive: true })
  const fullInventoryPath = join(repo, 'build', 'inventory.json')
  const audit = run(process.execPath, [join(repo, 'audit.mjs'), upstream], repo)
  writeFileSync(join(outputRoot, 'audit.log'), (audit.stdout ?? '') + '\n' + (audit.stderr ?? ''))
  if (audit.status !== 0) throw new Error(`inventory audit failed: ${audit.error?.message ?? audit.stderr ?? audit.stdout}`)
  const fullInventory = JSON.parse(readFileSync(fullInventoryPath, 'utf8'))
  if (fullInventory.summary?.commit !== pinnedCommit) throw new Error('inventory is not the pinned Lean upstream commit')
  const selected = selectFocusedFixtures(fixtureInput, fullInventory)
  writeFileSync(join(outputRoot, 'inventory.json'), JSON.stringify(fullInventory, null, 2) + '\n')

  const outcomes = []
  let failed = false
  for (const item of selected) {
    const id = `${String(item.index).padStart(5, '0')}-${createHash('sha256').update(item.path).digest('hex').slice(0, 12)}`
    const artifactDir = join(outputRoot, id)
    mkdirSync(artifactDir, { recursive: true })
    writeFileSync(join(artifactDir, 'fixture.json'), JSON.stringify({ path: item.path, globalCandidateIndex: item.index, commit: fullInventory.summary.commit, candidates: item.row.candidates }, null, 2) + '\n')
    const isolated = makeWorkspace(fullInventory, upstream)
    let survey
    try {
      survey = await runSurveyAndPersist(process.execPath, [join(isolated.workspace, 'survey.mjs'), upstream, item.path],
        isolated.workspace, process.env, timeoutMs, isolated.workspace, artifactDir)
      const resultsPath = join(artifactDir, 'survey', 'results.jsonl')
      const checked = existsSync(resultsPath)
        ? verifyFocusedResult(readFileSync(resultsPath, 'utf8'), item, artifactDir)
        : { ok: false, reason: 'survey produced no results.jsonl' }
      const ok = survey.status === 0 && checked.ok
      outcomes.push({ path: item.path, globalCandidateIndex: item.index, surveyStatus: survey.status, checked, ok })
      if (!ok) failed = true
    } finally { rmSync(isolated.workspace, { recursive: true, force: true }) }
  }
  writeFileSync(join(outputRoot, 'summary.json'), JSON.stringify({ commit: pinnedCommit, outcomes }, null, 2) + '\n')
  return { ok: !failed, outcomes }
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    const result = await runFocused({ fixtureInput: process.env.FOCUSED_FIXTURE_PATHS ?? '' })
    if (!result.ok) process.exitCode = 1
  } catch (error) {
    writeFailure(join(here, 'build', 'focused'), error.message)
    process.stderr.write(`${error.message}\n`)
    process.exitCode = 1
  }
}
