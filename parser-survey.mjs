#!/usr/bin/env node
// Translate parser-only source locations in separate ParserAddN theories.
// Existing SurveyN artifacts and result records are never rewritten.
import { execFileSync, spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { delimiter, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { readFixture } from './fixture.mjs'
import { surveyInvocation } from './verif-survey.mjs'
import { PINNED_COMMIT } from './parser-inventory.mjs'

const here = fileURLToPath(new URL('.', import.meta.url))

export function prepareParserSurveyInput(source, parserCandidates, selectedLines = undefined) {
  const replacements = []
  const selected = selectedLines === undefined ? undefined : new Set(selectedLines)
  let nextName = 0
  for (const candidate of parserCandidates.filter(item => item.kind === 'example' && (!selected || selected.has(item.line)))) {
    const lines = source.split(/\r?\n/)
    const lineIndex = candidate.line - 1
    if (lineIndex < 0 || lineIndex >= lines.length) throw Error(`example line outside source: ${candidate.line}`)
    const line = lines[lineIndex]
    const chars = [...line]
    const column = candidate.column
    if (chars.slice(column, column + 7).join('') !== 'example')
      throw Error(`parser example does not start at recorded column ${candidate.line}:${column}`)
    const prefix = chars.slice(0, column).join('').trimEnd()
    const modifier = /(?:^|\s)(?:noncomputable|partial|unsafe)$/.test(prefix) ? 'def' : 'noncomputable def'
    replacements.push({ lineIndex, column, end: column + 7, text: `${modifier} SurveyExample${++nextName}` })
  }
  const lines = source.split(/\r?\n/)
  for (const lineIndex of new Set(replacements.map(item => item.lineIndex))) {
    let chars = [...lines[lineIndex]]
    for (const item of replacements.filter(entry => entry.lineIndex === lineIndex).sort((a, b) => b.column - a.column)) {
      chars = [...chars.slice(0, item.column), ...[...item.text], ...chars.slice(item.end)]
    }
    lines[lineIndex] = chars.join('')
  }
  return lines.join('\n')
}

export function expectedLineCounts(candidates, selectedLines) {
  const selected = new Set(selectedLines)
  const counts = new Map()
  for (const candidate of candidates) if (selected.has(candidate.line))
    counts.set(candidate.line, (counts.get(candidate.line) || 0) + 1)
  return Object.fromEntries([...counts].sort((a, b) => a[0] - b[0]))
}

export function classifyLineGroups({ expected, sources, additionCounts = {}, rejectedNames = [], programNames = [], isabellePassed }) {
  const byLine = new Map()
  for (const source of sources) {
    if (!byLine.has(source.line)) byLine.set(source.line, [])
    const status = rejectedNames.includes(source.name) ? 'rejected' : programNames.includes(source.name) ? 'program' : 'proof'
    byLine.get(source.line).push({ ...source, status })
  }
  return Object.entries(expected).map(([rawLine, count]) => {
    const line = Number(rawLine)
    const rows = byLine.get(line) || []
    const rejected = rows.filter(row => row.status === 'rejected').length
    const programs = rows.filter(row => row.status === 'program').length
    const proofs = rows.filter(row => row.status === 'proof').length
    const status = rows.length !== count ? 'source-count-mismatch' : rejected ? 'contains-rejected-source' :
      programs === count ? 'program-only' : programs ? 'mixed-program-and-proof' :
      isabellePassed && proofs === count ? 'oracle-checked' : 'isabelle-unconfirmed'
    return { line, parserCandidateCount: count, additiveCount: additionCounts[line] || 0,
      sourceCount: rows.length, proofCount: proofs,
      rejectedCount: rejected, programCount: programs, lineGroupStatus: status }
  })
}

export function auditOracleGuards(theory) {
  const pieces = theory.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
  pieces.shift()
  const missing = []
  const guarded = []
  for (const block of pieces) {
    const id = block.match(/^lemma (l\d+):/m)?.[1]
    if (!id) continue
    const ranges = [...block.matchAll(/^lemma (range_\d+_\d+):/gm)].map(match => match[1])
    const names = [id, ...ranges].join(' ')
    const audit = `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${names}}) then () else error "oracle dependency: ${id}"\\<close>`
    if (block.trimEnd().endsWith('\n' + audit)) guarded.push(id)
    else missing.push(id)
  }
  return { expected: (theory.match(/^lemma l\d+:/gm) || []).length, guarded, missing,
    ok: missing.length === 0 && guarded.length === (theory.match(/^lemma l\d+:/gm) || []).length }
}

export function auditGuidedLetUnfolding(theory, { requireGuidedLet = false } = {}) {
  const blocks = theory.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m).slice(1)
  const checked = []
  const missing = []
  for (const block of blocks) {
    const id = block.match(/^lemma (l\d+):/m)?.[1]
    if (!id) continue
    const statement = block.slice(0, block.indexOf('\n'))
    const proof = block.slice(block.indexOf('\n')).split(/^ML /m, 1)[0]
    const guidedDisjunction = proof.match(/^\s*apply \(rule disjI[12]\)/m)
    if (!statement.includes('(let ') || !guidedDisjunction) continue
    const unfold = proof.indexOf('unfolding Let_def')
    if (unfold >= 0 && unfold < guidedDisjunction.index) checked.push(id)
    else missing.push(id)
  }
  if (requireGuidedLet && checked.length === 0) missing.push('no-guided-let-disjunction')
  return { checked, missing, ok: missing.length === 0 }
}

export function additiveCoverageGate(totals) {
  if (!Number.isSafeInteger(totals?.additions) || totals.additions <= 0)
    return { ok: false, reason: 'zero or invalid additive candidate count' }
  if (!Number.isSafeInteger(totals?.verifiedAdditions) || totals.verifiedAdditions !== totals.additions)
    return { ok: false, reason: `verified ${totals?.verifiedAdditions ?? 'invalid'} of ${totals.additions} additive candidates` }
  if (totals.rejectedFiles || totals.nonProofFiles || totals.unconfirmedFiles)
    return { ok: false, reason: 'unsupported, nonproof, or unconfirmed additive candidates remain' }
  return { ok: true, reason: 'all additive candidates passed Isabelle replay and oracle guards' }
}

export function validateSelectedSources({ expected, sources, mapNames = [], rejectedNames = [],
  programNames = [], unmappedNames = [] }) {
  const counts = new Map()
  for (const source of sources) counts.set(source.line, (counts.get(source.line) || 0) + 1)
  for (const [line, count] of Object.entries(expected)) if ((counts.get(Number(line)) || 0) !== count)
    return { ok: false, reason: `line ${line}: expected ${count} parser declarations, got ${counts.get(Number(line)) || 0}` }
  if (sources.length !== Object.values(expected).reduce((sum, count) => sum + count, 0))
    return { ok: false, reason: 'source declaration total differs from selected parser manifest' }
  const sourceNames = sources.map(source => source.name)
  if (new Set(sourceNames).size !== sourceNames.length) return { ok: false, reason: 'selected source names are not unique' }
  if (unmappedNames.some(name => sourceNames.includes(name))) return { ok: false, reason: 'selected source name also appears as UNMAPPED' }
  const statuses = [...mapNames, ...rejectedNames, ...programNames]
  if (new Set(statuses).size !== statuses.length) return { ok: false, reason: 'selected source has duplicate map/reject/program status' }
  if (statuses.length !== sourceNames.length || sourceNames.some(name => !statuses.includes(name)))
    return { ok: false, reason: 'selected source names do not match map/reject/program names exactly' }
  if (statuses.some(name => !sourceNames.includes(name))) return { ok: false, reason: 'map/reject/program output contains an unselected source name' }
  return { ok: true, selectedNames: sourceNames }
}

export function classifyNoNamedTheorems({ log, validation, statementCount, mapNames, rejectedNames, programNames }) {
  if (!/uncaught exception: no named theorems\s*$/.test(log) || statementCount !== 0 || mapNames.length !== 0 ||
      !validation?.ok || rejectedNames.length + programNames.length !== validation.selectedNames.length) return null
  return rejectedNames.length ? 'unsupported' : 'program-only'
}

export function additionsForCohort(inventory, cohort = 'baseline') {
  if (cohort === 'baseline') return inventory.additions || []
  if (cohort === 'partial') return inventory.partialAdditions || []
  throw Error(`unsupported additive cohort: ${cohort}`)
}

function run(command, args, opts = {}) {
  return spawnSync(command, args, { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024, ...opts })
}

export function runParserSurvey({ upstreamRoot, additionsPath, fixture, outputDir = 'build/parser-survey',
  cohort = 'baseline', lean = process.env.LEAN_BIN || 'lean', lake = process.env.LAKE_BIN || 'lake',
  isabelle = process.env.ISABELLE_BIN || 'isabelle' }) {
  const commit = execFileSync('git', ['-C', upstreamRoot, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim()
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  const leanVersion = execFileSync(lean, ['--version'], { encoding: 'utf8', timeout: 30_000 }).trim()
  if (!leanVersion.includes('version 4.37.1') || !leanVersion.includes(PINNED_COMMIT.slice(0, 12)))
    throw Error(`expected pinned Lean 4.37.1, got: ${leanVersion}`)
  const isabelleVersion = execFileSync(isabelle, ['version'], { encoding: 'utf8', timeout: 30_000 }).trim()
  if (!isabelleVersion.includes('Isabelle2025-2')) throw Error(`expected Isabelle2025-2, got: ${isabelleVersion}`)
  const inventoryBytes = readFileSync(additionsPath)
  const inventorySha256 = createHash('sha256').update(inventoryBytes).digest('hex')
  const inventory = JSON.parse(inventoryBytes.toString('utf8'))
  if (inventory.commit !== PINNED_COMMIT || inventory.source !== 'additive-parser-inventory')
    throw Error('invalid or unpinned parser additive inventory')
  if (typeof inventory.runId !== 'string' || !inventory.runId)
    throw Error('additive inventory has no execution identifier')
  const candidateRows = additionsForCohort(inventory, cohort)
  const theoryPrefix = cohort === 'baseline' ? 'ParserAdd' : 'ParserPartialAdd'
  const out = resolve(outputDir)
  mkdirSync(out, { recursive: true })
  const groups = new Map()
  for (const addition of candidateRows) {
    if (fixture && addition.file !== fixture) continue
    if (!groups.has(addition.file)) groups.set(addition.file, [])
    groups.get(addition.file).push(addition)
  }
  if (fixture && !groups.size) throw Error(`fixture has no additive parser candidates: ${fixture}`)
  if (!groups.size) throw Error('additive inventory contains zero candidates; refusing an empty proof gate')
  const parserFiles = new Map(inventory.parserFiles.map(row => [row.file, row.candidates]))
  const results = []
  const theories = []
  const driverDir = resolve(out, 'driver')
  mkdirSync(driverDir, { recursive: true })
  const bridgeObject = resolve(driverDir, 'Bridge.olean')
  const bridgeHash = createHash('sha256').update(readFileSync(resolve(here, 'Bridge.lean'))).digest('hex')
  const hashFile = resolve(driverDir, 'Bridge.source.sha256')
  const bridgeCurrent = existsSync(bridgeObject) && existsSync(hashFile) && readFileSync(hashFile, 'utf8').trim() === bridgeHash
  if (!bridgeCurrent) {
    const compile = run(lean, ['-o', bridgeObject, resolve(here, 'Bridge.lean')],
      { cwd: resolve(here), timeout: process.platform === 'win32' ? 600_000 : 300_000 })
    const compileLog = `${compile.stdout || ''}\n${compile.stderr || ''}${compile.error ? `\n${compile.error.message}` : ''}`
    writeFileSync(resolve(out, 'bridge-build.log'), compileLog)
    if (compile.status !== 0) throw Error(`failed to compile Bridge.lean: ${compileLog.slice(-3000)}`)
    writeFileSync(hashFile, bridgeHash + '\n')
  }
  const launch = resolve(driverDir, 'Launch.lean')
  writeFileSync(launch, 'import Bridge\n')
  const leanEnv = { ...process.env, LEAN_PATH: [driverDir, process.env.LEAN_PATH].filter(Boolean).join(delimiter) }

  for (const [index, [file, additions]] of [...groups.entries()].entries()) {
    const candidates = parserFiles.get(file)
    if (!candidates) {
    results.push({ id: `${theoryPrefix}${index}`, file, status: 'unresolved-parser-candidates-missing', additions })
      continue
    }
    const lines = [...new Set(additions.map(candidate => candidate.line))].sort((a, b) => a - b)
    const expected = expectedLineCounts(candidates, lines)
    const additionCounts = Object.fromEntries(lines.map(line => [line, additions.filter(row => row.line === line).length]))
    const source = readFixture(upstreamRoot, file)
    let prepared
    try { prepared = prepareParserSurveyInput(source, candidates, lines) }
    catch (error) {
      results.push({ id: `${theoryPrefix}${index}`, file, status: 'example-rewrite-error', additions, detail: error.message })
      continue
    }
    const theoryName = `${theoryPrefix}${index}`
    const dir = resolve(out, theoryName)
    mkdirSync(dir, { recursive: true })
    const input = resolve(dir, 'Input.lean'), manifest = resolve(dir, 'lines'), output = resolve(dir, 'Replay.thy')
    writeFileSync(input, prepared)
    writeFileSync(manifest, lines.join(','))
    const invocation = surveyInvocation({ file, root: upstreamRoot, bridge: launch,
      input, output, manifest, base: dir, lean, lake })
    const proc = run(invocation.command, invocation.args, { cwd: invocation.cwd,
      env: leanEnv, timeout: process.platform === 'win32' ? 300_000 : 120_000 })
    const log = `${proc.stdout || ''}\n${proc.stderr || ''}${proc.error ? `\n${proc.error.message}` : ''}`
    writeFileSync(resolve(dir, 'runner.log'), log)
    const sources = [...log.matchAll(/^SOURCE (\d+) (.+)$/gm)].map(match => ({ line: Number(match[1]), name: match[2] }))
    const rejects = log.split(/\r?\n/).filter(line => line.startsWith('REJECT '))
    const programs = log.split(/\r?\n/).filter(line => line.startsWith('PROGRAM '))
    const unmapped = log.split(/\r?\n/).filter(line => line.startsWith('UNMAPPED '))
    const rejectNames = rejects.map(line => line.trim().split(/\s+/)[2]).filter(Boolean)
    const programNames = programs.map(line => line.slice('PROGRAM '.length).trim())
    const unmappedNames = unmapped.map(line => line.slice('UNMAPPED '.length).trim())
    const mapLines = log.split(/\r?\n/).filter(line => /^l\d+ .* (true|false)$/.test(line))
    const mapNames = mapLines.map(line => line.match(/^l\d+ (.+?) #\[/)?.[1]).filter(Boolean)
    const validation = validateSelectedSources({ expected, sources, mapNames, rejectedNames: rejectNames,
      programNames, unmappedNames })
    const sourceCount = Object.values(expected).reduce((sum, count) => sum + count, 0)
    if (proc.status !== 0 || !readable(output)) {
      const noTheoremsStatus = classifyNoNamedTheorems({ log, validation, statementCount: 0,
        mapNames, rejectedNames: rejectNames, programNames })
      if (noTheoremsStatus) {
      results.push({ id: theoryName, file, status: noTheoremsStatus, additions, expected,
          sourceCount, sources, statementCount: 0, rejects, programs, unmapped,
          lineGroups: classifyLineGroups({ expected, sources, additionCounts, rejectedNames: rejectNames,
            programNames, isabellePassed: false }) })
        continue
      }
      results.push({ id: theoryName, file, status: proc.error?.code === 'ETIMEDOUT' ? 'timeout' : 'lean-elaboration-error',
        additions, expected, sourceCount: sources.length, validation, rejects, programs, unmapped, detail: log.slice(-4000) })
      continue
    }
    const thy = readFileSync(output, 'utf8')
    const statements = (thy.match(/^lemma l\d+:/gm) || []).length
    const oracleGuards = auditOracleGuards(thy)
    if (!validation.ok || statements + rejects.length + programs.length !== sourceCount || statements !== mapLines.length) {
      results.push({ id: theoryName, file, status: 'source-count-mismatch', additions, expected,
        sourceCount, sources, validation, statementCount: statements, rejects, programs, unmapped })
      continue
    }
    if (!oracleGuards.ok) {
      results.push({ id: theoryName, file, status: 'oracle-guard-missing', additions, expected,
        sourceCount, sources, statementCount: statements, oracleGuards, rejects, programs, unmapped })
      continue
    }
    const guidedLetAudit = auditGuidedLetUnfolding(thy, {
      requireGuidedLet: cohort === 'partial' && file === 'tests/elab/simpUnusedArgs.lean'
    })
    if (!guidedLetAudit.ok) {
      results.push({ id: theoryName, file, status: 'guided-let-unfold-missing', additions, expected,
        sourceCount, sources, statementCount: statements, guidedLetAudit, rejects, programs, unmapped })
      continue
    }
    writeFileSync(resolve(out, `${theoryName}.thy`), thy.replace(/^theory Replay /, `theory ${theoryName} `))
    const lineGroups = classifyLineGroups({ expected, sources, additionCounts, rejectedNames: rejectNames,
      programNames, isabellePassed: false })
    results.push({ id: theoryName, file, status: 'pending-isabelle', additions, expected, sources,
      statementCount: statements, oracleGuards, rejects, programs, unmapped, lineGroups })
    if (statements) theories.push(theoryName)
  }

  let isabellePassed = false, isabelleLog = ''
  if (theories.length) {
    const sessionName = cohort === 'baseline' ? 'ParserAdditive' : 'ParserAdditivePartial'
    writeFileSync(resolve(out, 'ROOT'), `session ${sessionName} = HOL + theories ${theories.join(' ')}\n`)
    const proc = run(isabelle, ['build', '-o', 'threads=2', '-o', 'quick_and_dirty=false', '-D', out],
      { cwd: resolve(here), timeout: 60 * 60 * 1000 })
    isabelleLog = `${proc.stdout || ''}\n${proc.stderr || ''}${proc.error ? `\n${proc.error.message}` : ''}`
    isabellePassed = proc.status === 0
    writeFileSync(resolve(out, 'isabelle.log'), isabelleLog)
  }
  for (const result of results) {
    if (result.status !== 'pending-isabelle') continue
    result.status = !isabellePassed && result.statementCount ? 'isabelle-unconfirmed' :
      result.rejects.length ? (result.statementCount ? 'partial-checked' : 'unsupported') :
      result.programs.length ? (result.statementCount ? 'mixed-program-and-proof' : 'program-only') :
      result.statementCount ? 'batch-checked' : 'no-proof-emitted'
    result.oracleChecked = isabellePassed && result.statementCount > 0 && result.oracleGuards.ok &&
      result.oracleGuards.guarded.length === result.statementCount
    const rejectNames = result.rejects.map(line => line.trim().split(/\s+/)[2]).filter(Boolean)
    const programNames = result.programs.map(line => line.slice('PROGRAM '.length).trim())
    result.lineGroups = classifyLineGroups({ expected: result.expected, sources: result.sources,
      additionCounts: Object.fromEntries(result.additions.reduce((map, row) => map.set(row.line, (map.get(row.line) || 0) + 1), new Map())),
      rejectedNames: rejectNames, programNames, isabellePassed: result.oracleChecked })
  }
  const verifiedAdditions = results.reduce((sum, result) => sum + (result.lineGroups || [])
    .filter(group => group.lineGroupStatus === 'oracle-checked').reduce((n, group) => n + group.additiveCount, 0), 0)
  const totalAdditions = [...groups.values()].reduce((sum, rows) => sum + rows.length, 0)
  const report = { commit, cohort, runId: inventory.runId, inventorySha256, leanVersion, isabelleVersion, isabellePassed, isabelleLog: isabelleLog.slice(-5000), results,
    totals: { files: results.length, additions: totalAdditions,
      verifiedFiles: results.filter(row => row.status === 'batch-checked').length,
      verifiedAdditions,
      unverifiedAdditions: totalAdditions - verifiedAdditions,
      rejectedFiles: results.filter(row => ['partial-checked', 'unsupported'].includes(row.status)).length,
      nonProofFiles: results.filter(row => ['program-only', 'mixed-program-and-proof'].includes(row.status)).length,
      unconfirmedFiles: results.filter(row => !['batch-checked', 'partial-checked', 'unsupported', 'program-only', 'mixed-program-and-proof'].includes(row.status)).length } }
  writeFileSync(resolve(out, 'results.json'), JSON.stringify(report, null, 2) + '\n')
  return report
}

function readable(path) {
  return existsSync(path)
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, additionsPath, ...args] = process.argv.slice(2)
    if (!upstreamRoot || !additionsPath)
      throw Error('usage: node parser-survey.mjs upstream build/parser-inventory/additions.json [fixture] [output-dir] [--cohort baseline|partial]')
    let fixture, outputDir, cohort = 'baseline'
    for (let i = 0; i < args.length; i++) {
      if (args[i] === '--cohort') cohort = args[++i]
      else if (args[i] === '--output-dir') outputDir = args[++i]
      else if (args[i] === '--fixture') fixture = args[++i]
      else if (!fixture) fixture = args[i]
      else if (!outputDir) outputDir = args[i]
      else throw Error(`unexpected parser-survey argument: ${args[i]}`)
    }
    const report = runParserSurvey({ upstreamRoot, additionsPath, fixture, outputDir, cohort })
    console.log(JSON.stringify(report.totals, null, 2))
    const gate = additiveCoverageGate(report.totals)
    if (!gate.ok) { console.error(gate.reason); process.exitCode = 1 }
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error))
    process.exitCode = 1
  }
}
