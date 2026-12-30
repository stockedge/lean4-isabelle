#!/usr/bin/env node
// Combine only additive cohorts created from one exact parser inventory.
// Legacy SurveyN outcomes intentionally remain outside these totals.
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PINNED_COMMIT } from './parser-inventory.mjs'

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex')
const key = row => `${row.file}:${row.line}:${row.column}:${row.kind}`
const canonical = value => JSON.stringify(value)

function validateAdditions(rows, prefix) {
  if (!Array.isArray(rows)) throw Error(`missing ${prefix} addition rows`)
  const ids = new Set(), sites = new Set()
  for (const [index, row] of rows.entries()) {
    if (!row || typeof row.id !== 'string' || !row.id.startsWith(prefix) ||
        typeof row.file !== 'string' || !Number.isSafeInteger(row.line) || row.line < 1 ||
        !Number.isSafeInteger(row.column) || row.column < 0 || !['theorem', 'lemma', 'example'].includes(row.kind) ||
        row.id !== `${prefix}${index}` || row.parserProvenance !== (prefix === 'ParserAdd' ? 'complete-parser-row' : 'partial-parse-error-ast'))
      throw Error(`invalid ${prefix} candidate`)
    if (ids.has(row.id)) throw Error(`duplicate additive ID ${row.id}`)
    if (sites.has(key(row))) throw Error(`duplicate additive source site ${key(row)}`)
    ids.add(row.id); sites.add(key(row))
  }
  return sites
}

function validateCohort(report, candidates, cohort) {
  if (!report || report.commit !== PINNED_COMMIT || report.cohort !== cohort || !Array.isArray(report.results))
    throw Error(`invalid ${cohort} survey report`)
  if (report.totals?.additions !== candidates.length) throw Error(`${cohort} survey count differs from inventory`)
  const expectedByFile = new Map()
  for (const candidate of candidates) {
    if (!expectedByFile.has(candidate.file)) expectedByFile.set(candidate.file, [])
    expectedByFile.get(candidate.file).push(candidate)
  }
  if (report.results.length !== expectedByFile.size) throw Error(`${cohort} report has missing or extra result rows`)
  const seenFiles = new Set(), seenIds = new Set()
  let verified = 0
  const candidateRows = []
  for (const result of report.results) {
    if (!result || typeof result.file !== 'string' || typeof result.id !== 'string' ||
        typeof result.status !== 'string' || seenFiles.has(result.file) || seenIds.has(result.id)) throw Error(`${cohort} report has duplicate or invalid result row`)
    seenFiles.add(result.file); seenIds.add(result.id)
    const expected = expectedByFile.get(result.file)
    if (!expected) throw Error(`${cohort} report contains unexpected file ${result.file}`)
    const resultAdditions = result.additions
    if (!Array.isArray(resultAdditions) || canonical(resultAdditions) !== canonical(expected))
      throw Error(`${cohort} result additions differ from inventory for ${result.file}`)
    const counts = new Map()
    for (const addition of expected) counts.set(addition.line, (counts.get(addition.line) || 0) + 1)
    const groups = result.lineGroups
    const groupsByLine = new Map()
    if (groups !== undefined) {
      if (!Array.isArray(groups)) throw Error(`${cohort} line groups are invalid for ${result.file}`)
      for (const group of groups) {
        if (!group || !Number.isSafeInteger(group.line) || group.line < 1 || groupsByLine.has(group.line))
          throw Error(`${cohort} line groups are duplicate or invalid for ${result.file}`)
        groupsByLine.set(group.line, group)
      }
      if (groupsByLine.size !== counts.size || [...counts.keys()].some(line => !groupsByLine.has(line)))
        throw Error(`${cohort} line groups do not match additions for ${result.file}`)
    }
    const guards = result.oracleGuards?.guarded
    const oracleChecked = result.oracleChecked === true && report.isabellePassed === true &&
      result.oracleGuards?.ok === true && Array.isArray(guards) &&
      new Set(guards).size === guards.length && guards.length === result.statementCount &&
      Number.isSafeInteger(result.statementCount) && result.statementCount > 0
    let creditedForResult = 0
    for (const addition of expected) {
      const group = groupsByLine.get(addition.line)
      const validGroup = group && Number.isSafeInteger(group.additiveCount) && group.additiveCount > 0 &&
        Number.isSafeInteger(group.parserCandidateCount) && group.parserCandidateCount > 0 &&
        Number.isSafeInteger(group.sourceCount) && group.sourceCount > 0 &&
        Number.isSafeInteger(group.proofCount) && group.proofCount > 0 &&
        group.additiveCount === counts.get(addition.line) &&
        group.parserCandidateCount >= group.additiveCount && group.sourceCount >= group.additiveCount &&
        group.proofCount >= group.additiveCount && group.parserCandidateCount === group.sourceCount &&
        group.proofCount === group.parserCandidateCount &&
        group.rejectedCount === 0 && group.programCount === 0 && group.lineGroupStatus === 'oracle-checked'
      if (group?.lineGroupStatus === 'oracle-checked' && !validGroup)
        throw Error(`${cohort} oracle-checked line group is inconsistent at ${result.file}:${addition.line}`)
      if (validGroup && !oracleChecked) throw Error(`${cohort} result lacks whole-theory Isabelle oracle evidence for ${result.file}`)
      const checked = Boolean(validGroup && oracleChecked)
      if (checked) { verified++; creditedForResult++ }
      candidateRows.push({ ...addition, cohort, resultId: result.id, resultStatus: result.status,
        lineGroupStatus: group?.lineGroupStatus ?? 'no-line-group', oracleChecked: checked })
    }
    if (creditedForResult > result.statementCount) throw Error(`${cohort} line groups exceed checked statements for ${result.file}`)
  }
  if (seenFiles.size !== expectedByFile.size) throw Error(`${cohort} report does not cover every candidate file`)
  if (report.totals.verifiedAdditions !== verified)
    throw Error(`${cohort} verified addition total differs from line-level oracle evidence`)
  return { candidates: candidateRows, total: candidates.length, verified, unverified: candidates.length - verified,
    files: expectedByFile.size, reportTotals: report.totals }
}

export function buildParserCoverage({ legacyInventory, additionsInventory, baselineReport, partialReport,
  legacyInventorySha256, parserAuditSha256, additionsSha256 }) {
  if (legacyInventory?.summary?.commit !== PINNED_COMMIT || additionsInventory?.commit !== PINNED_COMMIT ||
      additionsInventory?.source !== 'additive-parser-inventory') throw Error('coverage inputs are not pinned to Lean 4.37.1')
  if (!/^[a-f0-9]{64}$/.test(legacyInventorySha256 || '') ||
      additionsInventory.legacyInventorySha256 !== legacyInventorySha256)
    throw Error('additive inventory was not built from this exact legacy inventory')
  if (!/^[a-f0-9]{64}$/.test(parserAuditSha256 || '') || additionsInventory.parserAuditSha256 !== parserAuditSha256)
    throw Error('additive inventory was not built from this exact parser audit')
  if (typeof additionsInventory.runId !== 'string' || !additionsInventory.runId ||
      baselineReport?.runId !== additionsInventory.runId || partialReport?.runId !== additionsInventory.runId)
    throw Error('coverage inputs come from different survey executions')
  if (!/^[a-f0-9]{64}$/.test(additionsSha256 || '') || baselineReport?.inventorySha256 !== additionsSha256 ||
      partialReport?.inventorySha256 !== additionsSha256)
    throw Error('baseline and partial results do not use this exact additive inventory')
  if (additionsInventory.totals?.additions !== additionsInventory.additions?.length ||
      additionsInventory.totals?.partialAdditions !== additionsInventory.partialAdditions?.length)
    throw Error('additive inventory totals differ from candidate rows')
  const legacy = new Map()
  for (const row of legacyInventory.rows || []) legacy.set(row.file, new Set((row.candidates || []).map(([line, kind]) => `${line}:${kind}`)))
  const baselineSites = validateAdditions(additionsInventory.additions, 'ParserAdd')
  const partialSites = validateAdditions(additionsInventory.partialAdditions, 'ParserPartialAdd')
  for (const site of partialSites) if (baselineSites.has(site)) throw Error(`baseline and partial candidates overlap at ${site}`)
  const parserRows = new Map()
  for (const row of additionsInventory.parserFiles || []) {
    if (!row || typeof row.file !== 'string' || parserRows.has(row.file) || !Array.isArray(row.candidates) ||
        !['parsed', 'partial-unknown-tactic-error'].includes(row.sourceAudit))
      throw Error('invalid parsed source rows in additive inventory')
    parserRows.set(row.file, row.candidates)
  }
  const legacyUnreachable = new Map()
  for (const row of additionsInventory.unreachable || []) {
    if (row.origin !== 'legacy-inventory' || !row.candidate) continue
    const mapKey = `${row.file}:${row.candidate.line}:${row.candidate.kind}`
    legacyUnreachable.set(mapKey, (legacyUnreachable.get(mapKey) || 0) + 1)
  }
  const remaining = new Map()
  for (const row of legacyInventory.rows) {
    const counts = new Map()
    for (const [line, kind] of row.candidates || []) counts.set(`${row.file}:${line}:${kind}`, (counts.get(`${row.file}:${line}:${kind}`) || 0) + 1)
    for (const [mapKey, count] of counts) {
      const reachable = count - (legacyUnreachable.get(mapKey) || 0)
      if (reachable > 0) remaining.set(mapKey, -reachable)
    }
  }
  for (const [file, candidates] of parserRows) for (const candidate of candidates) {
    if (!candidate || !Number.isSafeInteger(candidate.line) || !Number.isSafeInteger(candidate.column) ||
        !['theorem', 'lemma', 'example'].includes(candidate.kind)) throw Error(`invalid parser candidate in ${file}`)
    const mapKey = `${file}:${candidate.line}:${candidate.kind}`
    remaining.set(mapKey, (remaining.get(mapKey) || 0) + 1)
  }
  const observed = new Map()
  for (const candidate of [...additionsInventory.additions, ...additionsInventory.partialAdditions]) {
    const mapKey = `${candidate.file}:${candidate.line}:${candidate.kind}`
    observed.set(mapKey, (observed.get(mapKey) || 0) + 1)
  }
  for (const [mapKey, count] of remaining) {
    const expected = Math.max(0, count)
    if ((observed.get(mapKey) || 0) !== expected)
      throw Error(`additive inventory multiplicity differs from parser and legacy candidates at ${mapKey}`)
    observed.delete(mapKey)
  }
  for (const [mapKey, count] of observed) if (count !== 0)
    throw Error(`unmatched additive candidate at ${mapKey}`)
  const baseline = validateCohort(baselineReport, additionsInventory.additions, 'baseline')
  const partial = validateCohort(partialReport, additionsInventory.partialAdditions, 'partial')
  const candidates = [...baseline.candidates, ...partial.candidates]
  const ids = new Set(), sites = new Set()
  for (const candidate of candidates) {
    if (ids.has(candidate.id) || sites.has(key(candidate))) throw Error('candidate was counted in more than one additive cohort')
    ids.add(candidate.id); sites.add(key(candidate))
  }
  const total = baseline.total + partial.total
  const verified = baseline.verified + partial.verified
  return { source: 'same-run-additive-parser-coverage', commit: PINNED_COMMIT,
    runId: additionsInventory.runId, legacyInventorySha256, parserAuditSha256, additionsSha256,
    legacyInventoryDeclarations: additionsInventory.legacyDeclarations,
    // Legacy declarations are context only. They are not added to these totals.
    parseErrors: additionsInventory.unresolved || [],
    recoveredParseErrors: additionsInventory.recoveredParseErrors || [],
    excluded: { negative: additionsInventory.excludedNegative || [], unreachable: additionsInventory.unreachable || [],
      legacyUnmatched: additionsInventory.legacyUnmatched || [] },
    additive: { total, verified, unverified: total - verified,
      cohorts: { baseline, partial } },
    gate: { ok: total > 0 && verified === total,
      reason: verified === total ? 'all additive candidates have oracle-checked line groups' :
        `verified ${verified} of ${total} additive candidates` },
    candidates }
}

function main(args) {
  if (args.length !== 6) throw Error('usage: node parser-coverage.mjs legacy-inventory.json parser-audit.json additions.json baseline-results.json partial-results.json output.json')
  const [legacyPath, parserAuditPath, additionsPath, baselinePath, partialPath, outputPath] = args.map(arg => resolve(arg))
  const legacyBytes = readFileSync(legacyPath), parserAuditBytes = readFileSync(parserAuditPath), additionsBytes = readFileSync(additionsPath)
  const coverage = buildParserCoverage({ legacyInventory: JSON.parse(legacyBytes.toString('utf8')),
    additionsInventory: JSON.parse(additionsBytes.toString('utf8')),
    baselineReport: JSON.parse(readFileSync(baselinePath, 'utf8')),
    partialReport: JSON.parse(readFileSync(partialPath, 'utf8')),
    legacyInventorySha256: sha256(legacyBytes), parserAuditSha256: sha256(parserAuditBytes), additionsSha256: sha256(additionsBytes) })
  writeFileSync(outputPath, JSON.stringify(coverage, null, 2) + '\n')
  console.log(JSON.stringify(coverage.additive, null, 2))
  if (!coverage.gate.ok) { console.error(coverage.gate.reason); process.exitCode = 1 }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { main(process.argv.slice(2)) }
  catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode = 2 }
}
