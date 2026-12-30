#!/usr/bin/env node
// Build a separate, parser-backed supplement. The legacy inventory is read
// only; additive IDs never reuse or shift SurveyN identifiers.
import { execFileSync } from 'node:child_process'
import { createHash, randomUUID } from 'node:crypto'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { codeLines } from './declaration-audit.mjs'
import { readFixture } from './fixture.mjs'

export const PINNED_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'

function git(root, ...args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 }).trim()
}

export function parserRowsFromText(text) {
  if (!text.trim()) return []
  try {
    const value = JSON.parse(text)
    if (Array.isArray(value)) return value
    if (Array.isArray(value.results)) return value.results
    if (typeof value.file === 'string') return [value]
  } catch {}
  const rows = text.split(/\r?\n/).filter(Boolean).map(line => JSON.parse(line))
  if (rows.some(row => !row || typeof row.file !== 'string')) throw Error('parser JSONL rows must contain file paths')
  return rows
}

export function exitPosition(source) {
  const lines = codeLines(source)
  for (let i = 0; i < lines.length; i++) {
    const match = lines[i].match(/(?:^|\s)#exit\b/)
    if (match) return { line: i + 1, column: match.index + match[0].lastIndexOf('#exit') }
  }
  return null
}

function afterExit(candidate, exit) {
  return Boolean(exit && (candidate.line > exit.line ||
    (candidate.line === exit.line && (candidate.column ?? 0) > exit.column)))
}

function candidateKey(candidate) { return `${candidate.line}:${candidate.kind}` }

export function isRecoverableTacticDiagnosticRow(parsed) {
  const candidates = parsed?.parserCandidates || parsed?.candidates || []
  const errors = parsed?.parseErrors || []
  return parsed?.status === 'parse-error' && candidates.length > 0 &&
    Number.isSafeInteger(parsed.parseErrorCount) && parsed.parseErrorCount > 0 &&
    parsed.parseErrorCount === errors.length && errors.every(error => typeof error === 'object' &&
      Number.isInteger(error.line) && Number.isInteger(error.column) &&
      typeof error.message === 'string' && /error: unknown tactic\s*$/.test(error.message))
}

export function buildParserInventory({ inventory, parserRows, readSource }) {
  if (inventory?.summary?.commit !== PINNED_COMMIT) throw Error('legacy inventory is not pinned to Lean 4.37.1')
  if (!Array.isArray(inventory.rows) || !Array.isArray(parserRows)) throw Error('inventory rows and parser rows are required')
  const byFile = new Map()
  for (const row of parserRows) {
    if (!row || typeof row.file !== 'string' || byFile.has(row.file)) throw Error(`duplicate or invalid parser row: ${row?.file}`)
    byFile.set(row.file, row)
  }
  if (byFile.size !== inventory.rows.length) throw Error('parser and legacy inventory file counts differ')
  const additions = [], partialAdditions = [], unresolved = [], excludedNegative = [], unreachable = [],
    legacyUnmatched = [], parserFiles = [], recoveredParseErrors = []
  let nextId = 0, nextPartialId = 0

  for (const row of inventory.rows) {
    const parsed = byFile.get(row.file)
    if (!parsed) throw Error(`parser row missing for ${row.file}`)
    const source = readSource(row.file)
    const exit = exitPosition(source)
    const legacy = (row.candidates || []).map(([line, kind]) => ({ line, kind }))
    const counts = new Map()

    if (row.file.startsWith('tests/elab_fail/')) {
      excludedNegative.push({ file: row.file, reason: 'official-negative-fixture', parserStatus: parsed.status,
        parserCandidateCount: parsed.parserCandidates?.length ?? parsed.candidates?.length ?? 0 })
      continue
    }
    for (const candidate of legacy) {
      if (afterExit(candidate, exit)) unreachable.push({ file: row.file, reason: 'after-#exit', origin: 'legacy-inventory', exit, candidate })
      else counts.set(candidateKey(candidate), (counts.get(candidateKey(candidate)) || 0) + 1)
    }
    const candidates = parsed.parserCandidates || parsed.candidates || []
    const partialRecovery = isRecoverableTacticDiagnosticRow(parsed)
    if (parsed.status !== 'parsed' || (parsed.parseErrorCount ?? parsed.parseErrors?.length ?? 0) !== 0) {
      unresolved.push({ file: row.file, reason: 'parser-error', status: parsed.status,
        parseErrorCount: parsed.parseErrorCount ?? parsed.parseErrors?.length ?? 0,
        parseErrors: parsed.parseErrors || [], parserCandidates: candidates,
        partialRecovery: partialRecovery ? 'unknown-tactic-inside-parser-recovered-commands' : null })
      if (!partialRecovery) continue
      recoveredParseErrors.push({ file: row.file, reason: 'only-unknown-tactic-diagnostics',
        parseErrorCount: parsed.parseErrorCount, parseErrors: parsed.parseErrors,
        parserCandidateCount: candidates.length })
    }

    parserFiles.push({ file: row.file, sourceAudit: partialRecovery ? 'partial-unknown-tactic-error' : 'parsed',
      candidates: candidates.filter(candidate => !afterExit(candidate, exit)) })
    for (const candidate of candidates) {
      if (!Number.isInteger(candidate.line) || !Number.isInteger(candidate.column) ||
          !['theorem', 'lemma', 'example'].includes(candidate.kind)) {
        unresolved.push({ file: row.file, reason: 'invalid-parser-candidate', candidate })
        continue
      }
      if (afterExit(candidate, exit)) {
        const prior = unreachable.find(entry => entry.file === row.file && entry.candidate?.line === candidate.line && entry.candidate?.kind === candidate.kind)
        if (prior) prior.parserCandidate = candidate
        else unreachable.push({ file: row.file, reason: 'after-#exit', origin: 'parser', exit, candidate })
        continue
      }
      const key = candidateKey(candidate)
      const remaining = counts.get(key) || 0
      if (remaining) { counts.set(key, remaining - 1); continue }
      const addition = { id: `${partialRecovery ? 'ParserPartialAdd' : 'ParserAdd'}${partialRecovery ? nextPartialId++ : nextId++}`,
        file: row.file, line: candidate.line, column: candidate.column, kind: candidate.kind,
        parserProvenance: partialRecovery ? 'partial-parse-error-ast' : 'complete-parser-row' }
      if (partialRecovery) partialAdditions.push(addition)
      else additions.push(addition)
    }
    for (const [key, count] of counts) {
      if (!count) continue
      const [line, kind] = key.split(':')
      legacyUnmatched.push({ file: row.file, line: Number(line), kind, count,
        reason: 'legacy-regex-candidate-not-found-by-parser' })
    }
  }
  for (const file of byFile.keys()) if (!inventory.rows.some(row => row.file === file))
    throw Error(`parser report contains untracked file ${file}`)

  return {
    commit: PINNED_COMMIT,
    source: 'additive-parser-inventory',
    legacyCandidateFiles: inventory.rows.filter(row => row.candidates?.length).length,
    legacyDeclarations: inventory.rows.reduce((sum, row) => sum + (row.candidates?.length || 0), 0),
    totals: { additions: additions.length, unresolvedFiles: unresolved.length,
      partialRecoveredFiles: recoveredParseErrors.length, partialAdditions: partialAdditions.length,
      excludedNegativeFiles: excludedNegative.length, unreachable: unreachable.length,
      legacyUnmatched: legacyUnmatched.reduce((sum, row) => sum + row.count, 0) },
    additions, partialAdditions, unresolved, recoveredParseErrors, excludedNegative, unreachable, legacyUnmatched, parserFiles
  }
}

export function writeParserInventory({ inventoryPath, parserPath, upstreamRoot, outputDir }) {
  const inventoryBytes = readFileSync(inventoryPath)
  const parserBytes = readFileSync(parserPath)
  const inventory = JSON.parse(inventoryBytes.toString('utf8'))
  const parserRows = parserRowsFromText(parserBytes.toString('utf8'))
  const commit = git(upstreamRoot, 'rev-parse', 'HEAD')
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  const report = buildParserInventory({ inventory, parserRows,
    readSource: file => readFixture(upstreamRoot, file) })
  report.legacyInventorySha256 = createHash('sha256').update(inventoryBytes).digest('hex')
  report.parserAuditSha256 = createHash('sha256').update(parserBytes).digest('hex')
  report.runId = process.env.PARSER_AUDIT_RUN_ID || randomUUID()
  const dest = resolve(outputDir)
  mkdirSync(dest, { recursive: true })
  writeFileSync(resolve(dest, 'additions.json'), JSON.stringify(report, null, 2) + '\n')
  writeFileSync(resolve(dest, 'additions.jsonl'), report.additions.map(row => JSON.stringify(row)).join('\n') + (report.additions.length ? '\n' : ''))
  writeFileSync(resolve(dest, 'partial-additions.jsonl'), report.partialAdditions.map(row => JSON.stringify(row)).join('\n') + (report.partialAdditions.length ? '\n' : ''))
  writeFileSync(resolve(dest, 'unresolved.jsonl'), report.unresolved.map(row => JSON.stringify(row)).join('\n') + (report.unresolved.length ? '\n' : ''))
  writeFileSync(resolve(dest, 'recovered-parse-errors.jsonl'), report.recoveredParseErrors.map(row => JSON.stringify(row)).join('\n') + (report.recoveredParseErrors.length ? '\n' : ''))
  writeFileSync(resolve(dest, 'excluded.jsonl'), [...report.excludedNegative, ...report.unreachable, ...report.legacyUnmatched]
    .map(row => JSON.stringify(row)).join('\n') + ((report.excludedNegative.length + report.unreachable.length + report.legacyUnmatched.length) ? '\n' : ''))
  return report
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, inventoryPath, parserPath, outputDir = 'build/parser-inventory'] = process.argv.slice(2)
    if (!upstreamRoot || !inventoryPath || !parserPath)
      throw Error('usage: node parser-inventory.mjs upstream build/inventory.json build/declaration-audit/report.json [output-dir]')
    const report = writeParserInventory({ upstreamRoot, inventoryPath, parserPath, outputDir })
    console.log(JSON.stringify({ ...report.totals, legacyCandidateFiles: report.legacyCandidateFiles,
      legacyDeclarations: report.legacyDeclarations, outputDir: resolve(outputDir) }, null, 2))
    if (report.unresolved.length) process.exitCode = 1
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error))
    process.exitCode = 1
  }
}
