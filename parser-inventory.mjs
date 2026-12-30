#!/usr/bin/env node
// Build a separate, parser-backed supplement. The legacy inventory is read
// only; additive IDs never reuse or shift SurveyN identifiers.
import { execFileSync } from 'node:child_process'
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

export function buildParserInventory({ inventory, parserRows, readSource }) {
  if (inventory?.summary?.commit !== PINNED_COMMIT) throw Error('legacy inventory is not pinned to Lean 4.37.1')
  if (!Array.isArray(inventory.rows) || !Array.isArray(parserRows)) throw Error('inventory rows and parser rows are required')
  const byFile = new Map()
  for (const row of parserRows) {
    if (!row || typeof row.file !== 'string' || byFile.has(row.file)) throw Error(`duplicate or invalid parser row: ${row?.file}`)
    byFile.set(row.file, row)
  }
  if (byFile.size !== inventory.rows.length) throw Error('parser and legacy inventory file counts differ')
  const additions = [], unresolved = [], excludedNegative = [], unreachable = [], legacyUnmatched = [], parserFiles = []
  let nextId = 0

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
    if (parsed.status !== 'parsed' || (parsed.parseErrorCount ?? parsed.parseErrors?.length ?? 0) !== 0) {
      unresolved.push({ file: row.file, reason: 'parser-error', status: parsed.status,
        parseErrorCount: parsed.parseErrorCount ?? parsed.parseErrors?.length ?? 0,
        parseErrors: parsed.parseErrors || [], parserCandidates: parsed.parserCandidates || parsed.candidates || [] })
      continue
    }

    const candidates = parsed.parserCandidates || parsed.candidates || []
    parserFiles.push({ file: row.file, candidates: candidates.filter(candidate => !afterExit(candidate, exit)) })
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
      additions.push({ id: `ParserAdd${nextId++}`, file: row.file, line: candidate.line,
        column: candidate.column, kind: candidate.kind })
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
      excludedNegativeFiles: excludedNegative.length, unreachable: unreachable.length,
      legacyUnmatched: legacyUnmatched.reduce((sum, row) => sum + row.count, 0) },
    additions, unresolved, excludedNegative, unreachable, legacyUnmatched, parserFiles
  }
}

export function writeParserInventory({ inventoryPath, parserPath, upstreamRoot, outputDir }) {
  const inventory = JSON.parse(readFileSync(inventoryPath, 'utf8'))
  const parserRows = parserRowsFromText(readFileSync(parserPath, 'utf8'))
  const commit = git(upstreamRoot, 'rev-parse', 'HEAD')
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  const report = buildParserInventory({ inventory, parserRows,
    readSource: file => readFixture(upstreamRoot, file) })
  const dest = resolve(outputDir)
  mkdirSync(dest, { recursive: true })
  writeFileSync(resolve(dest, 'additions.json'), JSON.stringify(report, null, 2) + '\n')
  writeFileSync(resolve(dest, 'additions.jsonl'), report.additions.map(row => JSON.stringify(row)).join('\n') + (report.additions.length ? '\n' : ''))
  writeFileSync(resolve(dest, 'unresolved.jsonl'), report.unresolved.map(row => JSON.stringify(row)).join('\n') + (report.unresolved.length ? '\n' : ''))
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
