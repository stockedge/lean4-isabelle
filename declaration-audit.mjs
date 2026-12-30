#!/usr/bin/env node
// Parser-based corpus comparison. Full-corpus mode runs the Lean parser once
// per bounded batch; selected-file mode is intended for focused investigations.
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { readFixture } from './fixture.mjs'

export const PINNED_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'
const here = dirname(fileURLToPath(import.meta.url))

function git(root, ...args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 }).trim()
}

export function validFixturePath(file) {
  return typeof file === 'string' && (file.startsWith('tests/') || file.startsWith('doc/examples/')) &&
    file.endsWith('.lean') && !file.includes('..') && !file.includes('\\') && !file.startsWith('/')
}

export function makeBatches(files, batchSize) {
  if (!Number.isSafeInteger(batchSize) || batchSize < 1) throw Error('batch size must be a positive integer')
  const batches = []
  for (let i = 0; i < files.length; i += batchSize) batches.push(files.slice(i, i + batchSize))
  return batches
}

export function trackedLeanFiles(root) {
  return git(root, 'ls-files', '-z', 'tests', 'doc/examples').split('\0')
    .filter(file => file.endsWith('.lean')).sort()
}

// Same comment/string-aware line pass as audit.mjs, retained here so the
// parser comparison is independent of an existing generated inventory.
export function codeLines(text) {
  let depth = 0, quote = ''
  return text.split(/\r?\n/).map(line => {
    let code = ''
    for (let i = 0; i < line.length;) {
      const c = line[i], pair = line.slice(i, i + 2)
      if (quote) {
        if (quote === '"' && c === '\\') { i += 2; continue }
        if (line.startsWith(quote, i)) { quote = ''; i++; continue }
        i++; continue
      }
      if (pair === '/-') { depth++; i += 2; continue }
      if (depth) {
        if (pair === '-/') { depth--; i += 2; code += ' ' } else i++
        continue
      }
      if (pair === '--') break
      const raw = c === 'r' && line.slice(i).match(/^r(#+)"/)
      if (raw) { quote = '"' + raw[1]; i += raw[0].length; code += 'X'; continue }
      if (c === '"' || c === '«') { quote = c === '«' ? '»' : '"'; code += 'X'; i++; continue }
      if (c === "'" && line[i + 2] === "'") { code += 'X'; i += 3; continue }
      code += c; i++
    }
    return code
  })
}

export function exitLine(text) {
  const index = codeLines(text).findIndex(line => /(?:^|\s)#exit\b/.test(line))
  return index < 0 ? null : index + 1
}

export function regexCandidates(text) {
  return codeLines(text).flatMap((line, i) => {
    const match = line.match(/^\s*(?:@\[.*?\]\s*)?(?:(?:private|public|protected|noncomputable|local|unsafe)\s+)*(theorem|lemma|example)\b/)
    return match ? [{ line: i + 1, kind: match[1] }] : []
  })
}

function lineCounts(candidates) {
  const counts = new Map()
  for (const c of candidates) counts.set(c.line, (counts.get(c.line) || 0) + 1)
  return counts
}

export function compareCandidateLines(regex, parsed) {
  const r = lineCounts(regex), p = lineCounts(parsed)
  const lines = [...new Set([...r.keys(), ...p.keys()])].sort((a, b) => a - b)
  return lines.flatMap(line => {
    const regexCount = r.get(line) || 0, parserCount = p.get(line) || 0
    return regexCount === parserCount ? [] : [{ line, regexCount, parserCount,
      difference: parserCount > regexCount ? 'parser-only' : 'regex-only' }]
  })
}

export function parseLeanOutput(output) {
  const rows = []
  for (const line of output.split(/\r?\n/)) {
    if (!line.startsWith('DECL_AUDIT\t')) continue
    rows.push(JSON.parse(line.slice('DECL_AUDIT\t'.length)))
  }
  return rows
}

function checkCheckout(root, lean) {
  const commit = git(root, 'rev-parse', 'HEAD')
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  const version = execFileSync(lean, ['--version'], { encoding: 'utf8', timeout: 30_000 }).trim()
  if (!version.includes('version 4.37.1') || !version.includes(PINNED_COMMIT.slice(0, 12)))
    throw Error(`expected pinned Lean 4.37.1, got: ${version}`)
  return { commit, version }
}

function runParserBatches({ root, files, lean, batchSize, timeoutMs }) {
  const helper = resolve(here, 'DeclarationAudit.lean')
  const results = []
  const batches = makeBatches(files, batchSize)
  const batchLogs = []
  for (const [batchIndex, batch] of batches.entries()) {
    const run = spawnSync(lean, ['--run', helper, ...batch], {
      cwd: root, encoding: 'utf8', timeout: timeoutMs, maxBuffer: 64 * 1024 * 1024
    })
    const parsedRows = run.error ? [] : parseLeanOutput(run.stdout || '')
    const rowsByFile = new Map()
    const duplicates = new Set()
    for (const row of parsedRows) {
      const file = row.file.replaceAll('\\', '/')
      if (rowsByFile.has(file)) duplicates.add(file)
      rowsByFile.set(file, row)
    }
    const runnerDetail = run.error?.code || run.error?.message || (run.status !== 0 ? (run.stderr || run.stdout || `exit ${run.status}`).slice(-2000) : '')
    const batchFailed = Boolean(run.error) || run.status !== 0
    batchLogs.push({ batch: batchIndex, files: batch.length, exitCode: run.status,
      runnerError: run.error?.code || null, stderr: (run.stderr || '').slice(-2000) })

    for (const file of batch) {
      const parsed = rowsByFile.get(file)
      if (!parsed || duplicates.has(file)) {
        results.push({ file, status: 'runner-error', regexCount: null, parserCount: null,
          parseErrorCount: 1, parseErrors: [duplicates.has(file) ? 'duplicate Lean parser row' : (runnerDetail || 'Lean parser emitted no row')],
          parserCandidates: [], lineDifferences: [], batch: batchIndex })
        continue
      }
      let source
      try { source = readFixture(root, file) }
      catch (error) {
        results.push({ file, status: 'source-read-error', regexCount: null,
          parserCount: parsed.candidates.length, parseErrorCount: (parsed.parseErrorCount ?? parsed.parseErrors.length) + 1,
          parseErrors: [...parsed.parseErrors, error instanceof Error ? error.message : String(error)],
          parserCandidates: parsed.candidates, lineDifferences: [], batch: batchIndex })
        continue
      }
      const regex = regexCandidates(source)
      const parserCandidates = parsed.candidates.map(c => ({ line: c.line, column: c.column,
        ...(Number.isSafeInteger(c.endLine) ? { endLine: c.endLine } : {}),
        ...(Number.isSafeInteger(c.endColumn) ? { endColumn: c.endColumn } : {}), kind: c.kind }))
      results.push({
        file, status: batchFailed ? 'runner-error' : parsed.status,
        regexCount: regex.length, parserCount: parserCandidates.length,
        parseErrorCount: (parsed.parseErrorCount ?? parsed.parseErrors.length) + (batchFailed ? 1 : 0),
        parseErrors: batchFailed ? [...parsed.parseErrors, `Lean process failed: ${runnerDetail}`] : parsed.parseErrors,
        parserCandidates, lineDifferences: compareCandidateLines(regex, parserCandidates), batch: batchIndex
      })
    }
  }
  return { results, batches: batchLogs }
}

function summarize({ commit, leanVersion, source, batchSize, batchLogs, results }) {
  const statusCounts = Object.fromEntries([...new Set(results.map(r => r.status))].sort()
    .map(status => [status, results.filter(r => r.status === status).length]))
  const unresolved = results.filter(r => r.status !== 'parsed').map(r => ({
    file: r.file, status: r.status, parseErrors: r.parseErrors
  }))
  return {
    commit, leanVersion, source, batchSize,
    totals: {
      files: results.length,
      statusCounts,
      parsed: statusCounts.parsed || 0,
      unresolved: unresolved.length,
      parserDiagnostics: results.reduce((n, r) => n + r.parseErrorCount, 0),
      regexCandidates: results.reduce((n, r) => n + (r.regexCount || 0), 0),
      parserCandidates: results.reduce((n, r) => n + (r.parserCount || 0), 0),
      filesWithDifferences: results.filter(r => r.lineDifferences.length).length,
      parserOnlyDeclarations: results.reduce((n, r) => n + r.lineDifferences.filter(d => d.difference === 'parser-only').reduce((a, d) => a + d.parserCount - d.regexCount, 0), 0),
      regexOnlyDeclarations: results.reduce((n, r) => n + r.lineDifferences.filter(d => d.difference === 'regex-only').reduce((a, d) => a + d.regexCount - d.parserCount, 0), 0)
    },
    batchLogs,
    unresolved,
    results
  }
}

export function auditFiles({ root, files, lean = 'lean', batchSize = 750, timeoutMs = 900_000 }) {
  if (!Array.isArray(files) || files.length === 0) throw Error('select one or more fixture paths explicitly')
  const unique = [...new Set(files)]
  if (unique.length !== files.length) throw Error('fixture paths must be unique')
  const tracked = new Set(trackedLeanFiles(root))
  for (const file of files) {
    if (!validFixturePath(file)) throw Error(`invalid repository-relative fixture path: ${file}`)
    if (!tracked.has(file)) throw Error(`not tracked at pinned commit: ${file}`)
  }
  const { commit, version } = checkCheckout(root, lean)
  const ran = runParserBatches({ root, files, lean, batchSize, timeoutMs })
  return summarize({ commit, leanVersion: version, source: 'selected-fixtures', batchSize,
    batchLogs: ran.batches, results: ran.results })
}

export function auditCorpus({ root, lean = 'lean', batchSize = 750, timeoutMs = 900_000, outputDir = 'build/declaration-audit' }) {
  const { commit, version } = checkCheckout(root, lean)
  const files = trackedLeanFiles(root)
  if (!files.length) throw Error('pinned checkout has no tracked Lean source files')
  const ran = runParserBatches({ root, files, lean, batchSize, timeoutMs })
  const report = summarize({ commit, leanVersion: version, source: 'tracked tests and doc/examples',
    batchSize, batchLogs: ran.batches, results: ran.results })
  const outDir = resolve(outputDir)
  mkdirSync(outDir, { recursive: true })
  writeFileSync(resolve(outDir, 'report.json'), JSON.stringify(report, null, 2) + '\n')
  writeFileSync(resolve(outDir, 'results.jsonl'), report.results.map(row => JSON.stringify(row)).join('\n') + '\n')
  writeFileSync(resolve(outDir, 'unresolved.jsonl'), report.unresolved.map(row => JSON.stringify(row)).join('\n') + (report.unresolved.length ? '\n' : ''))
  return report
}

function main(args) {
  const [root, ...rest] = args
  const lean = process.env.LEAN_BIN || 'lean'
  if (!root) throw Error('usage: node declaration-audit.mjs <pinned Lean checkout> --all [--batch-size N] [--output DIR] | <fixture.lean> ...')
  if (rest[0] === '--all') {
    let batchSize = 750, outputDir = 'build/declaration-audit'
    for (let i = 1; i < rest.length; i++) {
      if (rest[i] === '--batch-size') batchSize = Number(rest[++i])
      else if (rest[i] === '--output') outputDir = rest[++i]
      else throw Error(`unknown option: ${rest[i]}`)
    }
    const report = auditCorpus({ root, lean, batchSize, outputDir })
    console.log(JSON.stringify({ ...report.totals, outputDir: resolve(outputDir) }, null, 2))
    if (report.unresolved.length) process.exitCode = 1
    return
  }
  const report = auditFiles({ root, files: rest, lean })
  process.stdout.write(JSON.stringify(report, null, 2) + '\n')
  if (report.unresolved.length) process.exitCode = 1
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { main(process.argv.slice(2)) }
  catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode = 1 }
}
