#!/usr/bin/env node
// Bounded comparison between Lean's command parser and the existing line
// inventory. Keep file selection explicit; this is not a full upstream scan.
import { execFileSync, spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

export const PINNED_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'
const here = dirname(fileURLToPath(import.meta.url))

function git(root, ...args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 }).trim()
}

export function validFixturePath(file) {
  return typeof file === 'string' && (file.startsWith('tests/') || file.startsWith('doc/examples/')) &&
    file.endsWith('.lean') && !file.includes('..') && !file.includes('\\') && !file.startsWith('/')
}

// Same comment/string-aware line pass as audit.mjs, retained here so the
// parser comparison is independent of an existing generated inventory.
export function codeLines(text) {
  let depth = 0, quote = '', hashes = ''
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
      if (raw) { hashes = raw[1]; quote = '"' + hashes; i += raw[0].length; code += 'X'; continue }
      if (c === '"' || c === '«') { quote = c === '«' ? '»' : '"'; code += 'X'; i++; continue }
      if (c === "'" && line[i + 2] === "'") { code += 'X'; i += 3; continue }
      code += c; i++
    }
    return code
  })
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

export function auditFiles({ root, files, lean = 'lean', timeoutMs = 600_000 }) {
  const commit = git(root, 'rev-parse', 'HEAD')
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  if (!Array.isArray(files) || files.length === 0) throw Error('select one or more fixture paths explicitly')
  const unique = [...new Set(files)]
  if (unique.length !== files.length) throw Error('fixture paths must be unique')
  for (const file of files) {
    if (!validFixturePath(file)) throw Error(`invalid repository-relative fixture path: ${file}`)
    if (!git(root, 'ls-files', '--error-unmatch', file)) throw Error(`not tracked at pinned commit: ${file}`)
  }
  const version = execFileSync(lean, ['--version'], { encoding: 'utf8', timeout: 30_000 }).trim()
  if (!version.includes('version 4.37.1') || !version.includes(PINNED_COMMIT.slice(0, 12)))
    throw Error(`expected pinned Lean 4.37.1, got: ${version}`)

  const helper = resolve(here, 'DeclarationAudit.lean')
  const run = spawnSync(lean, ['--run', helper, ...files], {
    cwd: root, encoding: 'utf8', timeout: timeoutMs, maxBuffer: 32 * 1024 * 1024
  })
  if (run.error) throw Error(`Lean parser runner failed (${run.error.code || run.error.message})`)
  const parsedRows = parseLeanOutput(run.stdout || '')
  if (parsedRows.length !== files.length) {
    throw Error(`Lean parser emitted ${parsedRows.length} rows for ${files.length} files; exit=${run.status}; stderr=${(run.stderr || '').slice(-1200)}`)
  }
  const parsedByFile = new Map(parsedRows.map(row => [row.file.replaceAll('\\', '/'), row]))
  const results = files.map(file => {
    const parsed = parsedByFile.get(file)
    if (!parsed) throw Error(`Lean parser omitted ${file}`)
    const source = readFileSync(resolve(root, file), 'utf8')
    const parserCandidates = parsed.candidates.map(c => ({ line: c.line, column: c.column, kind: c.kind }))
    return {
      file,
      status: parsed.status,
      regexCount: regexCandidates(source).length,
      parserCount: parserCandidates.length,
      parseErrorCount: parsed.parseErrors.length,
      parseErrors: parsed.parseErrors,
      parserCandidates,
      lineDifferences: compareCandidateLines(regexCandidates(source), parserCandidates)
    }
  })
  return {
    commit, leanVersion: version,
    parserExitCode: run.status,
    totals: {
      files: results.length,
      parsed: results.filter(r => r.status === 'parsed').length,
      parseError: results.filter(r => r.status === 'parse-error').length,
      regexCandidates: results.reduce((n, r) => n + r.regexCount, 0),
      parserCandidates: results.reduce((n, r) => n + r.parserCount, 0),
      filesWithDifferences: results.filter(r => r.lineDifferences.length).length
    },
    results
  }
}

function main(args) {
  const [root, ...files] = args
  if (!root || !files.length)
    throw Error('usage: node declaration-audit.mjs /path/to/pinned/lean4 tests/path.lean [tests/other.lean ...]')
  const report = auditFiles({ root, files })
  process.stdout.write(JSON.stringify(report, null, 2) + '\n')
  if (report.totals.parseError > 0) process.exitCode = 1
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { main(process.argv.slice(2)) }
  catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode = 1 }
}
