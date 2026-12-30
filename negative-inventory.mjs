import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PINNED_COMMIT } from './parser-inventory.mjs'

function idPart(char) { return char !== undefined && /[\p{L}\p{N}_?!']/u.test(char) }

export function sorryTokenLines(source) {
  const lines = new Set()
  let line = 1, block = 0, lineComment = false, string = false, tripleString = false, escape = false
  for (let i = 0; i < source.length; i++) {
    const char = source[i], next = source[i + 1]
    if (char === '\n') { line++; lineComment = false; if (string && !escape) string = false; escape = false; continue }
    if (lineComment) continue
    if (tripleString) {
      if (source.startsWith('"""', i)) { tripleString = false; i += 2 }
      continue
    }
    if (string) {
      if (escape) escape = false
      else if (char === '\\') escape = true
      else if (char === '"') string = false
      continue
    }
    if (block) {
      if (char === '/' && next === '-') { block++; i++ }
      else if (char === '-' && next === '/') { block--; i++ }
      continue
    }
    if (char === '-' && next === '-') { lineComment = true; i++; continue }
    if (char === '/' && next === '-') { block = 1; i++; continue }
    if (char === '"' && source.startsWith('"""', i)) { tripleString = true; i += 2; continue }
    if (char === '"') { string = true; continue }
    if (source.startsWith('sorry', i) && !idPart(source[i - 1]) && !idPart(source[i + 5])) {
      lines.add(line)
      i += 4
    }
  }
  return lines
}

export function classifySorryRejection({ line, source, diagnostics = [], sourceSorryLines }) {
  if (!Number.isSafeInteger(line) || line < 1 || typeof source !== 'string')
    return { class: 'source-location-unavailable', sourceSorryOnLine: false, frontendDiagnosticOnLine: false }
  const sourceSorryOnLine = (sourceSorryLines || sorryTokenLines(source)).has(line)
  const frontendDiagnosticOnLine = diagnostics.some(row => row?.line === line &&
    ['expected-error', 'error'].includes(row.outcome))
  if (sourceSorryOnLine)
    return { class: 'explicit-source-sorry-token', sourceSorryOnLine, frontendDiagnosticOnLine }
  if (frontendDiagnosticOnLine)
    return { class: 'kernel-sorryAx-with-same-line-frontend-diagnostic', sourceSorryOnLine, frontendDiagnosticOnLine }
  return { class: 'kernel-sorryAx-no-source-token-on-declaration-line', sourceSorryOnLine, frontendDiagnosticOnLine }
}

function walkResults(root) {
  const files = []
  for (const entry of readdirSync(root, { withFileTypes: true })) {
    const path = join(root, entry.name)
    if (entry.isDirectory()) files.push(...walkResults(path))
    else if (entry.name === 'results.jsonl') files.push(path)
  }
  return files
}

function parseRows(root) {
  const paths = walkResults(root).sort()
  if (!paths.length) throw Error(`no results.jsonl artifacts under ${root}`)
  const rows = []
  for (const path of paths) {
    for (const [index, line] of readFileSync(path, 'utf8').split(/\r?\n/).entries()) {
      if (!line.trim()) continue
      let row
      try { row = JSON.parse(line) } catch (error) { throw Error(`${path}:${index + 1}: ${error.message}`) }
      if (!row.file || !Number.isSafeInteger(row.possibleDeclarations))
        throw Error(`${path}:${index + 1}: invalid survey result row`)
      rows.push(row)
    }
  }
  const names = new Set()
  for (const row of rows) {
    if (names.has(row.file)) throw Error(`duplicate survey input file ${row.file}`)
    names.add(row.file)
  }
  return { paths, rows }
}

function gitOutput(root, args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim()
}

function verifyCleanInputs(root, files) {
  for (let i = 0; i < files.length; i += 100) {
    const changed = gitOutput(root, ['status', '--porcelain', '--untracked-files=no', '--', ...files.slice(i, i + 100)])
    if (changed) throw Error(`upstream source files are modified: ${changed}`)
  }
}

export function buildNegativeInventory({ upstreamRoot, surveyRoot, surveyRunId = null }) {
  const commit = gitOutput(upstreamRoot, ['rev-parse', 'HEAD'])
  if (commit !== PINNED_COMMIT) throw Error(`upstream commit ${commit} does not match ${PINNED_COMMIT}`)
  const { paths, rows } = parseRows(surveyRoot)
  const artifactHash = createHash('sha256')
  for (const path of paths) artifactHash.update(relative(surveyRoot, path).replaceAll('\\', '/')).update('\0').update(readFileSync(path)).update('\0')
  const hasSorryAx = row => (row.rejected || []).some(text => /^REJECT axiom .* forbidden axiom sorryAx$/.test(text))
  const targetFiles = [...new Set(rows.filter(hasSorryAx).map(row => row.file))].sort()
  verifyCleanInputs(upstreamRoot, targetFiles)
  const records = []
  let candidateDenominator = 0
  for (const row of rows) {
    candidateDenominator += row.possibleDeclarations
    const rejects = (row.rejected || []).filter(text => /^REJECT axiom .* forbidden axiom sorryAx$/.test(text))
    if (!rejects.length) continue
    const source = readFileSync(resolve(upstreamRoot, row.file), 'utf8')
    const sourceSorryLines = sorryTokenLines(source)
    const diagnostics = [...(row.guardedDiagnostics || []), ...(row.unresolvedDiagnostics || [])]
    const sourceRows = row.sources || []
    for (const rejection of rejects) {
      const name = rejection.match(/^REJECT axiom (.+) forbidden axiom sorryAx$/)?.[1]
      const matches = sourceRows.filter(sourceRow => sourceRow[1] === name)
      const sourceRow = matches.length === 1 ? matches[0] : null
      const evidence = sourceRow
        ? classifySorryRejection({ line: sourceRow[0], source, diagnostics, sourceSorryLines })
        : { class: matches.length ? 'ambiguous-source-mapping' : 'source-mapping-unavailable', sourceSorryOnLine: false, frontendDiagnosticOnLine: false }
      records.push({ file: row.file, name, line: sourceRow?.[0] ?? null,
        sourceMappingCount: matches.length, rejection, ...evidence })
    }
  }
  const classCounts = Object.fromEntries([...new Set(records.map(row => row.class))].sort()
    .map(kind => [kind, records.filter(row => row.class === kind).length]))
  return { upstreamCommit: commit, surveyRunId, surveyArtifactSha256: artifactHash.digest('hex'), surveyArtifacts: paths.length, surveyFiles: rows.length,
    candidateDenominator, kernelSorryAxRejections: records.length, classCounts,
    coverageAdjustment: 0, proofCredit: 0, records }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, surveyRoot, output, surveyRunId = null] = process.argv.slice(2)
    if (!upstreamRoot || !surveyRoot || !output)
      throw Error('usage: node negative-inventory.mjs <pinned-upstream-root> <survey-artifact-root> <output.json> [survey-run-id]')
    const report = buildNegativeInventory({ upstreamRoot: resolve(upstreamRoot), surveyRoot: resolve(surveyRoot), surveyRunId })
    writeFileSync(resolve(output), JSON.stringify(report, null, 2) + '\n')
    console.log(JSON.stringify({ output, surveyRunId: report.surveyRunId, surveyArtifactSha256: report.surveyArtifactSha256,
      files: report.surveyFiles, candidateDenominator: report.candidateDenominator,
      kernelSorryAxRejections: report.kernelSorryAxRejections, classCounts: report.classCounts, coverageAdjustment: 0 }))
  } catch (error) {
    console.error(error.stack || error)
    process.exitCode = 1
  }
}
