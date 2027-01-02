import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { readFileSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { readPinnedFixturesBytes } from './fixture.mjs'

const PINNED_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'
const sha256 = value => createHash('sha256').update(value).digest('hex')
const safePath = value => typeof value === 'string' && value.startsWith('tests/elab_fail/') &&
  !value.includes('..') && !value.includes('\\') && !value.startsWith('/')

function diagnosticAtCandidateLine(output, file, line, sourceLine) {
  const basename = file.slice(file.lastIndexOf('/') + 1)
  const escaped = basename.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
  const pattern = new RegExp(`(?:^|\\n)${escaped}:${line}:(\\d+)(?:-(\\d+):(\\d+))?: error(?:\\([^)]*\\))?:[^\\n]*(?:\\n|$)`, 'm')
  const match = output.match(pattern)
  if (!match) return null
  const endLine = match[2] ? Number(match[2]) : line
  const startColumn = Number(match[1]), endColumn = match[3] ? Number(match[3]) : startColumn
  if (endLine !== line || startColumn < 1 || endColumn < startColumn || endColumn > sourceLine.length + 1) return null
  return { text: match[0].replace(/^\n/, '').trimEnd(), startColumn, endColumn }
}

export function isUnambiguousFixtureCandidateLine(source, line, kind) {
  const text = source.split(/\r?\n/)[line - 1]
  if (typeof text !== 'string') return false
  let rest = text.trimStart()
  // Accept a same-line attribute prefix, while rejecting comment and quoted
  // examples that happen to contain declaration words.
  while (rest.startsWith('@[')) {
    let depth = 1, end = -1
    for (let i = 2; i < rest.length; i++) {
      if (rest[i] === '[') depth++
      else if (rest[i] === ']') {
        if (--depth === 0) { end = i; break }
      }
    }
    if (end < 0) return false
    rest = rest.slice(end + 1).trimStart()
  }
  rest = rest.replace(/^(?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)+/, '')
  const start = /^(theorem|lemma|example)\b/.exec(rest)
  const declarationWords = [...text.matchAll(/\b(theorem|lemma|example)\b/g)]
  const otherCommand = /(?:^|[;\s])(?:#(?:check|eval|print|reduce|guard|guard_msgs|synth|exit|help|assert|find|lint)\b|def\b|abbrev\b|opaque\b|axiom\b|constant\b|inductive\b|structure\b|class\b|instance\b|macro\b|syntax\b|namespace\b|section\b|open\b|end\b|set_option\b|attribute\b|export\b|deriving\b|include\b|omit\b|variable\b|universe\b|initialize\b|run_cmd\b|elab\b)/
  return start?.[1] === kind && declarationWords.length === 1 && !otherCommand.test(rest.slice(start[0].length))
}

function sanitizeReport(report) {
  return { ...report, ctestDirectory: '<pinned-stage1>',
    ctestListing: report.ctestListing
      .replace(/^Internal ctest changing into directory: .*$/m,
        'Internal ctest changing into directory: <pinned-stage1>')
      .replace(/^Test project .*$/m, 'Test project <pinned-stage1>') }
}

function decodeXml(text) {
  return text.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"')
    .replace(/&apos;/g, "'").replace(/&amp;/g, '&')
}

export function verifyOfficialCtestJUnit(xmlText, expectedFixturePaths, evidence = []) {
  if (typeof xmlText !== 'string' || !Array.isArray(expectedFixturePaths) || !Array.isArray(evidence))
    throw Error('official CTest JUnit input is malformed')
  const suite = xmlText.match(/<testsuite\b([^>]*)>/)
  if (!suite) throw Error('official CTest JUnit lacks a testsuite record')
  const attribute = (text, name) => text.match(new RegExp(`\\b${name}="([^"]*)"`))?.[1]
  if (Number(attribute(suite[1], 'tests')) !== 317 || Number(attribute(suite[1], 'failures')) !== 0 ||
      Number(attribute(suite[1], 'errors') || 0) !== 0 || Number(attribute(suite[1], 'skipped')) !== 0)
    throw Error('official CTest JUnit does not record 317 successful fixture tests')
  const cases = new Map()
  const entries = [...xmlText.matchAll(/<testcase\b([^>]*)>([\s\S]*?)<\/testcase>/g)]
  if (entries.length !== 317) throw Error('official CTest JUnit does not contain 317 fixture cases')
  for (const [, attributes, body] of entries) {
    const name = attribute(attributes, 'name')
    if (!name || cases.has(name) || /<(?:failure|error|skipped)\b/.test(body))
      throw Error('official CTest JUnit contains a duplicate or unsuccessful fixture case')
    const output = decodeXml(body.match(/<system-out>([\s\S]*?)<\/system-out>/)?.[1] || '')
    cases.set(name, output)
  }
  const expected = new Set(expectedFixturePaths.map(file => file.slice('tests/'.length)))
  if (expected.size !== 317 || [...expected].some(name => !cases.has(name)) ||
      [...cases.keys()].some(name => !expected.has(name)))
    throw Error('CTest JUnit cases do not match the exact pinned fixture set')
  const outputs = new Map()
  for (const item of evidence) {
    const name = item?.fixtureTestName
    const output = cases.get(name)
    if (!output || typeof item.failureDiagnostic !== 'string' || !output.includes(item.failureDiagnostic))
      throw Error('candidate diagnostic is absent from its official CTest fixture output')
    outputs.set(name, output)
  }
  return cases
}

/** Build exact candidate evidence from pinned sources and an official CTest run. */
export function buildOfficialNegativeFixtureEvidence({ inventory, upstreamCommit, readSource,
  reportBytes, report, ctestXmlBytes, ctestRunId }) {
  if (upstreamCommit !== PINNED_COMMIT || report?.commit !== PINNED_COMMIT)
    throw Error('official negative fixture evidence must match the pinned upstream commit')
  if (typeof readSource !== 'function' || !Array.isArray(inventory?.rows) ||
      !Buffer.isBuffer(reportBytes) || !Buffer.isBuffer(ctestXmlBytes) ||
      typeof ctestRunId !== 'string' || !/^\d+$/.test(ctestRunId))
    throw Error('official negative fixture evidence lacks source, report bytes, or CTest run provenance')
  if (JSON.stringify(report) !== JSON.stringify(JSON.parse(reportBytes.toString('utf8'))))
    throw Error('official negative-suite report object does not match its recorded bytes')
  if (report.status !== 'passed' || report.totalExpected !== 317 || report.totalRegistered !== 317 ||
      report.missing?.length || report.unexpected?.length || report.ctestExitCode !== 0)
    throw Error('official negative suite did not pass the exact pinned fixture set')
  const reportHash = sha256(reportBytes)
  const registered = new Set([...report.ctestListing.matchAll(/^\s*Test #\d+: (elab_fail\/[^\s]+\.lean)\s*$/gm)]
    .map(match => `tests/${match[1]}`))
  if (registered.size !== 317) throw Error('CTest listing does not contain exactly 317 unique official fixtures')
  const pinnedFixtures = new Set(inventory.rows.filter(row => safePath(row?.file)).map(row => row.file))
  if (pinnedFixtures.size !== 317 || [...pinnedFixtures].some(file => !registered.has(file)) ||
      [...registered].some(file => !pinnedFixtures.has(file)))
    throw Error('CTest listing does not match the exact pinned inventory fixture set')
  const ctestOutputs = verifyOfficialCtestJUnit(ctestXmlBytes.toString('utf8'), [...pinnedFixtures])
  const ctestXmlHash = sha256(ctestXmlBytes)
  const fixtures = []
  for (const row of inventory.rows) {
    if (!safePath(row.file) || !registered.has(row.file)) continue
    if (!Array.isArray(row.candidates)) throw Error(`invalid candidate list for ${row.file}`)
    let source, expectedOutput
    try {
      source = readSource(row.file)
      expectedOutput = readSource(`${row.file}.out.expected`)
    } catch { continue }
    if (typeof source !== 'string' || typeof expectedOutput !== 'string' ||
        !/^[a-f0-9]{64}$/i.test(row.sourceSha256 || '') || sha256(source) !== row.sourceSha256.toLowerCase()) continue
    for (const [line, kind] of row.candidates) {
      if (!Number.isSafeInteger(line) || line < 1 || !['theorem', 'lemma', 'example'].includes(kind)) continue
      // Deliberately exact: a nearby error may belong to a different command.
      const sourceLine = source.split(/\r?\n/)[line - 1]
      if (!isUnambiguousFixtureCandidateLine(source, line, kind)) continue
      const diagnostic = diagnosticAtCandidateLine(expectedOutput, row.file, line, sourceLine)
      if (!diagnostic) continue
      const fixtureTestOutput = ctestOutputs.get(row.file.slice('tests/'.length))
      if (!fixtureTestOutput?.includes(diagnostic.text)) continue
      fixtures.push({ file: row.file, line, kind, upstreamCommit,
        candidateSourceSha256: sha256(source), fixturePath: row.file, fixtureLine: line,
        fixtureSha256: sha256(source), fixtureTestName: row.file.slice('tests/'.length),
        fixtureTestStatus: 'passed', ctestRunId, ctestReportSha256: reportHash,
        ctestResultsXmlSha256: ctestXmlHash,
        status: 'passed', expectedOutcome: 'failed', oracle: 'official-ctest',
        failureSourceLine: line, failureSourceFile: row.file.slice(row.file.lastIndexOf('/') + 1),
        failureDiagnostic: diagnostic.text,
        fixtureTestOutputSha256: sha256(fixtureTestOutput),
        failureDiagnosticSha256: sha256(diagnostic.text), failureDiagnosticStartColumn: diagnostic.startColumn,
        failureDiagnosticEndColumn: diagnostic.endColumn, candidateSourceLineSha256: sha256(sourceLine),
        expectedOutputPath: `${row.file}.out.expected`,
        expectedOutputSha256: sha256(expectedOutput) })
    }
  }
  return fixtures
}

export function buildOfficialNegativeFixtureEvidenceFromFiles({ upstreamRoot, inventoryPath,
  ctestReportPath, ctestXmlPath, ctestRunId, outputPath, sanitizedReportPath, sanitizedCtestXmlPath }) {
  const root = resolve(upstreamRoot)
  const inventory = JSON.parse(readFileSync(resolve(inventoryPath), 'utf8'))
  const originalReport = JSON.parse(readFileSync(resolve(ctestReportPath), 'utf8'))
  const report = sanitizeReport(originalReport)
  const reportBytes = Buffer.from(JSON.stringify(report, null, 2) + '\n')
  const ctestXmlBytes = Buffer.from(readFileSync(resolve(ctestXmlPath), 'utf8').replace(/\s+hostname="[^"]*"/, ''))
  execFileSync('git', ['-C', root, 'cat-file', '-e', `${PINNED_COMMIT}^{commit}`])
  if (inventory?.summary?.commit !== PINNED_COMMIT)
    throw Error('candidate inventory does not match the pinned upstream commit')
  const tracked = new Set(execFileSync('git', ['-C', root, 'ls-tree', '-r', '--name-only', PINNED_COMMIT],
    { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 }).split(/\r?\n/).filter(Boolean))
  const paths = new Set()
  for (const row of inventory.rows || []) if (safePath(row.file)) {
    paths.add(row.file)
    if (tracked.has(`${row.file}.out.expected`)) paths.add(`${row.file}.out.expected`)
  }
  const sourceBytes = readPinnedFixturesBytes(root, [...paths], PINNED_COMMIT)
  const records = buildOfficialNegativeFixtureEvidence({ inventory, upstreamCommit: PINNED_COMMIT,
    readSource: file => {
      const bytes = sourceBytes.get(file)
      if (!bytes) throw Error(`pinned fixture source is unavailable: ${file}`)
      return bytes.toString('utf8')
    }, reportBytes, report, ctestXmlBytes, ctestRunId })
  writeFileSync(resolve(outputPath), JSON.stringify(records, null, 2) + '\n')
  if (sanitizedReportPath) writeFileSync(resolve(sanitizedReportPath), reportBytes)
  if (sanitizedCtestXmlPath) writeFileSync(resolve(sanitizedCtestXmlPath), ctestXmlBytes)
  return records
}

export { PINNED_COMMIT as OFFICIAL_NEGATIVE_FIXTURE_COMMIT }

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, inventoryPath, ctestReportPath, ctestXmlPath, ctestRunId,
      outputPath, sanitizedReportPath, sanitizedCtestXmlPath] = process.argv.slice(2)
    if (!upstreamRoot || !inventoryPath || !ctestReportPath || !ctestXmlPath || !ctestRunId ||
        !outputPath || !sanitizedReportPath || !sanitizedCtestXmlPath)
      throw Error('usage: node official-negative-fixture-evidence.mjs <upstream-root> <inventory.json> <ctest-results.json> <ctest-results.xml> <run-id> <fixture-evidence.json> <sanitized-results.json> <sanitized-ctest-results.xml>')
    const records = buildOfficialNegativeFixtureEvidenceFromFiles({ upstreamRoot, inventoryPath,
      ctestReportPath, ctestXmlPath, ctestRunId, outputPath, sanitizedReportPath, sanitizedCtestXmlPath })
    console.log(JSON.stringify({ output: resolve(outputPath), officialNegativeCandidates: records.length,
      ctestRunId, upstreamCommit: PINNED_COMMIT }))
  } catch (error) {
    console.error(error.stack || error)
    process.exitCode = 1
  }
}
