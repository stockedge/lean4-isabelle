import { execFileSync, spawnSync } from 'node:child_process'
import { readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PINNED_COMMIT } from './parser-inventory.mjs'

export const CANCELLATION_FIXTURES = [
  'tests/server_interactive/cancellation.lean',
  'tests/server_interactive/cancellation_empty_by.lean',
  'tests/server_interactive/cancellation_par.lean',
  'tests/server_interactive/cancellation_try_plain.lean'
]
const TRACKED_HARNESS_FILES = [...CANCELLATION_FIXTURES, 'tests/server_interactive/run_test.lean',
  'tests/server_interactive/run_test.sh', 'tests/util.sh',
  ...CANCELLATION_FIXTURES.map(file => `${file}.out.expected`)]

function git(root, args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim()
}

function resultFiles(root) {
  const files = []
  for (const entry of readdirSync(root, { withFileTypes: true })) {
    const path = join(root, entry.name)
    if (entry.isDirectory()) files.push(...resultFiles(path))
    else if (entry.name === 'results.jsonl') files.push(path)
  }
  return files
}

function surveyObservations(root) {
  const byFile = new Map()
  for (const path of resultFiles(root)) {
    for (const [index, line] of readFileSync(path, 'utf8').split(/\r?\n/).entries()) {
      if (!line.trim()) continue
      let row
      try { row = JSON.parse(line) } catch (error) { throw Error(`${path}:${index + 1}: ${error.message}`) }
      if (!CANCELLATION_FIXTURES.includes(row.file)) continue
      if (byFile.has(row.file)) throw Error(`duplicate survey row for ${row.file}`)
      byFile.set(row.file, row)
    }
  }
  return byFile
}

export function normalizeHarnessOutput(text) {
  return text.replace(/\r\n/g, '\n')
    .replace(/(\?(\w|_\w+))\.[0-9]+/g, '$1')
    .replace(/https:\/\/lean-lang\.org\/doc\/reference\/(v?[0-9.]+(-rc[0-9]+)?|latest)/g, 'REFERENCE')
}

export function classifyHarnessRun({ status, error, stdout = '', stderr = '', expected = '' }) {
  if (error?.code === 'ETIMEDOUT')
    return { status: 'resource-error', exactOutputMatch: false, proofCredit: 0 }
  if (status === null)
    return { status: 'runner-error', exactOutputMatch: false, proofCredit: 0 }
  if (status !== 0)
    return { status: 'harness-failed', exactOutputMatch: false, proofCredit: 0 }
  const actual = normalizeHarnessOutput(stdout + stderr)
  const wanted = normalizeHarnessOutput(expected)
  if (actual !== wanted)
    return { status: 'harness-output-mismatch', exactOutputMatch: false, proofCredit: 0 }
  return { status: 'server-runner-output-matched', exactOutputMatch: true, proofCredit: 0 }
}

export function runCancellationAudit({ upstreamRoot, surveyRoot, timeoutMs = 120_000, lean = 'lean' }) {
  const root = resolve(upstreamRoot)
  const commit = git(root, ['rev-parse', 'HEAD'])
  if (commit !== PINNED_COMMIT) throw Error(`upstream commit ${commit} does not match ${PINNED_COMMIT}`)
  const changed = git(root, ['status', '--porcelain', '--untracked-files=no', '--', ...TRACKED_HARNESS_FILES])
  if (changed) throw Error(`cancellation inputs are modified: ${changed}`)
  const cwd = resolve(root, 'tests/server_interactive')
  const version = spawnSync(lean, ['--version'], { cwd, encoding: 'utf8', timeout: 30_000, windowsHide: true })
  const versionText = `${version.stdout || ''}${version.stderr || ''}`
  if (version.status !== 0 || !versionText.includes('Lean (version 4.37.1') || !versionText.includes(PINNED_COMMIT))
    throw Error(`Lean executable is not the pinned 4.37.1 toolchain: ${version.error?.message || versionText}`)
  const survey = surveyObservations(resolve(surveyRoot))
  const runner = 'run_test.lean'
  const results = []
  for (const file of CANCELLATION_FIXTURES) {
    const sourcePath = resolve(root, file)
    const source = file.split('/').at(-1)
    const expected = readFileSync(`${sourcePath}.out.expected`, 'utf8')
    const observation = survey.get(file)
    const process = spawnSync(lean, ['-Dlinter.all=false', '--run', runner, source], { cwd, encoding: 'utf8', timeout: timeoutMs,
      maxBuffer: 16 * 1024 * 1024, windowsHide: true })
    const run = classifyHarnessRun({ status: process.status, error: process.error,
      stdout: process.stdout || '', stderr: process.stderr || '', expected })
    results.push({ file,
      priorSurvey: observation ? { status: observation.status, possibleDeclarations: observation.possibleDeclarations,
        missing: observation.missing || [], sourceCount: (observation.sources || []).length,
        rejectedCount: (observation.rejected || []).length, signal: observation.signal || null,
        spawnError: observation.spawnError || null } : null,
      sourceBytes: readFileSync(sourcePath).length, expectedOutputBytes: Buffer.byteLength(expected),
      capturedStdout: process.stdout || '', capturedStderr: process.stderr || '',
      exitCode: process.status, signal: process.signal, detail: process.error?.message || null,
      ...run, translationStatus: 'unconfirmed', translationCredit: 0,
      reason: 'Lean.Server.Test.Runner validates cancellation behavior but does not export proof snapshots' })
  }
  return { upstreamCommit: commit, leanVersion: versionText.trim(), fixtures: results.length,
    possibleDeclarations: results.reduce((sum, row) => sum + (row.priorSurvey?.possibleDeclarations || 0), 0),
    priorResourceErrors: results.filter(row => row.priorSurvey?.status === 'resource-error').length,
    proofCredit: 0, results }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, surveyRoot, output, timeoutText] = process.argv.slice(2)
    if (!upstreamRoot || !surveyRoot || !output)
      throw Error('usage: node server-interactive-audit.mjs <pinned-upstream-root> <survey-artifact-root> <output.json> [timeout-ms]')
    const report = runCancellationAudit({ upstreamRoot, surveyRoot, timeoutMs: Number(timeoutText || 120_000),
      lean: process.env.LEAN_EXE || 'lean' })
    writeFileSync(resolve(output), JSON.stringify(report, null, 2) + '\n')
    console.log(JSON.stringify({ output, upstreamCommit: report.upstreamCommit, fixtures: report.fixtures,
      possibleDeclarations: report.possibleDeclarations, priorResourceErrors: report.priorResourceErrors,
      runnerMatches: report.results.filter(row => row.exactOutputMatch).length, proofCredit: report.proofCredit }))
    if (report.results.some(row => row.status !== 'server-runner-output-matched') || report.priorResourceErrors !== report.fixtures)
      process.exitCode = 1
  } catch (error) {
    console.error(error.stack || error)
    process.exitCode = 1
  }
}
