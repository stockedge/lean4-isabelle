#!/usr/bin/env node
// Run the pinned Lean repository's official elab_fail CTest subset. The CTest
// entries invoke tests/elab_fail/run_test.sh, including its expected-failure,
// exact-output, snapshot, linter, normalization, and per-fixture checks.
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdirSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

export const PINNED_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'
// CTest names are relative to upstream/tests (e.g. `elab_fail/1007.lean`),
// while the Git inventory is repository-relative (`tests/elab_fail/...`).
export const TEST_PATTERN = '^elab_fail/'

export function safeFixturePath(file) {
  return typeof file === 'string' && file.startsWith('tests/elab_fail/') &&
    file.endsWith('.lean') && !file.includes('..') && !file.includes('\\') &&
    !file.startsWith('/')
}

export function expectedCtestNames(trackedPaths) {
  const paths = new Set(trackedPaths)
  return [...paths].filter(file => safeFixturePath(file) && !paths.has(`${file}.no_test`)).sort()
}

export function parseCtestListing(text) {
  return [...text.matchAll(/^\s*Test\s+#\d+:\s+(elab_fail\/[^\s]+\.lean)\s*$/gm)]
    .map(match => `tests/${match[1]}`).sort()
}

export function compareFixtureSets(expected, registered) {
  const expectedSet = new Set(expected), registeredSet = new Set(registered)
  return {
    missing: expected.filter(file => !registeredSet.has(file)),
    unexpected: registered.filter(file => !expectedSet.has(file))
  }
}

function git(root, ...args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 }).trim()
}

function run(command, args, opts = {}) {
  return spawnSync(command, args, { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024, ...opts })
}

export function runAudit({ root, ctestDir, timeoutSeconds = 120, parallel = 2, reportDir = 'build/negative-suite' }) {
  reportDir = resolve(reportDir)
  mkdirSync(reportDir, { recursive: true })
  const commit = git(root, 'rev-parse', 'HEAD')
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  try {
    execFileSync('git', ['-C', root, 'diff', '--quiet', 'HEAD', '--', 'tests/elab_fail'])
  } catch {
    throw Error('tests/elab_fail has local modifications; audit the pinned fixtures unchanged')
  }

  const tracked = git(root, 'ls-files', '-z', 'tests/elab_fail').split('\0').filter(Boolean)
  const expected = expectedCtestNames(tracked)
  if (!expected.length) throw Error('pinned checkout has no tracked tests/elab_fail fixtures')
  const trackedSet = new Set(tracked)
  const excluded = tracked.filter(file => safeFixturePath(file) && trackedSet.has(`${file}.no_test`))
  const outputIgnored = expected.filter(file => trackedSet.has(`${file}.out.ignored`))
  const emptyOutputExpected = expected.filter(file =>
    !trackedSet.has(`${file}.out.ignored`) && !trackedSet.has(`${file}.out.expected`))

  const listing = run('ctest', ['--test-dir', ctestDir, '-N', '-R', TEST_PATTERN], { timeout: 30_000 })
  if (listing.error || listing.status !== 0)
    throw Error(`CTest listing failed: ${listing.error?.message || listing.stderr || listing.stdout}`)
  const registered = parseCtestListing(listing.stdout)
  const diff = compareFixtureSets(expected, registered)
  const report = {
    commit,
    officialRunner: 'upstream/tests/elab_fail/run_test.sh via CTest',
    testPattern: TEST_PATTERN,
    totalExpected: expected.length,
    totalRegistered: registered.length,
    excludedByNoTest: excluded,
    outputIgnoredByUpstream: outputIgnored,
    emptyOutputExpected: emptyOutputExpected,
    missing: diff.missing,
    unexpected: diff.unexpected,
    ctestDirectory: resolve(ctestDir),
    ctestListing: listing.stdout,
    ctestListingStderr: listing.stderr || '',
    ctestExitCode: null,
    status: 'not-run'
  }

  let output = ''
  if (diff.missing.length || diff.unexpected.length) {
    report.status = 'registration-mismatch'
    output = `Registered CTest fixtures do not exactly match the pinned tracked elab_fail files.\n${listing.stdout || ''}\n${listing.stderr || ''}`
  } else {
    const junit = resolve(reportDir, 'ctest-results.xml')
    const invocation = run('ctest', [
      '--test-dir', ctestDir, '-R', TEST_PATTERN,
      '--output-on-failure', '--output-junit', junit,
      '--timeout', String(timeoutSeconds), '--parallel', String(parallel)
    ], { timeout: 60 * 60 * 1000 })
    report.ctestExitCode = invocation.status
    report.status = invocation.status === 0 ? 'passed' : invocation.error?.code === 'ETIMEDOUT' ? 'timeout' : 'failed'
    output = `${invocation.stdout || ''}\n${invocation.stderr || ''}`
    if (invocation.error) output += `\nRunner error: ${invocation.error.message}\n`
  }

  writeFileSync(resolve(reportDir, 'results.json'), JSON.stringify(report, null, 2) + '\n')
  writeFileSync(resolve(reportDir, 'ctest.log'), output)
  return report
}

function parseArgs(args) {
  const opts = { root: args[0], ctestDir: args[1], timeoutSeconds: 120, parallel: 2, reportDir: 'build/negative-suite' }
  if (!opts.root || !opts.ctestDir)
    throw Error('usage: node negative-suite.mjs /path/to/pinned/lean4 /path/to/configured/stage1 [--timeout-seconds N] [--parallel N] [--report-dir DIR]')
  for (let i = 2; i < args.length; i++) {
    if (args[i] === '--timeout-seconds') opts.timeoutSeconds = Number(args[++i])
    else if (args[i] === '--parallel') opts.parallel = Number(args[++i])
    else if (args[i] === '--report-dir') opts.reportDir = args[++i]
    else throw Error(`unknown option: ${args[i]}`)
  }
  if (!Number.isSafeInteger(opts.timeoutSeconds) || opts.timeoutSeconds < 1) throw Error('timeout must be a positive integer')
  if (!Number.isSafeInteger(opts.parallel) || opts.parallel < 1) throw Error('parallel must be a positive integer')
  return opts
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const report = runAudit(parseArgs(process.argv.slice(2)))
    console.log(JSON.stringify({ status: report.status, expected: report.totalExpected,
      registered: report.totalRegistered, ctestExitCode: report.ctestExitCode }, null, 2))
    if (report.status !== 'passed') process.exitCode = 1
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error))
    process.exitCode = 1
  }
}
