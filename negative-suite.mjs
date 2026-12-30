#!/usr/bin/env node
// Validate Lean's upstream expected-error fixtures independently of HOL replay.
// A fixture is credited only when Lean itself succeeds after its #guard_msgs
// expectations have matched. No arbitrary compiler failure counts as a pass.
import { execFileSync, spawnSync } from 'node:child_process'
import { readFileSync, mkdirSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

export const PINNED_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'

export function safeFixturePath(file) {
  return typeof file === 'string' && file.startsWith('tests/elab_fail/') &&
    file.endsWith('.lean') && !file.includes('..') && !file.includes('\\') &&
    !file.startsWith('/')
}

// Remove Lean comments while preserving code. This lets a literal mention in
// an explanatory comment satisfy neither the directive check nor the audit.
export function codeOnly(source) {
  let out = '', depth = 0, lineComment = false, quoted = false
  for (let i = 0; i < source.length; i++) {
    const c = source[i], pair = source.slice(i, i + 2)
    if (lineComment) {
      if (c === '\n') { lineComment = false; out += '\n' } else out += ' '
      continue
    }
    if (quoted) {
      if (c === '\\') { out += '  '; i++; continue }
      if (c === '"') quoted = false
      out += c === '\n' ? '\n' : ' '
      continue
    }
    if (depth) {
      if (pair === '/-') { depth++; out += '  '; i++; continue }
      if (pair === '-/') { depth--; out += '  '; i++; continue }
      out += c === '\n' ? '\n' : ' '
      continue
    }
    if (pair === '--') { lineComment = true; out += '  '; i++; continue }
    if (pair === '/-') { depth = 1; out += '  '; i++; continue }
    if (c === '"') { quoted = true; out += ' '; continue }
    out += c
  }
  return out
}

export function hasGuardMsgs(source) {
  return /(?:^|\s)#guard_msgs\b/.test(codeOnly(source))
}

export function classifyRun({ guarded, status, error, signal }) {
  if (!guarded) return { status: 'unsupported', reason: 'no-code-guard_msgs' }
  if (error?.code === 'ETIMEDOUT' || signal === 'SIGTERM' || signal === 'SIGKILL')
    return { status: 'timeout', reason: error?.code || signal }
  if (error) return { status: 'runner-error', reason: error.code || error.message }
  if (status === 0) return { status: 'checked', reason: 'guarded-diagnostics-matched' }
  return { status: 'failed', reason: `lean-exit-${status ?? 'unknown'}` }
}

function git(root, ...args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 }).trim()
}

export function runAudit({ root, lean = 'lean', timeoutMs = 30_000, maxBuffer = 4_000_000 }) {
  const commit = git(root, 'rev-parse', 'HEAD')
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  try {
    execFileSync('git', ['-C', root, 'diff', '--quiet', 'HEAD', '--', 'tests/elab_fail'])
  } catch {
    throw Error('tests/elab_fail has local modifications; audit the pinned fixtures unchanged')
  }
  const version = execFileSync(lean, ['--version'], { encoding: 'utf8', timeout: timeoutMs }).trim()
  if (!/\bversion 4\.37\.1\b/.test(version)) throw Error(`expected Lean 4.37.1, got: ${version}`)
  const files = git(root, 'ls-files', '-z', 'tests/elab_fail').split('\0')
    .filter(file => file.endsWith('.lean')).sort()
  if (!files.length) throw Error('pinned checkout has no tracked tests/elab_fail fixtures')

  const results = files.map(file => {
    if (!safeFixturePath(file)) return { file, status: 'unsupported', reason: 'unsafe-fixture-path' }
    const source = readFileSync(resolve(root, file), 'utf8')
    const guarded = hasGuardMsgs(source)
    if (!guarded) return { file, status: 'unsupported', reason: 'no-code-guard_msgs' }
    const p = spawnSync(lean, [file], {
      cwd: root, encoding: 'utf8', timeout: timeoutMs, maxBuffer,
      env: process.env
    })
    const outcome = classifyRun({ guarded, status: p.status, error: p.error, signal: p.signal })
    return { file, ...outcome, exitCode: p.status, signal: p.signal || null,
      stdout: (p.stdout || '').slice(-4000), stderr: (p.stderr || '').slice(-4000) }
  })
  const counts = Object.fromEntries([...new Set(results.map(r => r.status))]
    .sort().map(status => [status, results.filter(r => r.status === status).length]))
  return { commit, leanVersion: version, total: results.length, counts, results }
}

function parseArgs(args) {
  const opts = { root: args[0], timeoutMs: 30_000, output: 'build/negative-suite' }
  if (!opts.root) throw Error('usage: node negative-suite.mjs /path/to/pinned/lean4 [--timeout-ms N] [--output DIR]')
  for (let i = 1; i < args.length; i++) {
    if (args[i] === '--timeout-ms') opts.timeoutMs = Number(args[++i])
    else if (args[i] === '--output') opts.output = args[++i]
    else throw Error(`unknown option: ${args[i]}`)
  }
  if (!Number.isSafeInteger(opts.timeoutMs) || opts.timeoutMs < 1) throw Error('timeout must be a positive integer')
  return opts
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const opts = parseArgs(process.argv.slice(2))
    const report = runAudit(opts)
    const out = resolve(opts.output)
    mkdirSync(out, { recursive: true })
    writeFileSync(resolve(out, 'results.json'), JSON.stringify(report, null, 2) + '\n')
    writeFileSync(resolve(out, 'results.jsonl'), report.results.map(r => JSON.stringify(r)).join('\n') + '\n')
    console.log(JSON.stringify({ commit: report.commit, total: report.total, counts: report.counts }, null, 2))
    if (report.results.some(r => r.status !== 'checked')) process.exitCode = 1
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error))
    process.exitCode = 1
  }
}
