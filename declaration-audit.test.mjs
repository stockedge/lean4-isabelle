import test from 'node:test'
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { compareCandidateLines, codeLines, exitLine, makeBatches, parseLeanOutput, regexCandidates, validFixturePath } from './declaration-audit.mjs'

test('Lean-style source masking ignores nested comments and quoted declaration text', () => {
  const src = `-- theorem line_comment : True := by trivial
/- outer
  /- theorem nested_comment : True := by trivial -/
-/
def decoy := "theorem in_string : True := by trivial"
theorem actual : True := by trivial`
  assert.deepEqual(regexCandidates(src), [{ line: 6, kind: 'theorem' }])
  assert.match(codeLines(src)[5], /^theorem actual/)
})

test('line comparison accounts for multiple parser declarations on one line', () => {
  assert.deepEqual(compareCandidateLines(
    [{ line: 8, kind: 'example' }],
    [{ line: 8, column: 0, kind: 'example' }, { line: 8, column: 29, kind: 'theorem' }]
  ), [{ line: 8, regexCount: 1, parserCount: 2, difference: 'parser-only' }])
})

test('exit line uses the same nested-comment and string masking as declaration inventory', () => {
  const source = `-- #exit\n/- outer\n  /- #exit -/\n-/\ndef text := "#exit"\nr"## #exit ##"\n#exit`
  assert.equal(exitLine(source), 7)
  assert.equal(exitLine('theorem t : True := by trivial\n'), null)
})

test('accepts only tracked upstream Lean fixture paths', () => {
  assert.equal(validFixturePath('tests/elab/example.lean'), true)
  assert.equal(validFixturePath('doc/examples/demo.lean'), true)
  assert.equal(validFixturePath('tests/../outside.lean'), false)
  assert.equal(validFixturePath('tests/elab/example.txt'), false)
})

test('bounds full-corpus subprocesses into ordered, non-overlapping batches', () => {
  assert.deepEqual(makeBatches(['a', 'b', 'c', 'd', 'e'], 2), [['a', 'b'], ['c', 'd'], ['e']])
  assert.throws(() => makeBatches(['a'], 0), /positive integer/)
})

test('preserves file-level parser failures in the machine-readable output', () => {
  const row = { file: 'tests/elab/a.lean', status: 'parse-error', candidates: [], parseErrors: [{ line: 9, message: 'unsupported syntax' }] }
  assert.deepEqual(parseLeanOutput(`compiler startup\nDECL_AUDIT\t${JSON.stringify(row)}\n`), [row])
})

test('parses Lean syntax and compares representative declarations', { timeout: 600_000 }, () => {
  const repo = resolve(import.meta.dirname)
  const lean = process.env.LEAN_BIN || 'lean'
  const fixture = resolve(repo, 'DeclarationAuditFixture.lean')
  const localUpstream = process.env.UPSTREAM_ROOT ? resolve(repo, process.env.UPSTREAM_ROOT) : resolve(repo, 'upstream')
  const upstreamRoot = existsSync(localUpstream) ? localUpstream : resolve(repo, '..', 'upstream')
  const upstream = resolve(upstreamRoot, 'tests/elab/match_lit_issues.lean')
  const helper = resolve(repo, 'DeclarationAudit.lean')
  const proc = spawnSync(lean, ['--run', helper, fixture, upstream], {
    cwd: repo, encoding: 'utf8', timeout: 600_000, maxBuffer: 16 * 1024 * 1024
  })
  assert.equal(proc.error, undefined, proc.error?.message)
  assert.equal(proc.status, 0, proc.stderr || proc.stdout)
  const rows = parseLeanOutput(proc.stdout)
  assert.equal(rows.length, 2, proc.stdout)
  const synthetic = rows.find(row => row.file === fixture)
  const official = rows.find(row => row.file === upstream)
  assert.equal(synthetic.status, 'parsed', JSON.stringify(synthetic))
  assert.deepEqual(synthetic.candidates.map(c => c.line), [6, 8, 10, 10, 13])
  assert.equal(synthetic.candidates.length, 5)
  assert.equal(regexCandidates(readFileSync(fixture, 'utf8')).length, 3)
  assert.equal(official.status, 'parsed', JSON.stringify(official))
  assert.equal(official.candidates.length, 30)
  assert.equal(official.parseErrors.length, 0)
})
