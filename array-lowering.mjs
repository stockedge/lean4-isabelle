import assert from 'node:assert/strict'
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { spawnSync } from 'node:child_process'
import { resolve } from 'node:path'

const root = resolve(import.meta.dirname)
const base = resolve(root, 'build/array-lowering')
rmSync(base, { recursive: true, force: true })
mkdirSync(base, { recursive: true })
const input = resolve(root, 'ArrayLoweringFixture.lean')
const output = resolve(base, 'Replay.thy')
const lines = resolve(base, 'lines')
writeFileSync(lines, '1,5,9,13,17,21')
const lean = spawnSync(process.env.LEAN_BIN || 'lean', ['--run', resolve(root, 'Bridge.lean'), '--survey', input, output, lines], {
  cwd: root, encoding: 'utf8', timeout: 600_000, maxBuffer: 8_000_000
})
assert.equal(lean.error, undefined, lean.error?.message)
assert.equal(lean.status, 0, lean.stderr || lean.stdout)
assert.ok(existsSync(output), 'Bridge did not emit Replay.thy')
const generated = readFileSync(output, 'utf8')
assert.equal((generated.match(/^lemma l\d+:/gm) || []).length, 6)
assert.equal((lean.stdout.match(/^SOURCE /gm) || []).length, 6)
assert.equal((generated.match(/^ML \\<open>if null \(Thm_Deps\.all_oracles /gm) || []).length, 6,
  'every translated theorem must carry an oracle dependency guard')
writeFileSync(resolve(base, 'ROOT'), 'session ArrayLowering = HOL + theories Replay\n')
const isabelle = spawnSync(process.env.ISABELLE_BIN || 'isabelle', ['build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-D', 'build/array-lowering'], {
  cwd: root, encoding: 'utf8', timeout: 600_000, maxBuffer: 8_000_000,
  shell: process.platform === 'win32',
  env: { ...process.env, _JAVA_OPTIONS: '-Xms64m -Xmx512m -XX:ActiveProcessorCount=2' }
})
assert.equal(isabelle.error, undefined, isabelle.error?.message)
assert.equal(isabelle.status, 0, isabelle.stderr || isabelle.stdout)
console.log('verified six Array lowering declarations')
