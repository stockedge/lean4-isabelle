import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { execFileSync, spawnSync } from 'node:child_process'
import assert from 'node:assert/strict'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'

const outDir = 'build/strict-proof-rejected-only/'
mkdirSync(outDir, { recursive: true })
const bridge = process.env.STRICT_PROOF_BRIDGE || 'Bridge.lean'
const fixture = 'StrictRejectedOnlyFixture.lean'
const theory = `${outDir}Replay.thy`
const normalTheory = `${outDir}NormalReplay.thy`
const manifest = `${outDir}lines.csv`
const source = readFileSync(fixture, 'utf8')
writeFileSync(manifest, Array.from({ length: source.split(/\r?\n/).length }, (_, i) => i + 1).join(','))
rmSync(theory, { force: true })
rmSync(normalTheory, { force: true })

const log = execFileSync('lean', [
  '--run', bridge, '--survey-strict-proof-terms', fixture, theory, manifest
], { encoding: 'utf8' })
writeFileSync(`${outDir}bridge.log`, log)
assert.ok(existsSync(theory), 'strict mode must write the rejection-only theory')
const generated = readFileSync(theory, 'utf8')
assert.match(generated, /^theory Replay imports Main(?: "HOL\.Rat")? begin/m)
assert.deepEqual(parseStrictProofMarkers(generated).rejected,
  [{name:'strict_rejected_only',reason:'axiom-dependency',line:3,
    deps:['strict_rejected_only_axiom'],head:'strict_rejected_only_axiom'}])
assert.match(generated, /\(\* PROOF_TERM_SELFTEST_REJECT "invalid-mutation"/)
assert.doesNotMatch(generated, /\(\* PROOF_TERM_ACCEPT /)
assert.doesNotMatch(generated, /^lemma l\d+:/m, 'rejected source candidates must not receive fake lemmas')
assert.match(generated, /\nend\s*$/)

writeFileSync(`${outDir}ROOT`, 'session StrictRejectedOnlyAudit = HOL + theories Replay\n')
execFileSync('isabelle', [
  'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=480', '-D', outDir
], { stdio: 'inherit', timeout:540_000, shell: process.platform === 'win32', env: {
  ...process.env,
  _JAVA_OPTIONS: '-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'
} })

const normal = spawnSync('lean', ['--run', bridge, '--survey', fixture, normalTheory, manifest], {
  encoding: 'utf8', maxBuffer: 8_000_000
})
assert.notEqual(normal.status, 0, 'legacy survey must retain its no-theorems failure')
assert.match(normal.stdout + normal.stderr, /no named theorems/)
assert.ok(!existsSync(normalTheory), 'legacy survey must not write an empty theory')

console.log('PASS: strict rejected-only theory and markers; normal no-theorems behavior retained')
