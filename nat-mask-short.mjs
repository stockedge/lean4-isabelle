import assert from 'node:assert/strict'
import {existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {delimiter, relative, resolve, sep} from 'node:path'
import {execFileSync, spawnSync} from 'node:child_process'

const build = resolve('build/nat-mask-short')
const driver = resolve('build/driver')
mkdirSync(build, {recursive: true})
mkdirSync(driver, {recursive: true})

const compile = spawnSync('lean', ['-o', resolve(driver, 'Bridge.olean'), 'Bridge.lean'], {
  encoding: 'utf8', maxBuffer: 8_000_000
})
assert.equal(compile.status, 0, compile.stderr || 'Bridge.lean must compile')

const launcher = resolve(driver, 'Launch.lean')
writeFileSync(launcher, 'import Bridge\n')
const source = resolve('NatMaskFixture.lean')
const upstreamRoot = existsSync(resolve('upstream')) ? resolve('upstream') : resolve('../upstream')
const upstreamRelative = 'tests/elab/grind_hom_and_mask.lean'
const upstreamPath = resolve(upstreamRoot, upstreamRelative)
assert.equal(execFileSync('git', ['-C', upstreamRoot, 'rev-parse', 'HEAD'], {encoding: 'utf8'}).trim(),
  '6be762c4573d467cf3159beda61a8e74cc269a36', 'upstream checkout must match the pinned Lean revision')
assert.equal(execFileSync('git', ['-C', upstreamRoot, 'hash-object', upstreamRelative], {encoding: 'utf8'}).trim(),
  '0454ccc6c293e60f16d903bcb39a6bdcd0a358e9', 'upstream mask fixture source blob changed')
const upstream = readFileSync(upstreamPath, 'utf8')
const goals = [
  ['nat_mask_slice', 'x &&& 16 = x / 16 % 2 * 16'],
  ['nat_mask_slice_swapped', '0xe0 &&& x = x / 32 % 8 * 32'],
  ['nat_mask_le', 'x &&& 0xe0 ≤ x'],
  ['nat_mask_mod_zero', '(x &&& 0xe0) % 32 = 0'],
  ['nat_mask_large', 'x &&& 0xffffffff00000000 = x / 2^32 % 2^32 * 2^32']
]
for (const [, goal] of goals) assert.ok(upstream.includes(goal), `upstream goal changed or missing: ${goal}`)
const theoryPath = resolve(build, 'Replay.thy')
const env = {...process.env, LEAN_PATH: [driver, process.env.LEAN_PATH].filter(Boolean).join(delimiter)}
const rendered = spawnSync('lean', ['--run', launcher, '--survey', source, theoryPath], {
  env, encoding: 'utf8', maxBuffer: 4_000_000
})
const log = `${rendered.stdout ?? ''}${rendered.stderr ?? ''}`
writeFileSync(resolve(build, 'bridge.log'), log)
assert.equal(rendered.error, undefined, `Lean render did not execute: ${rendered.error}`)
assert.equal(rendered.status, 0, rendered.stderr || 'Lean render must succeed')

const theory = readFileSync(theoryPath, 'utf8')
for (const [expected] of goals) {
  const mapping = log.split(/\r?\n/).find(line => /^l\d+ /.test(line) && line.includes(expected))
  const id = mapping?.match(/^(l\d+) /)?.[1]
  assert.ok(id, `missing generated mapping for ${expected}`)
  const block = theory.split(/(?=^lemma l\d+:)/m).find(text => text.startsWith(`lemma ${id}:`))
  assert.ok(block, `missing generated theorem ${id}`)
  assert.ok(block.includes('bridge_nat_mask'), `mask route missing for ${expected}`)
  assert.match(block, /; fail\) \| \(/, `existing arithmetic fallback missing for ${expected}`)
}

writeFileSync(resolve(build, 'ROOT'), 'session NatMaskShort = HOL + theories Replay\n')
writeFileSync(resolve(build, 'render-summary.txt'), 'Rendered five named fixtures matching upstream grind_hom_and_mask goals.\n')
const sessionDir = relative(process.cwd(), build).replaceAll(sep, '/')
const args = ['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', sessionDir, 'NatMaskShort']
const checked = process.platform === 'win32'
  ? spawnSync('cmd.exe', ['/d', '/s', '/c', `isabelle.cmd ${args.join(' ')}`], {
      encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000
    })
  : spawnSync('isabelle', args, {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000})
const isabelleLog = `${checked.stdout ?? ''}\n${checked.stderr ?? ''}`
writeFileSync(resolve(build, 'isabelle.log'), isabelleLog)
assert.equal(checked.error, undefined, `Isabelle mask fixture did not execute: ${checked.error}`)
assert.equal(checked.status, 0, isabelleLog)
assert.match(isabelleLog, /Finished NatMaskShort/)
process.stdout.write('Verified five exact mask goals through bridge_nat_mask with fallback.\n')
