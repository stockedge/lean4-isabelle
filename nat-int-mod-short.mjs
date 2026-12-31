import assert from 'node:assert/strict'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {relative, resolve, sep} from 'node:path'
import {spawnSync} from 'node:child_process'

const build = resolve('build/nat-int-mod-short')
mkdirSync(build, {recursive: true})
const sourcePath = resolve('IntNatModFixture.lean')
const source = readFileSync(sourcePath, 'utf8')
const theoryPath = resolve(build, 'Replay.thy')
const render = spawnSync('lean', ['--run', 'Bridge.lean', '--survey', sourcePath, theoryPath], {
  encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000
})
const renderLog = `${render.stdout ?? ''}${render.stderr ?? ''}`
writeFileSync(resolve(build, 'bridge.log'), renderLog)
assert.equal(render.error, undefined, `Bridge render failed: ${render.error}`)
assert.equal(render.status, 0, render.stderr || 'Bridge render must succeed')

const theory = readFileSync(theoryPath, 'utf8')
const names = ['int_mod_add', 'int_mod_mul', 'int_mod_neg', 'int_mod_wrapped_sub', 'int_div_nat']
assert.equal((theory.match(/^lemma l\d+:/gm) ?? []).length, names.length)
for (const name of names) {
  const row = renderLog.split(/\r?\n/).find(line => new RegExp(`^l\\d+ ${name} `).test(line))
  assert.ok(row, `missing exact generated mapping for ${name}`)
  assert.match(row, / false$/, `${name} must report that its simp/omega source proof is not being replayed`)
  const id = row.match(/^(l\d+) /)?.[1]
  const block = theory.split(/(?=^lemma l\d+:)/m).find(text => text.startsWith(`lemma ${id}:`))
  assert.ok(block, `missing generated theorem for ${name}`)
  assert.match(block, /zmod_int of_nat_diff bridge_int_nat_div bridge_int_nat_div_sgn bridge_int_nat_mod_neg bridge_int_nat_mod_wrapped_sub/,
    `${name} did not select the Nat/Int conversion route`)
  assert.match(block, /; fail\) \| \(/, `${name} must preserve the existing fallback`)
}
assert.match(theory, /lemma bridge_int_nat_mod_wrapped_sub:/)

writeFileSync(resolve(build, 'ROOT'), 'session NatIntModShort = HOL + theories Replay\n')
const sessionDir = relative(process.cwd(), build).replaceAll(sep, '/')
const args = ['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', sessionDir, 'NatIntModShort']
const checked = process.platform === 'win32'
  ? spawnSync('cmd.exe', ['/d', '/s', '/c', `isabelle.cmd ${args.join(' ')}`], {
      encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000
    })
  : spawnSync('isabelle', args, {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000})
const isabelleLog = `${checked.stdout ?? ''}\n${checked.stderr ?? ''}`
writeFileSync(resolve(build, 'isabelle.log'), isabelleLog)
assert.equal(checked.error, undefined, `Isabelle fixture did not execute: ${checked.error}`)
assert.equal(checked.status, 0, isabelleLog)
assert.match(isabelleLog, /Finished NatIntModShort/)
process.stdout.write('Verified five guarded Nat/Int quotient and remainder conversions.\n')
