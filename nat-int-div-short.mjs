import assert from 'node:assert/strict'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {relative, resolve, sep} from 'node:path'
import {spawnSync} from 'node:child_process'

const build = resolve('build/nat-int-div-short')
mkdirSync(build, {recursive: true})
const sourcePath = resolve('IntNatDivFixture.lean')
const render = spawnSync('lean', ['--run', 'Bridge.lean', '--survey', sourcePath, resolve(build, 'Replay.thy')], {
  encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000
})
const renderLog = `${render.stdout ?? ''}${render.stderr ?? ''}`
writeFileSync(resolve(build, 'bridge.log'), renderLog)
assert.equal(render.error, undefined, `Bridge render failed: ${render.error}`)
assert.equal(render.status, 0, render.stderr || 'Bridge render must succeed')
const theory = readFileSync(resolve(build, 'Replay.thy'), 'utf8')
for (const name of ['int_div_nat', 'int_div_nat_zero', 'int_mod_add', 'int_mod_mul', 'int_mod_neg', 'int_mod_wrapped_sub', 'int_mod_wrapped_sub_power']) {
  const row = renderLog.split(/\r?\n/).find(line => new RegExp(`^l\\d+ ${name} `).test(line))
  assert.ok(row, `missing exact generated mapping for ${name}`)
  if (name === 'int_mod_wrapped_sub_power') {
    assert.match(row, / #\[\] true$/, `${name} is a closed, axiom-free source proof`)
  } else {
    assert.match(row, / false$/, `${name} must use the generated bridge route`)
  }
  const id = row.match(/^(l\d+) /)?.[1]
  const block = theory.split(/(?=^lemma l\d+:)/m).find(text => text.startsWith(`lemma ${id}:`))
  assert.ok(block, `missing generated theorem for ${name}`)
  if (name.startsWith('int_div_')) {
    assert.match(block, /simp only: bridge_int_nat_div_sgn; simp; fail/)
  } else {
    assert.match(block, /simp only: bridge_int_nat_mod_add bridge_int_nat_mod_mul bridge_int_nat_mod_neg bridge_int_nat_mod_wrapped_sub bridge_int_nat_div_sgn; simp; fail/)
  }
  assert.match(block, /; fail\)\) \| \(auto simp:/, 'guarded route must retain the standard fallback')
}
assert.match(theory, /lemma bridge_int_nat_div:/)
assert.match(theory, /lemma bridge_int_nat_div_sgn:/)
assert.match(theory, /lemma bridge_int_nat_mod_add:/)
assert.match(theory, /lemma bridge_int_nat_mod_mul:/)
assert.match(theory, /lemma bridge_int_nat_mod_neg:/)
assert.match(theory, /lemma bridge_int_nat_mod_wrapped_sub:/)
writeFileSync(resolve(build, 'ROOT'), 'session NatIntDivShort = HOL + theories Replay\n')
const sessionDir = relative(process.cwd(), build).replaceAll(sep, '/')
const args = ['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', sessionDir, 'NatIntDivShort']
const checked = process.platform === 'win32'
  ? spawnSync('cmd.exe', ['/d', '/s', '/c', `isabelle.cmd ${args.join(' ')}`], {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000})
  : spawnSync('isabelle', args, {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000})
const isabelleLog = `${checked.stdout ?? ''}\n${checked.stderr ?? ''}`
writeFileSync(resolve(build, 'isabelle.log'), isabelleLog)
assert.equal(checked.error, undefined, `Isabelle fixture did not execute: ${checked.error}`)
assert.equal(checked.status, 0, isabelleLog)
assert.match(isabelleLog, /Finished NatIntDivShort/)
process.stdout.write('Verified guarded Nat-to-Int division and modular conversions.\n')
