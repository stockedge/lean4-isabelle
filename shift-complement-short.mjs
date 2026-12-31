import assert from 'node:assert/strict'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {relative, resolve, sep} from 'node:path'
import {spawnSync} from 'node:child_process'

const build = resolve('build/shift-complement-short')
mkdirSync(build, {recursive: true})
const render = spawnSync('lean', ['--run', 'Bridge.lean', '--survey', resolve('ShiftComplementFixture.lean'), resolve(build, 'Replay.thy')], {
  encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000
})
const renderLog = `${render.stdout ?? ''}${render.stderr ?? ''}`
writeFileSync(resolve(build, 'bridge.log'), renderLog)
assert.equal(render.error, undefined, `Bridge render failed: ${render.error}`)
assert.equal(render.status, 0, render.stderr || 'Bridge render must succeed')
const theory = readFileSync(resolve(build, 'Replay.thy'), 'utf8')
const expected = [
  'bv_natcast', 'bv_mask_subtract', 'bv_pow_unsigned', 'bv_pow_signed', 'bv_shift_right_signed',
  'bv_complement_signed', 'bv_complement_value', 'bv_complement_sum',
  'bv_shift_left_signed', 'bv_shift_left_nested', 'bv_shift_left_one',
  'int_shift_right_floor', 'int_shift_left', 'int_complement'
]
const blocks = new Map()
for (const name of expected) {
  const row = renderLog.split(/\r?\n/).find(line => new RegExp(`^l\\d+ ${name} `).test(line))
  assert.ok(row, `missing exact generated mapping for ${name}`)
  assert.match(row, / false$/, `${name} unexpectedly used a source-guided route`)
  const id = row.match(/^(l\d+) /)?.[1]
  const block = theory.split(/(?=^lemma l\d+:)/m).find(text => text.startsWith(`lemma ${id}:`))
  assert.ok(block, `missing generated theorem for ${name}`)
  blocks.set(name, block)
}
for (const name of ['bv_pow_unsigned', 'bv_pow_signed']) assert.match(blocks.get(name), /\^/)
for (const name of ['bv_complement_signed', 'bv_complement_sum']) {
  assert.match(blocks.get(name), /2 \^.*- 1 -/)
  assert.match(blocks.get(name), /-[\s\S]*- 1/)
}
assert.match(blocks.get('bv_complement_value'), /2 \^.*- 1 -/)
assert.match(blocks.get('int_complement'), /-[\s\S]*- \(1::int\)/)
for (const name of ['bv_shift_right_signed', 'int_shift_right_floor']) assert.match(blocks.get(name), /div \(2 \^/)
for (const name of ['bv_shift_left_signed', 'bv_shift_left_nested', 'bv_shift_left_one', 'int_shift_left']) assert.match(blocks.get(name), /\*.*2 \^/)
assert.match(blocks.get('bv_natcast'), /mod \(2 \^/)
assert.match(blocks.get('bv_mask_subtract'), /bridge_int_nat_mod_wrapped_sub/)
writeFileSync(resolve(build, 'ROOT'), 'session ShiftComplementShort = HOL + theories Replay\n')
const sessionDir = relative(process.cwd(), build).replaceAll(sep, '/')
const args = ['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', sessionDir, 'ShiftComplementShort']
const checked = process.platform === 'win32'
  ? spawnSync('cmd.exe', ['/d', '/s', '/c', `isabelle.cmd ${args.join(' ')}`], {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000})
  : spawnSync('isabelle', args, {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000})
const isabelleLog = `${checked.stdout ?? ''}\n${checked.stderr ?? ''}`
writeFileSync(resolve(build, 'isabelle.log'), isabelleLog)
assert.equal(checked.error, undefined, `Isabelle fixture did not execute: ${checked.error}`)
assert.equal(checked.status, 0, isabelleLog)
assert.match(isabelleLog, /Finished ShiftComplementShort/)
process.stdout.write('Verified guarded shift, complement, power, and BitVec cast renderings.\n')
