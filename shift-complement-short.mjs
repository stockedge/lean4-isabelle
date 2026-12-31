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
  'int_shift_right_floor', 'int_shift_left', 'int_complement',
  'bv_toInt_add', 'bv_toInt_ofNat', 'bv_msb_eq_toInt'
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
assert.match(blocks.get('bv_msb_eq_toInt'), /bridge_signed_nat_negative/)
const prelude = theory.slice(0, theory.indexOf('lemma l0:'))
const cases = []
for (const [name, block] of blocks) {
  const id = renderLog.split(/\r?\n/).find(line => new RegExp(`^l\\d+ ${name} `).test(line))?.match(/^(l\d+) /)?.[1]
  const index = Number(id.slice(1))
  const caseName = `ShiftComplementCase${index}`
  const caseDir = resolve(build, 'cases', caseName)
  mkdirSync(caseDir, {recursive: true})
  const header = prelude.replace(/^theory Replay/m, `theory ${caseName}`)
  assert.notEqual(header, prelude, `could not rename generated Replay header for ${caseName}`)
  assert.match(header, new RegExp(`^theory ${caseName} imports`, 'm'))
  const caseBody = block.replace(/\nend\s*$/, '')
  const caseTheory = `${header}${caseBody}\nend\n`
  assert.match(caseTheory, new RegExp(`^theory ${caseName} imports`, 'm'))
  writeFileSync(resolve(caseDir, `${caseName}.thy`), caseTheory)
  writeFileSync(resolve(caseDir, 'ROOT'), `session ${caseName} = HOL + theories ${caseName}\n`)
  cases.push({session: caseName, sessionDir: relative(process.cwd(), caseDir).replaceAll(sep, '/')})
}
const logs = []
const failures = []
for (const {session, sessionDir} of cases) {
  const args = ['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', sessionDir, session]
  const checked = process.platform === 'win32'
    ? spawnSync('cmd.exe', ['/d', '/s', '/c', `isabelle.cmd ${args.join(' ')}`], {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 120_000})
    : spawnSync('isabelle', args, {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 120_000})
  const isabelleLog = `${checked.stdout ?? ''}\n${checked.stderr ?? ''}`
  writeFileSync(resolve(build, `${session}.log`), isabelleLog)
  logs.push(`${session}: ${isabelleLog}`)
  if (checked.error) failures.push(`${session} did not execute: ${checked.error}`)
  else if (checked.status !== 0) failures.push(`${session} failed with status ${checked.status}`)
  else if (!new RegExp(`Finished ${session}`).test(isabelleLog)) failures.push(`${session} has no Finished marker`)
}
writeFileSync(resolve(build, 'isabelle.log'), logs.join('\n'))
assert.deepEqual(failures, [], failures.join('\n'))
process.stdout.write('Verified guarded shift, complement, power, and BitVec cast renderings.\n')
