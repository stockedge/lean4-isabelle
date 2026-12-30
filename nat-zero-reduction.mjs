import assert from 'node:assert/strict'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {relative, resolve, sep, delimiter} from 'node:path'
import {spawnSync} from 'node:child_process'

const build = resolve('build/nat-zero-reduction')
const driver = resolve('build/driver')
mkdirSync(build, {recursive: true})
mkdirSync(driver, {recursive: true})
const compile = spawnSync('lean', ['-o', resolve(driver, 'Bridge.olean'), 'Bridge.lean'], {
  encoding: 'utf8', maxBuffer: 8_000_000
})
assert.equal(compile.status, 0, compile.stderr || 'Bridge.lean must compile')
const launcher = resolve(driver, 'Launch.lean')
writeFileSync(launcher, 'import Bridge\n')

const sourcePath = resolve('NatZeroReductionFixture.lean')
const source = readFileSync(sourcePath, 'utf8')
const selectedLines = [1, 3, 5, 7, 9]
const manifest = resolve(build, 'lines')
writeFileSync(manifest, selectedLines.join(','))
const theoryPath = resolve(build, 'Replay.thy')
const env = {...process.env, LEAN_PATH: [driver, process.env.LEAN_PATH].filter(Boolean).join(delimiter)}
const rendered = spawnSync('lean', ['--run', launcher, '--survey', sourcePath, theoryPath, manifest], {
  env, encoding: 'utf8', maxBuffer: 4_000_000
})
const log = `${rendered.stdout ?? ''}${rendered.stderr ?? ''}`
writeFileSync(resolve(build, 'bridge.log'), log)
assert.equal(rendered.error, undefined, `Lean fixture render did not execute: ${rendered.error}`)
assert.equal(rendered.status, 0, rendered.stderr || 'Lean fixture render must succeed')

const expected = [
  ['nat_shiftl_huge_mul_zero', 'mult_zero_left'],
  ['nat_shiftl_nested_mul_zero', 'mult_zero_left'],
  ['nat_bitwise_nested_div_zero', 'div_0'],
  ['nat_bitwise_nested_mul_zero', 'mult_zero_left'],
  ['nat_shiftl_small_zero', null]
]
const theory = readFileSync(theoryPath, 'utf8')
for (let i = 0; i < expected.length; i++) {
  const [name, rule] = expected[i]
  const map = log.split(/\r?\n/).find(line => new RegExp(`^l\\d+ ${name} `).test(line))
  assert.ok(map, `missing exact source mapping for ${name}`)
  assert.match(map, / true$/, `${name} must retain source proof guidance`)
  const id = map.match(/^(l\d+) /)?.[1]
  assert.ok(id, `missing generated theorem ID for ${name}`)
  const block = theory.split(/(?=^lemma l\d+:)/m).find(text => text.startsWith(`lemma ${id}:`))
  assert.ok(block, `missing generated Isabelle theorem l${i}`)
  if (rule) {
    assert.match(block, new RegExp(`by \\(rule ${rule}\\)`), `${name} must use a direct zero rule`)
    assert.doesNotMatch(block, /simp/, `${name} must not simplify or evaluate the large shift count`)
  } else {
    assert.match(block, /apply \(rule refl \| simp\)/, `${name} should retain the ordinary fast reflexivity route`)
    assert.doesNotMatch(block, /mult_zero_left/)
  }
}

writeFileSync(resolve(build, 'ROOT'), 'session NatZeroReduction = HOL + theories Replay\n')
const sessionDir = relative(process.cwd(), build).replaceAll(sep, '/')
const args = ['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', sessionDir, 'NatZeroReduction']
const check = process.platform === 'win32'
  ? spawnSync('cmd.exe', ['/d', '/s', '/c', `isabelle.cmd ${args.join(' ')}`], {
      encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000
    })
  : spawnSync('isabelle', args, {encoding: 'utf8', maxBuffer: 4_000_000, timeout: 300_000})
const isabelleLog = `${check.stdout ?? ''}\n${check.stderr ?? ''}`
writeFileSync(resolve(build, 'isabelle.log'), isabelleLog)
assert.equal(check.error, undefined, `Isabelle fixture build did not execute: ${check.error}`)
assert.equal(check.status, 0, isabelleLog)
assert.match(isabelleLog, /Finished NatZeroReduction/)
process.stdout.write('Verified 4 source-guided large zero reductions and the small-shift fallback.\n')
