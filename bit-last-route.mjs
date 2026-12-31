import assert from 'node:assert/strict'
import {mkdirSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {delimiter, resolve} from 'node:path'

const directory = resolve('build/bit-last-route')
const driver = resolve('build/driver')
mkdirSync(driver, {recursive: true})
const modulePath = resolve(driver, 'Bridge.olean')
const launcher = resolve(driver, 'Launch.lean')
const compile = spawnSync('lean', ['-o', modulePath, 'Bridge.lean'], {stdio: 'inherit'})
if (compile.error) throw compile.error
assert.equal(compile.status, 0, 'Bridge.lean must compile')
writeFileSync(launcher, 'import Bridge\n')
const env = {...process.env, LEAN_PATH: [driver, process.env.LEAN_PATH].filter(Boolean).join(delimiter)}
function renderFixture(file, dir, session) {
  mkdirSync(dir, {recursive: true})
  const theoryPath = resolve(dir, 'Replay.thy')
  const logPath = resolve(dir, 'bridge.log')
  // Never let a previous run satisfy assertions if Lean fails before writing.
  rmSync(logPath, {force: true})
  const render = spawnSync('lean', ['--run', launcher, '--survey', file, theoryPath], {
    env, encoding: 'utf8', maxBuffer: 4_000_000
  })
  writeFileSync(logPath, `${render.stdout ?? ''}${render.stderr ?? ''}`, 'utf8')
  if (render.error) throw render.error
  assert.equal(render.status, 0, render.stderr || `Bridge fixture must render: ${file}`)
  const theory = readFileSync(theoryPath, 'utf8')
  writeFileSync(resolve(dir, 'ROOT'), `session ${session} = HOL + theories Replay\n`)
  return theory
}

const bitTheory = renderFixture('BitLastRouteFixture.lean', directory, 'BitLastRoute')
assert.match(bitTheory, /lemma l0:[\s\S]*?simp only: bridge_bit_last_iff/,
  'a variable Nat dividend must still select bridge_bit_last_iff')
assert.doesNotMatch(bitTheory, /bridge_nat_mod_add_cancel/,
  'the modular-add route must not shadow the bit-last route')

const getLsbTheory = renderFixture('BitVecGetLsbDLastFixture.lean', resolve('build/bitvec-get-lsb-last'), 'BitVecGetLsbLast')
assert.match(getLsbTheory, /lemma l1:[\s\S]*?simp only: bridge_bit_last_iff/,
  'a variable BitVec.getLsbD last-bit theorem must select bridge_bit_last_iff')
const nonLastBlock = getLsbTheory.match(/^lemma l0:[\s\S]*?(?=^ML |^end$)/m)?.[0]
assert.ok(nonLastBlock, 'missing generated non-last BitVec.getLsbD lemma')
assert.doesNotMatch(nonLastBlock, /bridge_bit_last_iff/,
  'the arbitrary-index getLsbD/getMsbD theorem must keep its general proof route')
assert.match(nonLastBlock, /bridge_bit_reverse_index/,
  'the arbitrary-index getLsbD/getMsbD theorem must use its reverse-index proof')

const modTheory = renderFixture('ModularCancellationFixture.lean', resolve('build/modular-cancel'), 'ModularCancel')
for (const lemma of ['l2', 'l3', 'l4', 'l5']) {
  const block = modTheory.match(new RegExp(`^lemma ${lemma}:[\\s\\S]*?(?=^ML |^end$)`, 'm'))?.[0]
  assert.ok(block, `missing generated modular lemma ${lemma}`)
  assert.match(block, /bridge_nat_mod_add_cancel_right/,
    `modular cancellation route must handle ${lemma}`)
  assert.match(block, /bridge_nat_mod_add_zero[\s\S]*; auto\)/,
    `modular cancellation route must finish simplified residue goals ${lemma}`)
}
assert.match(modTheory.match(/^lemma l5:[\s\S]*?(?=^ML |^end$)/m)?.[0] ?? '',
  /\(rule allI \| rule impI\)\+\)\?/,
  'ground counterexamples must not require a quantifier or implication intro')
for (const lemma of ['l0', 'l1']) {
  const block = modTheory.match(new RegExp(`^lemma ${lemma}:[\\s\\S]*?(?=^ML |^end$)`, 'm'))?.[0]
  assert.ok(block, `missing ground bitwise lemma ${lemma}`)
  assert.doesNotMatch(block, /bridge_nat_mask|bridge_bit_and_div_power2|bridge_bit_or_div_power2|bit_eqI/,
    `ground bitwise lemma ${lemma} must keep its ordinary proof path`)
}

const cooperTheory = renderFixture('CooperDvdRouteFixture.lean', resolve('build/cooper-dvd-route'), 'CooperDvdRoute')
const cooperBlock = cooperTheory.match(/^lemma l0:[\s\S]*?(?=^ML |^end$)/m)?.[0]
assert.ok(cooperBlock, 'missing generated Cooper divisibility regression')
assert.match(cooperBlock, /auto simp: ac_simps algebra_simps; presburger; fail/,
  'numeral-divisor Cooper proofs must retain the simplifying arithmetic route')
assert.ok(cooperTheory.includes('ML \\<open>if null (Thm_Deps.all_oracles @{thms l0})'),
  'Cooper divisibility regression must keep its strict oracle check')
const linearCooperTheory = renderFixture('CooperLinearRouteFixture.lean', resolve('build/cooper-linear-route'), 'CooperLinearRoute')
const linearCooperBlock = linearCooperTheory.match(/^lemma l0:[\s\S]*?(?=^ML |^end$)/m)?.[0]
assert.ok(linearCooperBlock, 'missing generated linear Cooper regression')
assert.doesNotMatch(linearCooperBlock, /intro allI impI; presburger; fail/,
  'linear goals without divisibility must retain the baseline proof route')
assert.doesNotMatch(linearCooperBlock, /bridge_int_gcd_linear_contradiction/,
  'divisible coefficient equations must not route through the gcd contradiction helper')
assert.match(linearCooperBlock, /auto simp: ac_simps algebra_simps power2_eq_square/,
  'linear goals without divisibility must keep the baseline simplifier/arithmetic route')
assert.ok(linearCooperTheory.includes('ML \\<open>if null (Thm_Deps.all_oracles @{thms l0})'),
  'linear Cooper regression must keep its strict oracle check')
const multipleDvdTheory = renderFixture('CooperMultipleDvdRouteFixture.lean', resolve('build/cooper-multiple-dvd-route'), 'CooperMultipleDvdRoute')
const multipleDvdBlock = multipleDvdTheory.match(/^lemma l0:[\s\S]*?(?=^ML |^end$)/m)?.[0]
assert.ok(multipleDvdBlock, 'missing generated multiple-divisor Cooper regression')
assert.match(multipleDvdBlock, /intro allI impI; presburger; fail/,
  'multiple fixed divisors must retain the direct Cooper arithmetic route')
assert.ok(multipleDvdTheory.includes('ML \\<open>if null (Thm_Deps.all_oracles @{thms l0})'),
  'multiple-divisor Cooper regression must keep its strict oracle check')

const normalizationDirectory = resolve('build/bitvec-normalization')
const normalizationTheory = renderFixture('BitVecNormalizationFixture.lean', normalizationDirectory, 'BitVecNormalization')
const normalizationLog = readFileSync(resolve(normalizationDirectory, 'bridge.log'), 'utf8')
assert.match(normalizationLog, /getLsbD_ofNat/)
assert.match(normalizationLog, /toInt_allOnes/)
assert.match(normalizationTheory, /lemma l0:[\s\S]*?bridge_bit_mod_pow/)
assert.match(normalizationTheory, /lemma l1:[\s\S]*?bridge_signed_nat_all_ones/)
assert.match(normalizationTheory, /Thm_Deps\.all_oracles @\{thms l0\}/)
assert.match(normalizationTheory, /Thm_Deps\.all_oracles @\{thms l1\}/)
