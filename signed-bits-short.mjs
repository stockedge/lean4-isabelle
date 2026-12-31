import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'

const bridge = readFileSync('Bridge.lean', 'utf8')
const match = bridge.match(/def signedBitNormalizers : String :=\s*r#"([\s\S]*?)"#/)
if (!match) throw new Error('signed-bit normalizer block was not found')
const helpers = match[1]
if (/\bomega\b/.test(helpers)) throw new Error('signed-bit helpers must use pinned HOL methods')
for (const route of [
  'bridge_signed_abs_pow', 'bridge_signed_abs_nat_mod', 'bridge_signed_nat_abs_mod', 'bridge_signed_abs_half_pow',
  'bridge_bit_at', 'bridge_pow_bit_top',
  'bridge_msb_bit', 'bridge_bit_last_iff', 'bridge_bit_reverse_index'
  , 'bridge_bit_and_at', 'bridge_bit_or_at'
]) {
  if (!bridge.includes(route)) throw new Error(`missing generated route: ${route}`)
}

const goals = readFileSync('SignedBitsGoals.thy', 'utf8')
const common = 'auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?'
const routeTactic = (route, fallback = common) => {
  const line = bridge.split(/\r?\n/).find(value => value.includes(route) && value.includes('++ standard ++'))
  const pieces = line?.match(/"([^"]*)"\s*\+\+\s*standard\s*\+\+\s*"([^"]*)"\s*$/)
  if (!pieces) throw new Error(`could not extract Bridge tactic for ${route}`)
  return `${pieces[1].trim()}${fallback}${pieces[2]}`
}
const expectedTactics = new Map([
  ['l140', routeTactic('bridge_bit_last_iff')],
  ['l256', routeTactic('bridge_bit_at bridge_msb_bit')],
  ['l133', routeTactic('bridge_bit_reverse_index')],
  ['l583', routeTactic('bridge_signed_abs_pow', 'auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where \'a=int], simp))?')],
  ['l125', routeTactic('bridge_bit_and_at')],
  ['l147', routeTactic('bridge_bit_or_at')],
  ['l174', routeTactic('bridge_bit_and_at')],
  ['l191', routeTactic('bridge_bit_or_at')]
])
for (const [name, expected] of expectedTactics) {
  const match = goals.match(new RegExp(`^lemma ${name}:.*\\r?\\n  (.*)$`, 'm'))
  if (!match || match[1] !== expected) throw new Error(`short regression tactic differs from Bridge route for ${name}`)
}
const output = `theory SignedBitsShort imports Main\nbegin\n\nunbundle bit_operations_syntax\nlemma residue_mono: "m dvd n \\<Longrightarrow> x mod m \\<le> x mod n" for m n x :: nat\n  by (metis mod_mod_cancel mod_less_eq_dividend)\n\n${helpers}\n${goals}\nend\n`
mkdirSync('build/signed-bits-short', { recursive: true })
writeFileSync('build/signed-bits-short/SignedBitsShort.thy', output)
writeFileSync('build/signed-bits-short/ROOT', 'session SignedBitsShort = HOL + theories SignedBitsShort\n')
