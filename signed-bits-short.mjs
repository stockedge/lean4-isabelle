import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'

const bridge = readFileSync('Bridge.lean', 'utf8')
const match = bridge.match(/def signedBitNormalizers : String :=\s*r#"([\s\S]*?)"#/)
if (!match) throw new Error('signed-bit normalizer block was not found')
const helpers = match[1]
if (/\bomega\b/.test(helpers)) throw new Error('signed-bit helpers must use pinned HOL methods')
for (const route of [
  'bridge_signed_abs_nat_mod', 'bridge_bit_at', 'bridge_pow_bit_top',
  'bridge_msb_bit', 'bridge_bit_reverse_index'
]) {
  if (!bridge.includes(route)) throw new Error(`missing generated route: ${route}`)
}

const goals = readFileSync('SignedBitsGoals.thy', 'utf8')
const output = `theory SignedBitsShort imports Main\nbegin\n\nunbundle bit_operations_syntax\nlemma residue_mono: "m dvd n \\<Longrightarrow> x mod m \\<le> x mod n" for m n x :: nat\n  by (metis mod_mod_cancel mod_less_eq_dividend)\n\n${helpers}\n${goals}\nend\n`
mkdirSync('build/signed-bits-short', { recursive: true })
writeFileSync('build/signed-bits-short/SignedBitsShort.thy', output)
writeFileSync('build/signed-bits-short/ROOT', 'session SignedBitsShort = HOL + theories SignedBitsShort\n')
