import test from 'node:test'
import assert from 'node:assert/strict'
import {isLargeArithmeticSingleton} from './survey-large-arithmetic.mjs'

function largeNatLemma({quantifiers, multiplications}) {
  const binders = Array.from({length: quantifiers}, (_, i) => `\\<forall>x${i}::nat. `).join('')
  const products = Array.from({length: multiplications}, () => '(2::nat) * 3').join(' + ')
  return `lemma l0: "${binders}\\<not> (${products} = 0)"\n  by simp\n`
}

const fixedDivisorContradiction = `lemma l5: "(\\<forall>x0::int. (\\<forall>x1::int. (
  (5::int) \\<le> ((2::int) * x0 + x1) \\<longrightarrow>
  ((3::int) * x0 + (2::int) * x1) \\<le> (14::int) \\<longrightarrow>
  (7::int) dvd x0 \\<longrightarrow> (4::int) dvd x1 \\<longrightarrow>
  x1 \\ge> (4::int) \\<longrightarrow> False)))"
  by presburger\n`

test('selects a single structurally large Nat arithmetic obligation', () => {
  assert.equal(isLargeArithmeticSingleton(largeNatLemma({quantifiers: 30, multiplications: 180})), true)
})

test('selects a small fixed-divisor linear contradiction', () => {
  assert.equal(isLargeArithmeticSingleton(fixedDivisorContradiction), true)
})

test('does not select large expressions with too few quantified variables', () => {
  assert.equal(isLargeArithmeticSingleton(largeNatLemma({quantifiers: 2, multiplications: 180})), false)
})

test('does not select quantified statements with too few multiplications', () => {
  assert.equal(isLargeArithmeticSingleton(largeNatLemma({quantifiers: 30, multiplications: 20})), false)
})

test('does not select a multi-lemma theory as one long proof', () => {
  const source = largeNatLemma({quantifiers: 30, multiplications: 180}) +
    'lemma l1: "True"\n  by simp\n'
  assert.equal(isLargeArithmeticSingleton(source), false)
})

test('does not select a fixed-divisor statement with one divisor', () => {
  assert.equal(isLargeArithmeticSingleton(fixedDivisorContradiction.replace('(4::int) dvd x1 \\<longrightarrow>', '')),
    false)
})
