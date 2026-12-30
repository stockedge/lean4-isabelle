export function isLargeArithmeticSingleton(source) {
  const lemmas = [...source.matchAll(/^lemma l\d+:/gm)]
  if (lemmas.length !== 1) return false
  const statement = source.slice(lemmas[0].index).split(/\n\s*by\b/, 1)[0]
  const quantifiedNats = statement.match(/\\<forall>[A-Za-z][A-Za-z0-9_']*::nat/g)?.length ?? 0
  const multiplications = statement.match(/\*/g)?.length ?? 0
  if (quantifiedNats >= 20 && multiplications >= 80) return true

  const quantifiedInts = statement.match(/\\<forall>[A-Za-z][A-Za-z0-9_']*::int/g)?.length ?? 0
  const fixedDivisors = statement.match(/\(\d+::int\)\s*dvd\s*x\d+/g)?.length ?? 0
  const constantProducts = statement.match(/\(\d+::int\)\s*\*\s*x\d+/g)?.length ?? 0
  const comparisons = statement.match(/\\(?:le|ge|<|>)/g)?.length ?? 0
  return statement.length < 10000 && statement.includes('False') && quantifiedInts >= 2 && fixedDivisors >= 2 &&
    fixedDivisors <= 8 && constantProducts >= 2 && constantProducts === multiplications && comparisons >= 3
}
