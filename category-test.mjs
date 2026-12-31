import assert from 'node:assert/strict'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { execFileSync } from 'node:child_process'

const dir = 'build/category'
mkdirSync(dir, { recursive: true })
const source = readFileSync('CategoryRegression.lean', 'utf8')
const sourceLine = name => {
  const lines = source.split(/\r?\n/)
  const index = lines.findIndex(line => line.startsWith(`theorem ${name} `))
  assert.notEqual(index, -1, `missing fixture theorem ${name}`)
  return index + 1
}
const manifest = `${sourceLine('category_id_left')},${sourceLine('category_pair')}`
writeFileSync(`${dir}/manifest.txt`, manifest)

const bridgeLog = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryRegression.lean',
  `${dir}/Replay.thy`, `${dir}/manifest.txt`
], { encoding: 'utf8' })
assert.match(bridgeLog, new RegExp(`^SOURCE ${sourceLine('category_id_left')} category_id_left$`, 'm'))
assert.match(bridgeLog, new RegExp(`^l0 category_id_left `, 'm'))
assert.match(bridgeLog, new RegExp(`^SOURCE ${sourceLine('category_pair')} category_pair$`, 'm'))
assert.match(bridgeLog, /^REJECT .*category_pair/m, 'two distinct category dictionaries must be rejected')

const theory = readFileSync(`${dir}/Replay.thy`, 'utf8')
assert.equal((theory.match(/^lemma l\d+:/gm) ?? []).length, 1)
assert.match(theory, /bridge_category_hom0 x2 x3/,
  'typed morphisms must retain an explicit Hom X Y set')
assert.match(theory, /fst x\d+\) = x2.*fst \(snd x\d+\)\) = x3/s,
  'morphisms must retain source and target tags')
assert.match(theory, /\(snd \(snd x\d+\)\) \\<in> bridge_category_hom0 x2 x3/,
  'an empty Hom fiber must make its typed quantifier vacuous')
assert.match(theory, /bridge_category_comp0 x2 x2 x3/)
assert.match(theory, /bridge_category_id0 x2/)

writeFileSync(`${dir}/ROOT`, 'session CategoryReplay = HOL +\n  theories\n    Replay\n')
execFileSync('isabelle', [
  'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=60', '-D', dir
], { encoding: 'utf8', stdio: 'inherit', shell: process.platform === 'win32' })
console.log('category encoding: direct dictionary replay passed; multiple dictionaries rejected')
