import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const root = process.argv[2] ?? 'build'
const read = path => readFileSync(root + '/' + path, 'utf8')
const inventory = JSON.parse(read('inventory.json'))
assert.equal(inventory.summary.commit, '6be762c4573d467cf3159beda61a8e74cc269a36')
const r = JSON.parse(read('survey/results.jsonl'))
assert.equal(r.file, 'tests/elab/grind_lia_search_vars.lean')
assert.equal(r.status, 'batch-checked')
const candidates = inventory.rows.find(row => row.file === r.file).candidates
assert.equal(candidates.length, 125)
assert.deepEqual(r.sources.map(([line]) => line).sort((a,b) => a-b), candidates.map(([line]) => line))
const names = new Set(r.sources.map(([,name]) => name))
assert.equal(names.size, 125)
assert.equal(r.rejected.length, 0)
assert.deepEqual(r.parts.flatMap(part => part.map), r.mapping)
for (const part of r.parts) {
  assert.equal(part.status, 'batch-checked')
  assert.match(part.name, /^Survey\d+(P\d+[LR]*)?$/)
  const text = read('survey/' + part.name + '.thy')
  const ids = part.map.map(entry => entry.split(' ')[0])
  assert.deepEqual(Array.from(text.matchAll(/^lemma (l\d+):/gm), m => m[1]), ids)
  assert.deepEqual(Array.from(text.matchAll(/Thm_Deps\.all_oracles @\{thms (l\d+)\}/g), m => m[1]), ids)
}
for (const [i,entry] of r.mapping.entries()) {
  const [id,name] = entry.split(' ')
  assert.equal(id, 'l' + i)
  assert.ok(names.delete(name), name)
}
assert.equal(names.size, 0)
console.log('Verified source and HOL coverage for all 125 division examples')
