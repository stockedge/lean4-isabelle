// Run after the single-file survey, before another fixture overwrites its log.
import assert from 'node:assert/strict'
import {readFileSync, copyFileSync} from 'node:fs'

const read = path => readFileSync(path, 'utf8')
const inventory = JSON.parse(read('build/inventory.json'))
const file = 'tests/elab_bench/cbv_system_f.lean'
const candidates = inventory.rows.find(row => row.file === file).candidates
const path = 'build/survey/results.jsonl'
const result = JSON.parse(read(path))
assert.equal(result.file, file)
assert.equal(result.status, 'batch-checked')
assert.equal(candidates.length, 80)
for (const key of ['missing','rejected','programs']) assert.deepEqual(result[key], [])
assert.deepEqual(result.sources.map(([line]) => line).sort((a,b) => a-b),
  candidates.map(([line]) => line))
const names = new Map(result.sources)
assert.equal(names.size, candidates.length)
assert.equal(result.mapping.length, candidates.length)
assert.deepEqual(result.parts.flatMap(part => part.map), result.mapping)
const pending = new Set(names.values())
assert.equal(pending.size, candidates.length)
for (const part of result.parts) {
  assert.equal(part.status, 'batch-checked')
  const theory = read('build/survey/' + part.name + '.thy')
  const blocks = theory.split(/(?=^lemma l\d+:)/m).slice(1)
  assert.equal(blocks.length, part.map.length)
  for (const [i, entry] of part.map.entries()) {
    const [id, name] = entry.split(' ')
    assert.ok(pending.delete(name), name)
    assert.ok(blocks[i].startsWith('lemma ' + id + ': '), id)
    assert.ok(blocks[i].includes('Thm_Deps.all_oracles @{thms ' + id + '}'), id)
    if (name === names.get(1416)) {
      assert.ok(entry.endsWith(' true'))
      assert.equal((blocks[i].match(/have deriv\d+:/g) || []).length, 5)
    }
  }
}
assert.equal(pending.size, 0)
assert.equal(names.get(1392), 'termf_norm')
assert.equal(names.get(1358), 'termf_red_cand')
assert.equal(names.get(1416), 'SurveyExample1')
copyFileSync(path, 'build/system-f-results.jsonl')
console.log('System F: 79 statements and one typing derivation checked.')
