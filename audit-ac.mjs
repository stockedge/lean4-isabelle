// Run after: node survey.mjs upstream /grind_ac_
// These fixtures include admitted laws and expected elaboration errors.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const read = path => readFileSync(path,'utf8').replaceAll('\r\n','\n')
const rows = read('build/survey/results.jsonl').trim().split('\n').map(line => JSON.parse(line))
const expected = [
  ['1',940,14,0], ['2',941,24,0], ['3',942,10,43], ['4',943,6,16],
  ['5',944,0,3], ['inv_issue',945,1,0], ['inv_issue_2',946,1,0]
]
assert.equal(rows.length,expected.length)
for (const [suffix,id,checked,rejected] of expected) {
  const file = 'tests/elab/grind_ac_'+suffix+'.lean'
  const r = rows.find(row => row.file === file)
  assert.ok(r,file)
  assert.equal(r.status,!checked?'axiom-rejected':rejected?'partial-checked':'batch-checked',file)
  assert.equal(r.sources.length,checked+rejected,file)
  assert.equal(r.possibleDeclarations,r.sources.length,file)
  assert.deepEqual(r.missing,[],file)
  assert.deepEqual(r.programs,[],file)
  assert.equal(r.rejected.length,rejected,file)
  const names = r.rejected.map(line => {
    const match = /^REJECT axiom (\S+) forbidden axiom sorryAx$/.exec(line)
    assert.ok(match,line)
    return match[1]
  })
  const proofs = r.mapping ?? []
  assert.equal(proofs.length,checked,file)
  names.push(...proofs.map(line => line.split(' ')[1]))
  assert.equal(new Set(names).size,names.length,file)
  assert.deepEqual(names.sort(),r.sources.map(([,name]) => name).sort(),file)
  if (checked) {
    assert.equal(r.theory,'Survey'+id,file)
    const path = r.theory+'.thy'
    assert.equal(read('build/survey/'+path),read('sample/'+path),file)
  }
  console.log(file,checked,'checked,',rejected,'rejected')
}
