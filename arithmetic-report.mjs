import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'

const root=process.argv[2]
const results=[]
for(let i=0;i<4;i++){
  const base=root+'/arithmetic-'+i+'/survey/'
  const r=JSON.parse(readFileSync(base+'results.jsonl','utf8'))
  assert.equal(r.file,'tests/bench/lia_oss_verify_'+(i+1)+'.lean')
  assert.equal(r.possibleDeclarations,[476,476,476,474][i])
  assert.equal(new Set(r.sources.map(([line])=>line)).size,r.possibleDeclarations)
  assert.equal(r.sources.length,r.possibleDeclarations)
  assert.equal(r.missing.length+r.programs.length,0)
  const verified=[]
  const all=[]
  for(const part of r.parts){
    const thy=readFileSync(base+part.name+'.thy','utf8')
    const ids=Array.from(thy.matchAll(/^lemma (l\d+):/gm),m=>m[1])
    assert.deepEqual(ids,part.map.map(x=>x.split(' ')[0]))
    all.push(...part.map)
    if(part.status==='batch-checked')verified.push(...part.map)
    else assert.equal(part.status,'batch-unconfirmed')
  }
  assert.deepEqual(verified,r.mapping)
  const names=all.map(x=>x.split(' ')[1]).concat(r.rejected.map(x=>x.split(' ')[2]))
  assert.deepEqual(names.sort(),r.sources.map(([,name])=>name).sort())
  results.push({file:r.file,total:names.length,generated:all.length,verified:verified.length,
    unconfirmed:all.length-verified.length,rejected:r.rejected.length})
}
console.log(JSON.stringify(results,null,2))
if(results.some(r=>r.total!==r.verified))process.exitCode=1
