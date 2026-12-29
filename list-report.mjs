import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'

function audit(root){
  const read=path=>readFileSync(root+'/lists-0/'+path,'utf8')
  const inv=JSON.parse(read('inventory.json'))
  assert.equal(inv.summary.commit,'6be762c4573d467cf3159beda61a8e74cc269a36')
  const r=JSON.parse(read('survey/results.jsonl'))
  assert.equal(r.file,'tests/elab_bench/grind_list2.lean')
  const candidates=inv.rows.find(x=>x.file===r.file).candidates
  assert.equal(candidates.length,366)
  assert.equal(r.missing.length+r.programs.length,0)
  const byName=new Map(r.sources.map(([line,name])=>[name,{line,name}]))
  const rows=[...byName.values()].sort((a,b)=>a.line-b.line)
  assert.deepEqual(rows.map(x=>x.line),candidates.map(([line])=>line))
  function mark(name,status,theory){
    const row=byName.get(name)
    assert.ok(row && !row.status,name)
    Object.assign(row,{status,theory})
  }
  for(const rejection of r.rejected){
    const [,reason,name]=rejection.match(/^REJECT (unsupported|axiom) (\S+) /)
    mark(name,reason)
  }
  const blocks=read('survey/'+r.theory+'.thy').replace(/\nend\s*$/,'\n').split(/(?=^lemma l\d+:)/m)
  const header=blocks.shift()
  assert.equal(blocks.length,r.parts.length)
  const checked=[]
  for(const [i,part] of r.parts.entries()){
    assert.equal(part.name,r.theory+'P'+i)
    assert.equal(part.map.length,1)
    const [id,name]=part.map[0].split(' ')
    assert.equal(id,'l'+i)
    assert.ok(blocks[i].startsWith('lemma '+id+':'))
    assert.ok(blocks[i].trimEnd().endsWith('\nML \\<open>if null (Thm_Deps.all_oracles @{thms '+id+'}) then () else error "oracle dependency: '+id+'"\\<close>'))
    const pre=header.replace('theory '+r.theory+' ','theory '+part.name+' ')
    assert.equal(read('survey/'+part.name+'.thy'),pre+blocks[i]+'end\n')
    if(part.status==='batch-checked') checked.push(...part.map)
    else assert.equal(part.status,'batch-unconfirmed')
    mark(name,part.status,part.name)
  }
  assert.deepEqual(checked,r.mapping)
  assert.ok(rows.every(x=>x.status))
  return rows
}
const rows=audit(process.argv[2])
if(process.argv[3]){
  const previous=audit(process.argv[3])
  for(const [i,row] of rows.entries()){
    assert.equal(row.name,previous[i].name)
    row.previous=previous[i].status
  }
  console.log('Lost checks:',rows.filter(x=>x.previous==='batch-checked' && x.status!=='batch-checked').map(x=>x.name))
}
const counts={}
for(const row of rows) counts[row.status]=(counts[row.status]||0)+1
console.log(counts)
writeFileSync('list-coverage.json',JSON.stringify({counts,rows},null,2)+'\n')
if(counts['batch-checked']!==rows.length) process.exitCode=1
