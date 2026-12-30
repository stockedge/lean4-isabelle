import {readFileSync,writeFileSync,readdirSync} from 'node:fs'
import assert from 'node:assert/strict'
const root = process.argv[2]
const commit='6be762c4573d467cf3159beda61a8e74cc269a36'
const inventory=readFileSync(root+'/survey-0/inventory.json','utf8')
const {summary,rows}=JSON.parse(inventory)
assert.equal(summary.commit,commit)
const expected=rows.filter(x=>x.candidates.length)
const index=new Map(expected.map(({file},i)=>[file,i]))
const list=[]
const shardCount=readdirSync(root).filter(name=>/^survey-[0-9]+$/.test(name)).length
assert.ok([4,8,16].includes(shardCount),'expected four, eight, or sixteen survey artifacts')
assert.deepEqual(
 readdirSync(root).filter(name=>/^survey-[0-9]+$/.test(name)).sort((a,b)=>Number(a.slice(7))-Number(b.slice(7))),
 Array.from({length:shardCount},(_,i)=>'survey-'+i),
 'survey shard directories must be contiguous and complete'
)
for(let i=0;i<shardCount;i++){
 const base=root+'/survey-'+i+'/'
 assert.ok(readFileSync(base+'inventory.json','utf8')===inventory,'inconsistent inventories')
 const src=readFileSync(base+'survey/results.jsonl','utf8')
 const totals={}
 const shardFiles=[]
 for(const line of src.split(/\r?\n/).filter(line=>line.trim())){
   const {file,status,possibleDeclarations,mapping=[],theory,programs=[],missing=[],rejected=[],sources=[],parts}=JSON.parse(line)
   const id=index.get(file)
   assert.notEqual(id,undefined,'unexpected input '+file)
   assert.equal(id%shardCount,i,file)
   shardFiles.push(file)
   const candidates=expected[id].candidates
   assert.equal(candidates.length,possibleDeclarations,file)
   totals[status]=(totals[status]||0)+1
   const passed=status==='batch-checked'||status==='partial-checked'
   if(passed){
     assert.equal(theory,'Survey'+id,file)
     assert.deepEqual(sources.map(([n])=>n).sort((a,b)=>a-b),candidates.map(([n])=>n),file)
     assert.equal(missing.length,0,file)
     assert.ok(mapping.length>0,file)
     const original=readFileSync(base+'survey/'+theory+'.thy','utf8')
     const blocks=original.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
     const header=blocks.shift()
     assert.ok(header.startsWith('theory '+theory+' imports '),file)
     const checked=[]
     const all=[]
     for(const part of parts){
       assert.match(part.name,new RegExp('^'+theory+'(P[0-9]+[LR]*)?$'))
       const text=readFileSync(base+'survey/'+part.name+'.thy','utf8')
       assert.ok(text.startsWith('theory '+part.name+' imports '),part.name)
       const ids=Array.from(text.matchAll(/^lemma (l\d+):/gm),m=>m[1])
       assert.deepEqual(ids,part.map.map(x=>x.split(' ')[0]),part.name)
       // Check the actual statements, proof scripts and auxiliary lemmas, not
       // only identifiers. The partitioner may change just the theory name.
       const segment=blocks.slice(all.length,all.length+ids.length)
       const prefix=header.replace('theory '+theory+' ','theory '+part.name+' ')
       assert.ok(text===prefix+segment.join('')+'end\n','changed theory contents: '+part.name)
       if(process.argv.includes('--require-oracles')){
         for(const [i,block] of segment.entries()){
           const ranges=Array.from(block.matchAll(/^lemma (range_\d+_\d+):/gm),m=>m[1])
           const names=[ids[i],...ranges].join(' ')
           const audit='ML \\<open>if null (Thm_Deps.all_oracles @{thms '+names+'}) then () else error "oracle dependency: '+ids[i]+'"\\<close>'
           assert.ok(block.trimEnd().endsWith('\n'+audit),'missing dependency check: '+part.name+' '+ids[i])
         }
       }
       all.push(...part.map)
       if(part.status==='batch-checked')checked.push(...part.map)
       else assert.equal(part.status,'batch-unconfirmed')
     }
     assert.equal(all.length,blocks.length,file)
     assert.deepEqual(mapping,checked,file)
     assert.equal(status==='batch-checked',all.length===checked.length && rejected.length===0,file)
     const names=all.map((x,j)=>{
       const m=x.match(/^l(\d+) (.+) #\[.*\] (true|false)$/)
       assert.ok(m && Number(m[1])===j,file)
       return m[2]
     })
     for(const item of programs)names.push(item.slice('PROGRAM '.length))
     const remaining=new Set(sources.map(([,name])=>name))
     for(const name of names)assert.ok(remaining.delete(name),file+' '+name)
     assert.equal(remaining.size,rejected.length,file)
     for(const name of remaining)assert.ok(rejected.some(x=>x.startsWith('REJECT unsupported '+name+' ')||x.startsWith('REJECT axiom '+name+' ')),file)
   }
   const directed=mapping.filter(x=>x.endsWith(' true')).length
   list.push({file,status,possibleDeclarations,theory,programCount:programs.length,missingLines:missing,rejectedCount:rejected.length,proofGuided:passed?directed:0,reproved:passed?mapping.length-directed:0})
 }
 assert.deepEqual(shardFiles.sort(),expected.filter((_,id)=>id%shardCount===i).map(x=>x.file).sort(),'incomplete shard '+i)
 assert.deepEqual(totals,JSON.parse(readFileSync(base+'survey/summary.json','utf8')))
}
const files=new Set(list.map(x=>x.file))
if(files.size!==list.length || files.size!==expected.length || expected.some(x=>!files.has(x.file))) throw Error('incomplete or duplicated input')
list.sort((a,b)=>a.file.localeCompare(b.file,'en'))
const counts={}
let guided=0, reproved=0
for(const r of list){
 counts[r.status]=(counts[r.status]||0)+1
 guided+=r.proofGuided
 reproved+=r.reproved
}
console.log(counts,{guided,reproved})
writeFileSync('coverage.json',JSON.stringify({commit:'6be762c4573d467cf3159beda61a8e74cc269a36',counts,guided,reproved,files:list},null,2)+'\n')

