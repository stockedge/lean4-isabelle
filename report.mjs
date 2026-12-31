import {readFileSync,writeFileSync,readdirSync,existsSync} from 'node:fs'
import {basename} from 'node:path'
import assert from 'node:assert/strict'
import {surveyShardAssignments,balancedSurveyLayout,balancedSurveyShardCount} from './survey-sharding.mjs'
import {verifyRecoveryEvidence} from './survey-recovery-report.mjs'
import {assertGeneratedDatatypeClosure} from './generated-datatype-closure.mjs'
const root = process.argv[2]
const commit='6be762c4573d467cf3159beda61a8e74cc269a36'
const inventory=readFileSync(root+'/survey-0/inventory.json','utf8')
const {summary,rows}=JSON.parse(inventory)
assert.equal(summary.commit,commit)
const expected=rows.filter(x=>x.candidates.length)
const index=new Map(expected.map(({file},i)=>[file,i]))
const list=[]
const shardCount=readdirSync(root).filter(name=>/^survey-[0-9]+$/.test(name)).length
assert.ok([4,8,16,balancedSurveyShardCount].includes(shardCount),'expected four, eight, sixteen, or twenty survey artifacts')
assert.deepEqual(
 readdirSync(root).filter(name=>/^survey-[0-9]+$/.test(name)).sort((a,b)=>Number(a.slice(7))-Number(b.slice(7))),
 Array.from({length:shardCount},(_,i)=>'survey-'+i),
 'survey shard directories must be contiguous and complete'
)
const balanced=shardCount===balancedSurveyShardCount
const assignments=surveyShardAssignments(expected,shardCount,balanced?balancedSurveyLayout:'modulo')
for(let i=0;i<shardCount;i++){
 const base=root+'/survey-'+i+'/'
 assert.ok(readFileSync(base+'inventory.json','utf8')===inventory,'inconsistent inventories')
 if(balanced){
   const partition=JSON.parse(readFileSync(base+'survey/partition.json','utf8'))
   assert.deepEqual(partition,{layout:balancedSurveyLayout,shardCount,shard:i},'invalid balanced shard metadata')
 } else assert.ok(!existsSync(base+'survey/partition.json'),'legacy modulo run has unexpected partition metadata')
 const src=readFileSync(base+'survey/results.jsonl','utf8')
 const totals={}
 const shardFiles=[]
 for(const line of src.split(/\r?\n/).filter(line=>line.trim())){
   const {file,status,possibleDeclarations,mapping=[],theory,programs=[],missing=[],rejected=[],sources=[],parts,recovery,unreachable=[],unmapped=[],guardedDiagnostics=[],unresolvedDiagnostics=[]}=JSON.parse(line)
   const id=index.get(file)
   assert.notEqual(id,undefined,'unexpected input '+file)
   assert.equal(balanced?assignments.get(file):id%shardCount,i,file)
   shardFiles.push(file)
   const expectedRow=expected[id]
   const candidates=expectedRow.candidates
   assert.equal(candidates.length,possibleDeclarations,file)
   totals[status]=(totals[status]||0)+1
   const recoveryPassed=['manifest-recovery-checked','manifest-recovery-partial'].includes(status)
   const passed=['batch-checked','partial-checked','unreachable-batch-checked','unreachable-partial-checked',
     'manifest-recovery-checked','manifest-recovery-partial'].includes(status)
   const candidateRows=candidates.map(([line,kind])=>({line,kind}))
   const expectedUnreachable=expectedRow.exitLine
     ? candidateRows.filter(row=>row.line>expectedRow.exitLine).map(row=>({line:row.line,kind:row.kind,reason:'after-#exit',exitLine:expectedRow.exitLine}))
     : []
   const unreachableKey=row=>`${row.line}:${row.kind}:${row.reason}:${row.exitLine}`
   assert.deepEqual(unreachable.map(unreachableKey).sort(),expectedUnreachable.map(unreachableKey).sort(),file+' unreachable inventory')
   if(expectedRow.guardedDiagnostics)assert.deepEqual(guardedDiagnostics,expectedRow.guardedDiagnostics,file+' guarded diagnostics')
   assert.ok(unresolvedDiagnostics.every(row=>(expectedRow.guardedDiagnostics||[]).some(expected=>JSON.stringify(row)===JSON.stringify(expected))),file+' unresolved diagnostic provenance')
   assert.equal(new Set(unresolvedDiagnostics.map(row=>`${row.line}:${row.kind}`)).size,unresolvedDiagnostics.length,file+' duplicate unresolved diagnostic')
   if(status.startsWith('unreachable-'))assert.ok(unreachable.length>0,file)
   for(const row of unreachable){
     assert.equal(row.reason,'after-#exit',file)
     assert.ok(Number.isSafeInteger(row.line)&&Number.isSafeInteger(row.exitLine)&&row.line>row.exitLine,file)
     if(row.name&&status!=='exit-not-honored'){
       assert.ok(!sources.some(([,name])=>name===row.name),file+' unreachable source was translated')
       assert.ok(!mapping.some(item=>item.match(/^l\d+ (.+?) #\[/)?.[1]===row.name),file+' unreachable source was mapped')
       assert.ok(!programs.some(item=>item==='PROGRAM '+row.name),file+' unreachable source was marked a program')
       assert.ok(!rejected.some(item=>item.startsWith('REJECT ')&&item.split(/\s+/)[2]===row.name),file+' unreachable source was rejected')
       assert.ok(!unmapped.some(item=>item==='UNMAPPED '+row.name),file+' Lean parsed a post-exit source')
     }
   }
   if(passed){
     assert.equal(theory,'Survey'+id,file)
     const reachableRows=candidateRows.filter(candidate=>!unreachable.some(row=>row.line===candidate.line&&row.kind===candidate.kind))
     if(recoveryPassed){
       assert.deepEqual([...sources.map(([n])=>n),...missing,...unresolvedDiagnostics.map(row=>row.line)].sort((a,b)=>a-b),
         reachableRows.map(({line})=>line).sort((a,b)=>a-b),file)
       assert.ok(recovery,'missing recovery evidence '+file)
       const evidence=verifyRecoveryEvidence({theory,status,recovery,parts,mapping,sources,missing,unresolvedDiagnostics,rejected,programs,
         expectedLines:reachableRows.map(({line})=>line),
         readTheory:name=>{assert.equal(name,basename(name),file+' recovery theory path');return readFileSync(base+'survey/'+name+'.thy','utf8')},
         readArtifact:name=>{assert.equal(name,basename(name),file+' recovery source path');return readFileSync(base+'survey/'+name,'utf8')},
         requireOracles:process.argv.includes('--require-oracles'),
         allowLegacyRecoverySource:process.argv.includes('--allow-legacy-recovery-source')})
       const remaining=new Set(sources.map(([,name])=>name))
       const names=evidence.mapRows.map(item=>item.match(/^l\d+ (.+) #\[/)?.[1]).filter(Boolean)
       for(const item of programs)names.push(item.slice('PROGRAM '.length))
       for(const name of names)assert.ok(remaining.delete(name),file+' '+name)
       assert.equal(remaining.size,rejected.length,file)
       for(const name of remaining)assert.ok(rejected.some(x=>x.startsWith('REJECT unsupported '+name+' ')||x.startsWith('REJECT axiom '+name+' ')),file)
       if(status==='manifest-recovery-checked')assert.equal(missing.length+unresolvedDiagnostics.length+rejected.length,0,file)
       if(status==='manifest-recovery-partial')assert.ok(missing.length||unresolvedDiagnostics.length||rejected.length||
         recovery.outcomes.some(outcome=>outcome.status!=='ok')||parts.some(part=>part.status==='batch-unconfirmed'),file)
     }else assert.deepEqual([...sources.map(([n])=>n),...unresolvedDiagnostics.map(row=>row.line)].sort((a,b)=>a-b),
       reachableRows.map(({line})=>line).sort((a,b)=>a-b),file)
     if(!recoveryPassed){
     if(['batch-checked','unreachable-batch-checked'].includes(status))assert.equal(unresolvedDiagnostics.length,0,file)
     assert.equal(missing.length,0,file)
     assert.ok(mapping.length>0,file)
     const original=readFileSync(base+'survey/'+theory+'.thy','utf8')
     assertGeneratedDatatypeClosure(original,file+' '+theory)
     const blocks=original.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
     const header=blocks.shift()
     assert.ok(header.startsWith('theory '+theory+' imports '),file)
     const checked=[]
     const all=[]
     for(const part of parts){
       assert.match(part.name,new RegExp('^'+theory+'(P[0-9]+[LR]*)?$'))
       const text=readFileSync(base+'survey/'+part.name+'.thy','utf8')
       assertGeneratedDatatypeClosure(text,file+' '+part.name)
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
     const complete=all.length===checked.length&&rejected.length===0&&unresolvedDiagnostics.length===0
     assert.equal(status==='batch-checked'||status==='unreachable-batch-checked',complete,file)
     if(status==='unreachable-partial-checked')assert.ok(checked.length>0,file)
     const names=all.map((x,j)=>{
       const m=x.match(/^l(\d+) (.+) #\[.*\] (true|false)$/)
       const theoryId=blocks[j]?.match(/^lemma (l\d+):/m)?.[1]
       assert.ok(m && `l${m[1]}`===theoryId,file)
       return m[2]
     })
     assert.equal(new Set(all.map(x=>x.match(/^l(\d+) /)?.[1])).size,all.length,file+' duplicate lemma ids')
     for(const item of programs)names.push(item.slice('PROGRAM '.length))
     const remaining=new Set(sources.map(([,name])=>name))
     for(const name of names)assert.ok(remaining.delete(name),file+' '+name)
     assert.equal(remaining.size,rejected.length,file)
     for(const name of remaining)assert.ok(rejected.some(x=>x.startsWith('REJECT unsupported '+name+' ')||x.startsWith('REJECT axiom '+name+' ')),file)
     }
   }
   const directed=mapping.filter(x=>x.endsWith(' true')).length
   list.push({file,status,possibleDeclarations,theory,programCount:programs.length,missingLines:missing,unreachableCount:unreachable.length,
     expectedDiagnosticFailureCount:unresolvedDiagnostics.filter(row=>row.outcome==='expected-error').length,
     unverifiedDiagnosticCount:unresolvedDiagnostics.filter(row=>row.outcome!=='expected-error').length,
     rejectedCount:rejected.length,proofGuided:passed?directed:0,reproved:passed?mapping.length-directed:0})
 }
 assert.deepEqual(shardFiles.sort(),expected.filter((row,id)=>(balanced?assignments.get(row.file):id%shardCount)===i).map(x=>x.file).sort(),'incomplete shard '+i)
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

