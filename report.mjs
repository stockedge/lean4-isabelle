import {readFileSync,writeFileSync} from 'node:fs'
const root = process.argv[2]
const list = []
for(let i=0;i<4;i++){
 const src=readFileSync(root+'/survey-'+i+'/survey/results.jsonl','utf8')
 for(const line of src.trim().split('\n')){
   const {file,status,possibleDeclarations,mapping=[],theory,programs=[],missing=[],rejected=[]}=JSON.parse(line)
   const passed=status==='batch-checked'||status==='partial-checked'
   const directed=mapping.filter(x=>x.endsWith(' true')).length
   list.push({file,status,possibleDeclarations,theory,programCount:programs.length,missingLines:missing,rejectedCount:rejected.length,proofGuided:passed?directed:0,reproved:passed?mapping.length-directed:0})
 }
}
const expected=JSON.parse(readFileSync(root+'/survey-0/inventory.json','utf8')).rows.filter(x=>x.candidates.length)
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

