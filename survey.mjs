// Exploratory file-level coverage. Run only in an isolated disposable checkout.
// Lean tests may execute arbitrary code. Do not run against pull requests.
import {readFileSync,writeFileSync,mkdirSync,appendFileSync,rmSync,existsSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {resolve} from 'node:path'
const root = process.argv[2]
const {rows} = JSON.parse(readFileSync('build/inventory.json','utf8'))
const candidates=rows.filter(r=>r.candidates.length)
const base=resolve('build/survey')
mkdirSync(base,{recursive:true})
const bridge=resolve('Bridge.lean')
const resultPath=base+'/results.jsonl'
writeFileSync(resultPath,'')
const counts={}
const report=(entry,status,extra={})=>{
  counts[status]=(counts[status]||0)+1
  appendFileSync(resultPath,JSON.stringify({file:entry.file,status,possibleDeclarations:entry.candidates.length,...extra})+'\n')
}
const scripts=[]
for (const [i,r] of candidates.entries()){
  if(process.env.SHARD && (i%4)!==Number(process.env.SHARD)) continue
  if(process.argv[3] && !r.file.includes(process.argv[3])) continue
  if(i%100===0) console.log(i,candidates.length,counts)
  const raw=readFileSync(resolve(root,r.file),'utf8')
  if (r.file.startsWith('tests/elab_fail/')) {report(r,'negative-suite');continue}
  const input=base+'/Input.lean'
  const output=base+'/Replay.thy'
  rmSync(output,{force:true})
  // Conservative naming pass. If a fixture cannot be elaborated in isolation
  // with these names, no theorem from it gets credit.
  let n=0
  writeFileSync(input,raw.replace(/^([ \t]*)example\b/gm,(_,ws)=>ws+'theorem SurveyExample'+(++n)))
  const p=spawnSync('lean',['--run',bridge,input,output],{cwd:base,timeout:45000,maxBuffer:4000000,encoding:'utf8'})
  const log=(p.stdout||'')+'\n'+(p.stderr||'')
  if(p.status!==0 || !existsSync(output)){
    const status=p.error?'resource-error':log.includes('forbidden axiom')?'axiom-rejected':
      log.includes('unsupported')?'unsupported':log.includes('no named theorems')?'no-theorems':'frontend-or-driver-error'
    report(r,status,{detail:log.slice(-350)})
    continue
  }
  const thy=readFileSync(output,'utf8')
  const statements=thy.match(/^lemma l\d+:/gm)||[]
  const map=log.split(/\r?\n/).filter(s=>/^l\d+ .* (true|false)$/.test(s))
  if(statements.length!==r.candidates.length || statements.length!==map.length){
    report(r,'count-mismatch',{emitted:statements.length});continue
  }
  const name='Survey'+i
  writeFileSync(base+'/'+name+'.thy',thy.replace(/^theory Replay /,'theory '+name+' '))
  scripts.push({r,name,map})
}
for(let j=0;j<scripts.length;j+=20){
  const group=scripts.slice(j,j+20)
  writeFileSync(base+'/ROOT','session LeanSurvey = HOL +\n  theories\n'+group.map(s=>'    '+s.name).join('\n')+'\n')
  const p=spawnSync('isabelle',['build','-o','threads=2','-o','quick_and_dirty=false','-o','timeout=90','-D','build/survey'],
    {shell:process.platform==='win32',encoding:'utf8',maxBuffer:16000000,timeout:720000,
     env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx768m -XX:ActiveProcessorCount=2'}})
  writeFileSync(base+'/session'+j+'.log',(p.stdout||'')+'\n'+(p.stderr||''))
  for(const s of group) report(s.r,p.status===0?'batch-checked':'batch-unconfirmed',{theory:s.name,mapping:s.map})
}
console.log(counts)
writeFileSync(base+'/summary.json',JSON.stringify(counts,null,2))
if(!scripts.length || Object.keys(counts).some(k=>k!=='batch-checked')) process.exitCode=1
