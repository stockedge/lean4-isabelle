import {readFileSync, copyFileSync, mkdirSync, rmSync, writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'

const file = 'implicitReducibilityForDSimprocs.lean'
const src = execFileSync('curl',['-fsSL','--retry','3',
  'https://raw.githubusercontent.com/leanprover/lean4/v4.37.1/tests/elab/'+file])
assert.equal(createHash('sha1').update('blob '+src.length+'\0').update(src).digest('hex'),
  '568837ec04bd5643454f11964ee635582dd7d849')
for (const [name,first,last,expected,dir,ref] of [
  ['Fin',154,183,26,'build/fins/','FinReference'],
  ['BitVec',71,128,53,'build/bv/','BVReference']
]) {
  mkdirSync(dir,{recursive:true})
  const lines = src.toString().split(/\r?\n/)
  // Retain upstream imports and reducibility settings, then the complete section.
  const section = lines.slice(first-1,last)
  assert.equal(section[0],'section '+name)
  assert.equal(section.at(-1),'end '+name)
  const input = [...lines.slice(0,62),...section].join('\n')
  writeFileSync(dir+'Original.lean',input)
  execFileSync('lean',[dir+'Original.lean'],{stdio:'inherit'})
  let count=0
  const named=input.replace(/^example\b/gm,()=> 'theorem t'+String(++count).padStart(2,'0'))
  assert.equal(count,expected)
  writeFileSync(dir+'Examples.lean',named)
  rmSync(dir+'Replay.thy',{force:true})
  const log=execFileSync('lean',['--run','Bridge.lean',dir+'Examples.lean',dir+'Replay.thy'],{encoding:'utf8'})
  const entries=[...log.matchAll(/^l(\d+) (t\d+) #\[.*\] true\r?$/gm)]
  assert.equal(entries.length,count)
  entries.forEach(([,id,name],i)=>{
    assert.equal(+id,i)
    assert.equal(name,'t'+String(i+1).padStart(2,'0'))
  })
  copyFileSync(ref+'.thy',dir+ref+'.thy')
  writeFileSync(dir+'ROOT','session Lean'+name+'Replay = HOL + theories '+ref+'\n')
  execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=100','-D',dir],
    {stdio:'inherit',shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
  console.log('PASS: all '+count+' '+name+' examples with guided scripts and reference propositions')
}

// Account for every declaration, including the eight source-level sorry holes.
// The successful section checks above overlap this run.
const full='build/simprocs/'
mkdirSync(full,{recursive:true})
writeFileSync(full+'Original.lean',src)
execFileSync('lean',[full+'Original.lean'],{stdio:'inherit'})
const cases=new Map()
const holes=new Set([287,288,289,290,367,368,369,370])
const lines=src.toString().split(/\r?\n/)
const named=lines.map((line,index)=>{
  const n=index+1
  if(line.startsWith('theorem ')) cases.set(n,line.split(' ')[1])
  if(!line.startsWith('example ')) return line
  assert.equal(/\bsorry\b/.test(line),holes.has(n))
  const name='fixture'+n
  cases.set(n,name)
  return line.replace(/^example\b/,'theorem '+name)
}).join('\n')
assert.equal(cases.size,240)
assert.equal(cases.get(385),'toLower_eq_of_not_isUpper')
writeFileSync(full+'Named.lean',named)
writeFileSync(full+'lines',[...cases.keys()].join(','))
rmSync(full+'Replay.thy',{force:true})
const report=execFileSync('lean',['--run','Bridge.lean','--survey',full+'Named.lean',full+'Replay.thy',full+'lines'],{encoding:'utf8'})
// Compiler-generated auxiliaries have no source declaration in this fixture.
// Pin the complete list separately so no extra declaration can disappear.
const auxiliary=new Set([
  'fixture117._proof_1','fixture125._proof_1','fixture95._proof_1',
  'toLower_eq_of_not_isUpper._proof_1_8',
  ...[2,3,4,5,7].map(i=>'toLower_eq_of_not_isUpper._simp_1_'+i),
  'Char.isUpper.eq_1','Char.toLower.eq_1'
])
const seen=new Set()
const expected=new Set(cases.values())
const rejected=new Set([...holes].map(n=>cases.get(n)))
let checked=0
for(const line of report.split(/\r?\n/)){
  if(!line)continue
  if(line.startsWith('UNMAPPED ')){
    assert.ok(auxiliary.delete(line.slice('UNMAPPED '.length)),line)
    continue
  }
  let match=line.match(/^SOURCE (\d+) (\S+)$/)
  if(match){
    assert.equal(cases.get(+match[1]),match[2])
    assert.ok(!seen.has(match[2]))
    seen.add(match[2])
    continue
  }
  match=line.match(/^REJECT axiom (\S+) forbidden axiom sorryAx$/)
  if(match){
    assert.ok(rejected.delete(match[1]),line)
    assert.ok(expected.delete(match[1]),line)
    continue
  }
  match=line.match(/^l(\d+) (\S+) #\[.*\] (true|false)$/)
  if(match){
    assert.equal(+match[1],checked++)
    assert.ok(expected.delete(match[2]),line)
    continue
  }
  assert.doesNotMatch(line,/^(REJECT|PROGRAM|UNMAPPED|SOURCE|l\d+ )/)
}
assert.equal(auxiliary.size,0)
assert.equal(seen.size,240)
assert.equal(rejected.size,0)
assert.equal(expected.size,0)
assert.equal(checked,232)
const ids=Array.from(readFileSync(full+'Replay.thy','utf8').matchAll(/^lemma l(\d+):/gm),m=>+m[1])
assert.deepEqual(ids,Array.from({length:checked},(_,i)=>i))
writeFileSync(full+'ROOT','session LeanSimprocs = HOL + theories Replay\n')
execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=150','-D',full],
  {stdio:'inherit',shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
console.log('PARTIAL: 232 of 240 checked in '+file+', 8 sorryAx rejections confirmed')
