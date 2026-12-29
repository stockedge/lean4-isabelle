import {copyFileSync,existsSync,mkdirSync,readFileSync,rmSync,writeFileSync} from 'node:fs'
import {execFileSync,spawnSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'

const dir='build/cases/'
mkdirSync(dir,{recursive:true})
const sources=[]
for(const [name,sha] of [
  ['269','e4cf1999df1a606586ccb80cc22d96ab5737a943'],
  ['def3','dc669dbab564e98f781d160ede3831faf7318027']
]){
  const src=execFileSync('curl',['-fsSL','--retry','3',
    'https://raw.githubusercontent.com/leanprover/lean4/v4.37.1/tests/elab/'+name+'.lean'])
  assert.equal(createHash('sha1').update('blob '+src.length+'\0').update(src).digest('hex'),sha)
  writeFileSync(dir+name+'.lean',src)
  execFileSync('lean',[dir+name+'.lean'],{stdio:'inherit'})
  sources.push(src.toString())
}
sources.push(readFileSync('Cases.lean','utf8'))
writeFileSync(dir+'Input.lean',sources.join('\n'))
rmSync(dir+'Replay.thy',{force:true})
const log=execFileSync('lean',['--run','Bridge.lean',dir+'Input.lean',dir+'Replay.thy'],{encoding:'utf8'})
const expected=['ex1','haveWithSubgoals','haveWithSubgoals2',...Array.from('abcdefghi',c=>'ZCases.'+c)]
const entries=Array.from(log.matchAll(/^l(\d+) (\S+) #\[.*\] (true|false)\r?$/gm))
assert.deepEqual(entries.map(m=>m[2]),expected)
entries.forEach((m,i)=>{
  assert.equal(+m[1],i)
  assert.equal(m[3],i===9?'false':'true')
})
copyFileSync('CasesReference.thy',dir+'CasesReference.thy')
writeFileSync(dir+'ROOT','session LeanCaseReplay = HOL + theories CasesReference\n')
execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=120','-D',dir],
  {stdio:'inherit',shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
writeFileSync(dir+'Reject.lean',[
  'def fib : Nat → Nat','  | 0 => 0','  | 1 => 1','  | n+2 => fib (n+1) + fib n',
  'theorem fibTest : fib 3 = 2 := rfl',''
].join('\n'))
rmSync(dir+'Reject.thy',{force:true})
const reject=spawnSync('lean',['--run','Bridge.lean',dir+'Reject.lean',dir+'Reject.thy'],{encoding:'utf8'})
assert.ok(reject.status && !existsSync(dir+'Reject.thy'))
assert.match(reject.stdout+reject.stderr,/unsupported recursive table access/)
console.log('PASS: 3 upstream and 9 local typed cases, deeper recursive lookup rejected')
