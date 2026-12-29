import {copyFileSync,existsSync,mkdirSync,readFileSync,rmSync,writeFileSync} from 'node:fs'
import {execFileSync,spawnSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'

function replay(dir,local,fixtures,expected){
  mkdirSync(dir,{recursive:true})
  const sources=[]
  for(const [name,sha] of fixtures){
    const src=execFileSync('curl',['-fsSL','--retry','3',
      'https://raw.githubusercontent.com/leanprover/lean4/v4.37.1/tests/elab/'+name+'.lean'])
    assert.equal(createHash('sha1').update('blob '+src.length+'\0').update(src).digest('hex'),sha)
    writeFileSync(dir+name+'.lean',src)
    execFileSync('lean',[dir+name+'.lean'],{stdio:'inherit'})
    sources.push(src.toString())
  }
  sources.push(readFileSync(local+'.lean','utf8'))
  writeFileSync(dir+'Input.lean',sources.join('\n'))
  rmSync(dir+'Replay.thy',{force:true})
  const log=execFileSync('lean',['--run','Bridge.lean',dir+'Input.lean',dir+'Replay.thy'],{encoding:'utf8'})
  const entries=Array.from(log.matchAll(/^l(\d+) (\S+) #\[.*\] (true|false)\r?$/gm))
  assert.deepEqual(entries.map(m=>m[2]),expected)
  entries.forEach((m,i)=>{
    assert.equal(+m[1],i)
    assert.equal(m[3],(local==='ListOps' && i!==41 || local==='WordOps' && ![23,24].includes(i) || local==='Cases' && [9,12,14].includes(i) || m[2]==='zzWord')?'false':'true')
  })
  if(local==='Rules'){
    const proofs=readFileSync(dir+'Replay.thy','utf8').split(/^lemma l\d+:/m).slice(1)
    const rules=['order_refl','add.assoc','mult.assoc','order_trans','less_trans',
      'less_le_trans','le_less_trans','order_antisym','iffD1','iffD2','less_le_trans le_less_trans',
      'refl','HOL.sym','HOL.trans','iffD1','iffD2','iffD1 HOL.trans','conjunct1 erule conjunct2','conjunct2 erule conjunct1']
    assert.equal(proofs.length,rules.length)
    proofs.forEach((proof,i)=>{
      const steps=Array.from(proof.matchAll(/apply \((e?rule) ([\w.]+)\)/g),m=>m[1]==='rule'?m[2]:'erule '+m[2])
      assert.equal(steps.filter(s=>!['allI','impI'].includes(s)).join(' '),rules[i])
    })
  }
  copyFileSync(local+'Reference.thy',dir+local+'Reference.thy')
  writeFileSync(dir+'ROOT','session Lean'+local+'Replay = HOL + theories '+local+'Reference\n')
  execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=120','-D',dir],
    {stdio:'inherit',shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
}

replay('build/rules/','Rules',[],Array.from({length:19},(_,i)=>'rule'+String(i).padStart(2,'0')))
replay('build/listops/','ListOps',[],Array.from({length:72},(_,i)=>'list'+String(i).padStart(2,'0')))
replay('build/wordops/','WordOps',[],Array.from({length:28},(_,i)=>'check'+String(i).padStart(2,'0')))
const dir='build/cases/'
replay(dir,'Cases',[
  ['269','e4cf1999df1a606586ccb80cc22d96ab5737a943'],
  ['def3','dc669dbab564e98f781d160ede3831faf7318027']
],['ex1','haveWithSubgoals','haveWithSubgoals2',...Array.from('abcdefghijkl',c=>'ZCases.'+c)])
replay('build/history/','History',[
  ['def18','905782d1481c702c419069648243f9d88d0f7f14']
],['ex1','fibTest','weightedTest'])
replay('build/indexed/','Indexed',[],['boundTest','stayStep','stepIndex','zOpen','zPair','zSized','zToggle','zzFixed','zzOpen','zzWord'])
writeFileSync(dir+'Reject.lean',[
  'axiom unverified : False', 'def dependent (m : USize) : (n : Nat) → Fin (m.toNat+n+1)','  | 0 => ⟨0, False.elim unverified⟩',
  '  | n+1 => (dependent m n).succ','theorem boundTest (m : USize) : (dependent m 2).val = 2 := rfl',''
].join('\n'))
rmSync(dir+'Reject.thy',{force:true})
const reject=spawnSync('lean',['--run','Bridge.lean',dir+'Reject.lean',dir+'Reject.thy'],{encoding:'utf8'})
assert.ok(reject.status && !existsSync(dir+'Reject.thy'))
assert.match(reject.stdout+reject.stderr,/forbidden axiom unverified/)
console.log('PASS: 4 upstream and 143 local typed cases, 11 range proofs, unverified recursive base rejected')
