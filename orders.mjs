import assert from 'node:assert/strict'
import {readFileSync,writeFileSync,mkdirSync,rmSync} from 'node:fs'
import {execFileSync,execSync} from 'node:child_process'

const dir='build/orders/'
mkdirSync(dir,{recursive:true})
const inputs=[]
for(const [file,starts] of [[1,[3,7,11,15]],[3,[3,7,30,34,38]]]){
  const lines=readFileSync((process.argv[2]??'upstream')+'/tests/elab/grind_order_'+file+'.lean','utf8').split(/\r?\n/)
  for(const line of starts){
    const example=lines.slice(line-1,line+2).join('\n')
    assert.match(example,/^example .*Is\w*[Oo]rder/)
    inputs.push(example.replace(/^example/,'theorem order'+inputs.length))
  }
}
inputs.push('theorem reverseLE (a b : Nat) : @LE.le Nat ⟨fun x y => y ≤ x⟩ a b ↔ b ≤ a := Iff.rfl')
writeFileSync(dir+'Input.lean','open Lean Grind\n\n'+inputs.join('\n\n')+'\n')
rmSync(dir+'Replay.thy',{force:true})
const log=execFileSync('lean',['--run','Bridge.lean',dir+'Input.lean',dir+'Replay.thy'],{encoding:'utf8'})
assert.deepEqual([...log.matchAll(/^l\d+ (\S+) #\[/gm)].map(m=>m[1]),[...Array.from({length:9},(_,i)=>'order'+i),'reverseLE'])
const thy=readFileSync(dir+'Replay.thy','utf8')
assert.equal(thy.match(/Thm_Deps.all_oracles/g)?.length,10)
const props=thy.split(/^lemma l\d+:/gm).slice(1).map(b=>b.split('\n')[0])
assert.ok(props[9].includes('(x1 \\<le> x0) \\<longleftrightarrow> (x1 \\<le> x0)'))
for(let i=0;i<9;i++){
  assert.equal(props[i].includes('oa = ob'),i===6)
  assert.equal(props[i].includes('\\<or>'),[4,5,7,8].includes(i))
  assert.equal(props[i].includes('ordLT'),[0,1,4].includes(i))
}
writeFileSync(dir+'ROOT','session AbstractOrders = HOL + theories Replay\n')
execSync('isabelle build -o quick_and_dirty=false -o timeout=65 -D '+dir,{stdio:'inherit'})
