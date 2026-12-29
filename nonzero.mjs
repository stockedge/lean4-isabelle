import assert from 'node:assert/strict'
import {mkdirSync,readFileSync,writeFileSync,rmSync} from 'node:fs'
import {execFileSync,execSync} from 'node:child_process'

const dir = 'build/nonzero/'
mkdirSync(dir,{recursive:true})
const read = name => readFileSync((process.argv[2] ?? 'upstream')+'/tests/elab/'+name+'.lean','utf8')
const source = read('grind_fin').replace(/^example \[NeZero n\]/m,'theorem subZeroTest [NeZero n]')+
  "\nend Fin'\n"+read('grind_fin_zero').replace(/^example /m,'theorem finZeroTest ')+
  '\nopen Fin.NatCast in\n'+
  'theorem naturalWrap (n : Nat) [NeZero n] (x : Nat) : (x : Fin n).val = x % n := rfl\n'+
  'open Fin.IntCast in\n'+
  'theorem negativeWrap : ((-13 : Int) : Fin 5).val = 2 := by decide\n'
const selected = source.split('\n').flatMap((s,i) =>
  s.startsWith('theorem ') && (s.includes('NeZero') || s.includes('negativeWrap')) ? [i+1] : [])
assert.equal(selected.length,27)
writeFileSync(dir+'Input.lean',source)
writeFileSync(dir+'lines',selected.join(','))
rmSync(dir+'Replay.thy',{force:true})
const log = execFileSync('lean',['--run','Bridge.lean','--survey',dir+'Input.lean',dir+'Replay.thy',dir+'lines'],{encoding:'utf8'})
assert.doesNotMatch(log,/^REJECT/m)
const sources = [...log.matchAll(/^SOURCE (\d+) (\S+)/gm)]
assert.deepEqual(sources.map(m=>+m[1]).sort((a,b)=>a-b),selected)
const text = readFileSync(dir+'Replay.thy','utf8')
const entries = [...log.matchAll(/^l(\d+) (\S+) #\[/gm)]
assert.equal(entries.length,selected.length)
for(const [_,id,name] of entries){
  const statement = text.split('lemma l'+id+':')[1].split('\n')[0]
  if(name !== 'negativeWrap') assert.ok(statement.includes('\\<noteq> (0::nat)'), name)
  assert.ok(text.includes('Thm_Deps.all_oracles @{thms l'+id+'}'))
}
writeFileSync(dir+'ROOT','session NonzeroRegression = HOL + theories Replay\n')
execSync('isabelle build -o quick_and_dirty=false -D '+dir,{stdio:'inherit'})
