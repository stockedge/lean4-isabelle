import assert from 'node:assert/strict'
import {execFileSync,execSync} from 'node:child_process'
import {mkdirSync,readFileSync,writeFileSync,rmSync} from 'node:fs'

const dir = 'build/products/'
mkdirSync(dir,{recursive:true})
const read = name => readFileSync((process.argv[2] ?? 'upstream')+'/tests/elab/'+name+'.lean','utf8')
const src = [read('grind_prod'), read('grind_16168'),
  'theorem mapPair (p : Nat × Bool) : Prod.map Nat.succ Bool.not p = (p.1.succ, !p.2) := rfl',
  'theorem callPair (p : (Nat → Nat) × Bool) : p.1 2 = (match p with | (f,_) => f 2) := rfl',
  'theorem mapPairs (f : α → γ) (g : β → δ) : List.map (Prod.map f g) [] = [] := rfl',
  ''
].join('\n')
const lines = src.split('\n').flatMap((s,i)=>s.startsWith('theorem ') ? [i+1] : [])
assert.equal(lines.length,11)
writeFileSync(dir+'Input.lean',src)
writeFileSync(dir+'lines',lines.join(','))
rmSync(dir+'Replay.thy',{force:true})
const log = execFileSync('lean',['--run','Bridge.lean','--survey',dir+'Input.lean',dir+'Replay.thy',dir+'lines'],{encoding:'utf8'})
const entries = [...log.matchAll(/^l(\d+) _private\.ReplayInput\.0\.(\S+) #\[.*\] (true|false)\r?$/gm)]
assert.deepEqual(entries.map(m=>m[2]),['callPair','fst_swap','mapPair','mapPairs','snd_swap','swap_swap','t₁','t₂','t₃','t₄','t₅'])
const text = readFileSync(dir+'Replay.thy','utf8')
entries.forEach(([_,id,name,guided],i)=>{
  assert.equal(+id,i)
  assert.equal(guided==='true', name.endsWith('Pair') || name==='mapPairs')
  assert.ok(text.includes('Thm_Deps.all_oracles @{thms l'+id+'}'))
})
writeFileSync(dir+'ROOT','session ProductTest = HOL + theories Replay\n')
execSync('isabelle build -o quick_and_dirty=false -D '+dir,{stdio:'inherit'})
