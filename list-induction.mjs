import assert from 'node:assert/strict'
import {execFileSync, execSync} from 'node:child_process'
import {mkdirSync, readFileSync, writeFileSync, rmSync} from 'node:fs'

const input = (process.argv[2] ?? 'upstream') + '/tests/elab_bench/grind_list2.lean'
const names = [
  'dropLast_append_cons', 'filter_filter', 'filter_reverse',
  'foldl_append_eq_append', 'foldl_flip_append_eq_append', 'foldl_flip_cons_eq_append',
  'foldr_append_eq_append', 'foldr_cons_eq_append', 'foldr_flip_append_eq_append',
  'length_flatten', 'map_dropLast', 'map_eq_foldr', 'map_filter_eq_foldr', 'map_reverse'
]
const lines = readFileSync(input,'utf8').split('\n')
const selected = names.map(name => {
  const line = lines.findIndex(s => s.startsWith('theorem '+name+' '))
  assert.ok(line >= 0, name)
  return line + 1
})
const dir = 'build/list-induction/'
mkdirSync(dir,{recursive:true})
const theory = dir+'Replay.thy'
rmSync(theory,{force:true})
writeFileSync(dir+'lines',selected.sort((a,b)=>a-b).join(','))
const log = execFileSync('lean',['--run','Bridge.lean','--survey',input,theory,dir+'lines'],{encoding:'utf8'})
const entries = [...log.matchAll(/^l(\d+) Hidden\.(\S+) #\[.*\] false\r?$/gm)]
assert.deepEqual(entries.map(m=>m[2]),names)
const text = readFileSync(theory,'utf8')
assert.equal(text.match(/^lemma l\d+:/gm)?.length,names.length)
entries.forEach(([_,id,name],i)=>{
  assert.equal(+id,i)
  const part = text.split('lemma l'+id+':')[1].split('\nlemma ')[0]
  assert.ok(part.includes('Thm_Deps.all_oracles @{thms l'+id+'}'), name)
  assert.ok(part.includes(name.includes('fold') ? 'simp add: bridge_folds' : 'induct_tac '),name)
})
writeFileSync(dir+'ROOT','session ListInduction = HOL + theories Replay\n')
execSync('isabelle build -o quick_and_dirty=false -D '+dir,{stdio:'inherit'})
