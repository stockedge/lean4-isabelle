import {readFileSync,writeFileSync,mkdirSync,rmSync} from 'node:fs'
import {execFileSync,execSync} from 'node:child_process'
import assert from 'node:assert/strict'

const dir='build/slices/'
mkdirSync(dir,{recursive:true})
const input=readFileSync((process.argv[2]??'upstream')+'/tests/elab/slice.lean','utf8')
const lines=[]
const source=input.split('\n').map((line,i)=>{
  if(!line.startsWith('example '))return line
  lines.push(i+1)
  return line.replace(/^example /,'noncomputable def SurveyExample'+lines.length+' ')
}).join('\n')
assert.equal(lines.length,117)
writeFileSync(dir+'Input.lean',source)
writeFileSync(dir+'lines',lines.join(','))
rmSync(dir+'Replay.thy',{force:true})
const log=execFileSync('lean',['--run','Bridge.lean','--survey',dir+'Input.lean',dir+'Replay.thy',dir+'lines'],{encoding:'utf8'})
assert.doesNotMatch(log,/^(REJECT|PROGRAM)/m)
const entries=[...log.matchAll(/^l(\d+) SurveyExample(\d+) #\[/gm)]
assert.equal(entries.length,lines.length)
const theory=readFileSync(dir+'Replay.thy','utf8')
const blocks=theory.split(/^lemma l\d+:/m).slice(1)
assert.equal(blocks.length,lines.length)
for(const [i,line] of lines.entries()){
  assert.match(log,new RegExp('^SOURCE '+line+' SurveyExample'+(i+1)+'\\r?$','m'))
  const [,id]=entries.find(m=>+m[2]===i+1)
  assert.ok(blocks[+id].includes('Thm_Deps.all_oracles @{thms l'+id+'}'))
}
const references = new Map([
  [6, 'drop (Suc 0) (take 2 [1,2,3::nat]) = [2]'],
  [8, 'drop (Suc 0) (take (Suc 1) [1,2,3::nat]) = [2]'],
  [25,'take 1 (drop 1 [1,2,3::nat]) = [2]'],
  [26,'length (drop 1 (take 10 [1,2,3::nat])) = 2'],
  [28,'replicate (length (take 1 (replicate 2 ()))) (1::nat) = [1]'],
  [35,'drop (Suc 0) (take 2 (drop 1 [1,2,3,4,5::nat])) = [3]'],
  [83,'replicate (length (take 1 (replicate 2 ()))) (1::nat) = [1]'],
  [117,'ALL xs::nat list. drop 2 (take 3 (drop 1 (take (Suc 4) xs))) = drop 3 (take 4 xs)']
])
const checks = Array.from(references,([n,prop])=>{
  const [,id]=entries.find(m=>+m[2]===n)
  return '  val _ = check @{thm Replay.l'+id+'} @{prop "'+prop+'"}'
})
writeFileSync(dir+'SliceReference.thy',[
  'theory SliceReference imports Replay begin','ML \\<open>','local',
  '  fun check th expected = if Logic.unvarify_types_global (Thm.prop_of th) aconv expected',
  '    then () else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))',
  'in', ...checks, 'end','\\<close>','end',''
].join('\n'))
writeFileSync(dir+'ROOT','session SliceReplay = HOL + theories SliceReference\n')
execSync('isabelle build -o quick_and_dirty=false -D '+dir,{stdio:'inherit'})
