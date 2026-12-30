import { readFileSync, writeFileSync, mkdirSync, rmSync, existsSync } from 'node:fs'
import { execFileSync, spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
const fixtures = {
  trivial_uint: ['02328ff72b22e35ebc0a96d3a7308dcf602ee0a4',30],
  sint_conversions: ['da0d7659d12728cf9a28f7f0765cd1c90599fc15',33],
  'sint-abs': ['3bde3bb03e6459c7ce590352aa41e220c4db30c6',4],
  StringLit: ['4a8db835302f5da1b6e8e48a0a9f2b001402a4f0',2,'pkg/leanchecker/LeanCheckerTests'],
  '16108': ['de8aac5406f5db0a9d175cbd1d9c59a430829b34',3],
  grind_fin_issues: ['7e84137e1f164634101a0b6d2b284670908f7f19',5],
  omega: ['25b3e90e699c1ea473d1f43f2155c141664f26f0',2],
  omega_examples: ['8e6603435eea9fac680c74d9a7359154c1879e8d',13],
  and_intros: ['27e7f469014161758f4b0034331828dff2d876cf',1],
  array_map_module: ['19a778896e568434dcb22a6a5983f9cf89151601',3],
  grind_15867: ['db0974f4e3bd238ff343fecb6fb3e7b601b05a00',5],
  grind_11539: ['9361823d0669cbb649948a914d6dc9c897da233a',2],
  impLambdaTac: ['36f875c72a424bcc0b394c1c5449bb6ea87d52a1',9]
}
mkdirSync('build',{recursive:true})
const target = 'build/Replay.thy'
rmSync(target,{force:true})
let input = readFileSync('Demo.lean','utf8')
for (const [name,[sha,count,dir='elab']] of Object.entries(fixtures)) {
  const raw = execFileSync('curl',['-fsSL','--retry','3',
    'https://raw.githubusercontent.com/leanprover/lean4/v4.37.1/tests/'+dir+'/'+name+'.lean'])
  const hash = createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex')
  if (hash !== sha) throw Error('unexpected source '+name)
  // Extract self-contained examples only after verifying the full file.
  if(name==='omega' || name==='grind_fin_issues'){
    const [start,end,suffix]=name==='omega'?[177,179,'subtypeOmega']:[16,32,'typedFin']
    const subset=raw.toString().split(/\r?\n/).slice(start,end).join('\n')
    writeFileSync('build/'+name+'-subset.lean',subset+'\n')
    execFileSync('lean',['build/'+name+'-subset.lean'],{stdio:'inherit'})
    let i=0
    const ns='zzzzzzzzzzzzzzzzzzzzz_'+suffix
    input+='\nnamespace '+ns+'\n'+subset.replace(/^example\b/gm,()=> 'theorem t'+(++i))+'\nend '+ns+'\n'
    if(i!==count)throw Error(name+' subset count mismatch')
    continue
  }
  writeFileSync('build/'+name+'.lean',raw)
  execFileSync('lean',['build/'+name+'.lean'],{stdio:'inherit'})
  if(name==='sint_conversions' || name==='trivial_uint'){
    const ns='zzzzzzzzzzzzzzzzzzzzz_' + (name==='trivial_uint'?'zzuint':'zcasts')
    let i=0
    input+='\nnamespace '+ns+'\n'+raw.toString().replace(/^example\b/gm,()=> 'theorem t'+String(++i).padStart(2,'0'))+'\nend '+ns+'\n'
    if(i!==count) throw Error(name+' example count mismatch')
    continue
  }
  if(name==='sint-abs'){
    const ns='zzzzzzzzzzzzzzzzzzzzz_zabs'
    let i=0
    input+='\nnamespace '+ns+'\n'+raw.toString().replace(/^example\b/gm,()=> 'theorem t'+(++i))+'\nend '+ns+'\n'
    if(i!==count) throw Error('signed abs example count mismatch')
    continue
  }
  if(name==='StringLit'){
    const ns='zzzzzzzzzzzzzzzzzzzzz_string'
    if((raw.toString().match(/^theorem /gm)||[]).length!==count)throw Error('theorem count mismatch')
    input+='\nnamespace '+ns+'\n'+raw.toString()+'\nend '+ns+'\n'
    continue
  }
  let n=0
  const prefix = name === 'array_map_module' ? 'zzzzzzzzzzzzzzzzzzz_' : name === 'grind_15867' ? 'zzzzzzzzzzzzzzzzz_' : name === 'grind_11539' ? 'zzzzzzzzzzzzzz_' : 'fixture_'
  input += '\n'+raw.toString().replace(/^module\r?\n/,'').replace(/^example\b/gm,()=> 'theorem '+prefix+name+'_'+(++n))+'\n'
  if(n!==count) throw Error('example count mismatch')
}
// Keep the source proposition's let expression while replaying the guided
// introduction step against its unfolded HOL form.
input += '\ntheorem letOrLeft : (let x : Nat := 1; True \\/ 0 < x) := by exact Or.inl True.intro\n'
writeFileSync('build/All.lean',input)
writeFileSync('build/Reference.thy',readFileSync('Reference.thy'))
writeFileSync('build/ROOT','session LeanReplay = HOL + theories Reference\n')
execFileSync('lean',['--run','Bridge.lean','build/All.lean',target],{stdio:'inherit'})
if ((readFileSync(target,'utf8').match(/^lemma l\d+:/gm)||[]).length!==245) throw Error('missing lemmas')
// Require guided cases to keep their introduction/elimination rules even
// if fallback automation could also establish the statement.
const generated = readFileSync(target,'utf8')
const letProof = generated.split('lemma l244:')[1]?.split('\nML ')[0]
if (!letProof?.includes('unfolding Let_def') || !letProof.includes('apply (rule disjI1)'))
  throw Error('leading let unfolding was not emitted before the guided disjunction step')
for(const [id,rule] of [[0,'rule add.commute'],[32,'erule less_imp_le'],[36,'rule Suc_not_Zero'],
                        [41,'rule exI'],[42,'erule disjE'],[43,'rule exI'],
                        [55,'rule conjI[rotated]'],[59,'rule conjI[rotated]']]){
  const body=generated.split('lemma l'+id+':')[1]?.split('\nlemma ')[0]
  if(!body?.includes('apply ('+rule+')')) throw Error('missing proof rule '+rule+' for l'+id)
}
const verify=()=>execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=100','-D','build'],
  {stdio:'inherit', shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
verify()
const original=readFileSync(target,'utf8')
const changed=original.replace('x0 < (100::nat)','x0 < (99::nat)')
if(original===changed) throw Error('mutation missed')
try {
  writeFileSync(target,changed)
  let mismatch=false
  try {
    execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=100','-D','build'],
      {shell:process.platform==='win32',stdio:'pipe',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
  } catch(e) {
    mismatch=(String(e.stdout)+String(e.stderr)).includes('statement mismatch: Replay.l6')
    if(!mismatch) throw e
  }
  if(!mismatch) throw Error('statement mutation was accepted')
} finally {writeFileSync(target,original)}
verify()
for (const [src,reason] of [
  ['theorem hole : False := by sorry','forbidden axiom'],
  ['axiom fake : False\ntheorem bad : False := fake','forbidden axiom'],
  ['theorem dep (α : Nat → Type) (x : α 0) : x = x := rfl','unsupported expression'],
  ['local instance : Add Nat := ⟨fun _ _ => 0⟩\ntheorem overrideAdd (x : Nat) : x + x = 0 := rfl','unsupported expression'],
  ['local instance : Membership Nat (List Nat) := ⟨fun _ _ => True⟩\ntheorem overrideMem : 1 ∈ ([] : List Nat) := True.intro','unsupported expression'],
  ['axiom disguised._native.native_decide.ax_1 : False\ntheorem disguised : False := disguised._native.native_decide.ax_1','forbidden axiom'],
  ['local instance : Pow (BitVec 4) Nat := ⟨fun _ _ => 0⟩\ntheorem otherPow (x : BitVec 4) : x ^ (3 : Nat) = 0 := rfl','unsupported expression HPow.hPow'],
  ['theorem alteredSize : @Std.Rco.size Nat ⟨fun _ _ => 99⟩ (1...5) = 99 := rfl','nonstandard range size'],
  ['theorem otherZero (x : Nat) (h : @NeZero Nat ⟨9⟩ x) : x ≠ 9 := h.out','unsupported expression NeZero'],
  ['theorem customZero : @List.sum Nat instAddNat ⟨9⟩ [] = 9 := rfl','unsupported expression'],
  ['theorem customPlus : @List.sum Nat ⟨fun _ _ => 4⟩ ⟨0⟩ [1] = 4 := rfl','unsupported expression'],
  [`inductive Indexed : Nat → Type where
  | leaf (n payload : Nat) : Indexed n
  | other : Indexed 0
theorem keepPayload (n : Nat) (x : Indexed n) (h : x ≍ Indexed.leaf n 0) :
    x = Indexed.leaf n 0 := eq_of_heq h`,'unsupported expression Indexed'],
  ['def foo : Nat := 0','no named theorems']
]) {
  writeFileSync('build/Reject.lean',src+'\n')
  rmSync('build/Reject.thy',{force:true})
  const result=spawnSync('lean',['--run','Bridge.lean','build/Reject.lean','build/Reject.thy'],{encoding:'utf8'})
  if (!result.status || !(result.stdout+result.stderr).includes(reason) || existsSync('build/Reject.thy'))
    throw Error('unexpected rejection result '+src+' '+result.stdout+result.stderr)
}
console.log('PASS: 112 upstream examples, 133 local lemmas, 13 rejection tests, 245 reference statements and 1 mutation')
