import assert from 'node:assert/strict'
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {resolve} from 'node:path'
import {regexCandidates} from './declaration-audit.mjs'
import {rewriteSurveyExamples} from './survey-provenance.mjs'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {sourceMarkerMatches} from './strict-proof-evidence.mjs'
import {assertStrictSourceCertificate} from './strict-source-certificate.mjs'
import {splitStrictProofTheory} from './strict-proof-split.mjs'

const upstream=process.env.UPSTREAM_ROOT
assert.ok(upstream,'UPSTREAM_ROOT must point at the pinned Lean checkout')
const cases=[
  {file:'tests/elab/dsimproc.lean',line:61,stem:'OfficialDsimproc61'},
  {file:'tests/elab/simproc_erase.lean',line:31,stem:'OfficialSimprocErase31'},
  {file:'tests/elab/simproc_erase.lean',line:38,stem:'OfficialSimprocErase38'},
  {file:'tests/elab/simproc_erase.lean',line:46,stem:'OfficialSimprocErase46'},
  {file:'tests/elab/simproc_builtin_erase.lean',line:1,stem:'OfficialSimprocBuiltinErase1'},
  {file:'tests/elab/simproc_builtin_erase.lean',line:8,stem:'OfficialSimprocBuiltinErase8'},
  {file:'tests/elab/qed_macro.lean',line:46,stem:'OfficialQedMacroNatSymm',requiresSymm:true},
  {file:'tests/elab/symm.lean',line:10,stem:'OfficialSymmNatSymm',requiresSymm:true},
  {file:'tests/elab/1549.lean',line:8,stem:'OriginalIffOfTrue1549',kind:'theorem',name:"iff_of_true'",
    requiresId:false,expectedDependencies:[],
    formula:'SCImp (SCAtom 0) (SCImp (SCAtom (Suc 0)) (SCAnd (SCImp (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom (Suc 0)) (SCAtom 0))))',
    proof:'SCLam (SCLam (SCAndIntro (SCLam (SCHyp (Suc 0))) (SCLam (SCHyp (Suc (Suc 0))))))'},
  {file:'tests/elab/skipAssignedInstances.lean',line:41,stem:'OriginalIffOfTrueSkipAssigned',kind:'theorem',name:"iff_of_true'",
    requiresId:false,expectedDependencies:[],
    formula:'SCImp (SCAtom 0) (SCImp (SCAtom (Suc 0)) (SCAnd (SCImp (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom (Suc 0)) (SCAtom 0))))',
    proof:'SCLam (SCLam (SCAndIntro (SCLam (SCHyp (Suc 0))) (SCLam (SCHyp (Suc (Suc 0))))))'},
  {file:'tests/elab/753.lean',line:8,stem:'OriginalTrueIffTrue753',kind:'theorem',name:'true_iff_true',
    requiresId:false,requiresTrivial:true,expectedDependencies:['trivial'],
    formula:'SCAnd (SCImp (SCTrue) (SCTrue)) (SCImp (SCTrue) (SCTrue))',
    proof:'SCAndIntro (SCLam (SCTrueIntro)) (SCLam (SCTrueIntro))'}
]
const outDir='build/strict-id-proof-certificate-replay'
mkdirSync(outDir,{recursive:true})
const theories=[]
let sharedPreamble=null
for(const item of cases){
  const sourcePath=resolve(upstream,item.file)
  const source=readFileSync(sourcePath,'utf8')
  const candidates=regexCandidates(source).map(({line,kind})=>[line,kind])
  assert.ok(candidates.some(([line,kind])=>line===item.line&&kind===(item.kind??'example')),
    `${item.file}:${item.line} is no longer the selected ${item.kind??'example'}`)
  const inputPath=resolve(outDir,`${item.stem}.lean`)
  const theoryPath=resolve(outDir,`${item.stem}.thy`)
  const linesPath=resolve(outDir,`${item.stem}.csv`)
  writeFileSync(inputPath,rewriteSurveyExamples(source,candidates))
  writeFileSync(linesPath,String(item.line))
  execFileSync('lean',['--run','Bridge.lean','--survey-strict-proof-terms',inputPath,theoryPath,linesPath],
    {encoding:'utf8',env:process.env})
  const theory=readFileSync(theoryPath,'utf8')
  const markers=parseStrictProofMarkers(theory)
  assert.equal(markers.accepted.length,1,`${item.file}:${item.line} must be accepted exactly once`)
  const accepted=markers.accepted[0]
  assert.equal(accepted.line,item.line)
  if(item.name)assert.equal(accepted.name,item.name,`${item.file}:${item.line} source name changed`)
  assert.equal(sourceMarkerMatches({marker:accepted,candidates,sourceText:source}),true,
    `${item.file}:${item.line} acceptance must match its pinned source declaration`)
  const certificateLines=theory.split(/\r?\n/).filter(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT'))
  assert.equal(certificateLines.length,1,`${item.file}:${item.line} must export one source certificate`)
  const certificateLine=certificateLines[0]
  assert.match(certificateLine,new RegExp(`line ${item.line} lemma ${accepted.lemma} checker strict_cert_checked_${accepted.lemma}`))
  const field=(name)=>{
    const match=certificateLine.match(new RegExp(` ${name} (.*?)(?= (?:type-raw-json|value-raw-json|dependency-env-raw-json|formula|proof) | \\*\\))`))
    assert.ok(match,`${item.file}:${item.line} certificate is missing ${name}`)
    return match[1]
  }
  const typeRawJson=JSON.parse(field('type-raw-json')),valueRawJson=JSON.parse(field('value-raw-json'))
  const dependencyEnvRawJson=JSON.parse(field('dependency-env-raw-json'))
  const dependencyEvidence=JSON.parse(dependencyEnvRawJson)
  const reconstructed=assertStrictSourceCertificate({typeRawJson,valueRawJson,dependencyEnvRawJson,
    formula:JSON.parse(field('formula')),proof:JSON.parse(field('proof'))})
  const dependencyNames=dependencyEvidence.map(entry=>entry.name)
  if(item.expectedDependencies)assert.deepEqual(dependencyNames,item.expectedDependencies,
    `${item.file}:${item.line} exact source certificate dependency names changed`)
  if(item.requiresId!==false)
    assert.ok(dependencyNames.includes('id'),`${item.file}:${item.line} must pin the exact id declaration`)
  if(item.requiresTrivial)
    assert.ok(dependencyNames.includes('trivial'),`${item.file}:${item.line} must pin the exact trivial declaration`)
  if(item.formula)assert.equal(reconstructed.formula,item.formula,`${item.file}:${item.line} exact Iff endpoints changed`)
  if(item.proof)assert.equal(reconstructed.proof,item.proof,`${item.file}:${item.line} exact recursive proof slots changed`)
  if(item.requiresSymm)
    assert.ok(dependencyNames.includes('Eq.symm'),`${item.file}:${item.line} must pin Eq.symm evidence`)
  assert.match(theory,new RegExp(`Thm_Deps\\.all_oracles @\\{thms ${accepted.lemma} strict_cert_checked_${accepted.lemma}\\}`))
  const plan=splitStrictProofTheory(theory)
  assert.ok(plan.certificatePreamble,`${item.file}:${item.line} must include the reviewed certificate preamble`)
  if(sharedPreamble===null){
    sharedPreamble=plan.certificatePreamble
    writeFileSync(resolve(outDir,'StrictIdProofShared.thy'),
      `theory StrictIdProofShared imports Main begin\nunbundle bit_operations_syntax\n${sharedPreamble}end\n`)
  }
  else assert.equal(plan.certificatePreamble,sharedPreamble,
    `${item.file}:${item.line} must use the same frozen certificate preamble`)
  const withoutPreamble=theory.replace(sharedPreamble,'')
  const renamed=withoutPreamble.replace(/^theory Replay imports Main begin/m,
    `theory ${item.stem} imports StrictIdProofShared begin`)
  assert.notEqual(renamed,withoutPreamble,`${item.file}:${item.line} must import the shared certificate preamble`)
  assert.equal(renamed.slice(renamed.indexOf('\n')),withoutPreamble.slice(withoutPreamble.indexOf('\n')),
    `${item.file}:${item.line} generated body, provenance markers, and oracle guard must remain byte-for-byte unchanged`)
  assert.match(renamed,new RegExp(`Thm_Deps\\.all_oracles @\\{thms ${accepted.lemma} strict_cert_checked_${accepted.lemma}\\}`))
  writeFileSync(theoryPath,renamed)
  theories.push(item.stem)
  console.log(`PASS ${item.file}:${item.line} ${accepted.lemma}: ${reconstructed.proof}`)
}

assert.ok(sharedPreamble,'shared certificate preamble was not captured')
writeFileSync(resolve(outDir,'ROOT'),`session StrictIdProofCertificateReplay = HOL +\n  options [quick_and_dirty = false]\n  theories StrictIdProofShared ${theories.join(' ')}\n`)
const replayLog=execFileSync('isabelle',['build','-c','-o','threads=2','-o','quick_and_dirty=false','-o','timeout=1200','-D',outDir],
  {encoding:'utf8',timeout:1_350_000,shell:process.platform==='win32',env:{...process.env,
    _JAVA_OPTIONS:'-Xms64m -Xmx768m -XX:ActiveProcessorCount=2'}})
writeFileSync(resolve(outDir,'isabelle.log'),replayLog)
assert.match(replayLog,/Finished StrictIdProofCertificateReplay\b/)
console.log(`PASS clean Isabelle replay for all ${cases.length} original source certificates`)
