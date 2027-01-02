import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {resolve} from 'node:path'
import {regexCandidates} from './declaration-audit.mjs'
import {rewriteSurveyExamples} from './survey-provenance.mjs'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {sourceMarkerMatches} from './strict-proof-evidence.mjs'
import {assertStrictSourceCertificate} from './strict-source-certificate.mjs'
import {STRICT_CERTIFICATE_THEORY_NAME,STRICT_CERTIFICATE_PREAMBLE_SHA256,renderStrictCertificateTheory,
  splitStrictProofTheory,strictCertificatePreambleFromTheory} from './strict-proof-split.mjs'

const upstream=process.env.UPSTREAM_ROOT
assert.ok(upstream,'UPSTREAM_ROOT must point at the pinned Lean checkout')
const cases=[
  {file:'tests/elab/1037.lean',line:19,stem:'Official1037'},
  {file:'tests/elab/impLambdaTac.lean',line:1,stem:'OfficialImpLambdaTac'},
  {file:'tests/elab/solve_by_elim.lean',line:124,stem:'OfficialSolveByElim'},
  {file:'tests/elab/openTermTactic.lean',line:19,stem:'OfficialOpenTermTacticSuccCongrArg',kind:'theorem',name:'ex'}
]
const outDir='build/strict-official-certificate-replay'
mkdirSync(outDir,{recursive:true})
const theories=[]
const selected=[]
let sharedPreamble=null
for(const item of cases){
  const sourcePath=resolve(upstream,item.file)
  const source=readFileSync(sourcePath,'utf8')
  const candidates=regexCandidates(source).map(({line,kind})=>[line,kind])
  assert.ok(candidates.some(([line,kind])=>line===item.line&&kind===(item.kind??'example')),
    `${item.file}:${item.line} is no longer the selected ${item.kind??'example'}`)
  const transformed=rewriteSurveyExamples(source,candidates)
  const inputPath=resolve(outDir,`${item.stem}.lean`)
  const theoryPath=resolve(outDir,`${item.stem}.thy`)
  const linesPath=resolve(outDir,`${item.stem}.csv`)
  writeFileSync(inputPath,transformed)
  writeFileSync(linesPath,String(item.line))
  const log=execFileSync('lean',['--run','Bridge.lean','--survey-strict-proof-terms',inputPath,theoryPath,linesPath],
    {encoding:'utf8',env:process.env})
  writeFileSync(resolve(outDir,`${item.stem}.bridge.log`),log)
  const theory=readFileSync(theoryPath,'utf8')
  const plan=splitStrictProofTheory(theory)
  assert.ok(plan.certificatePreamble,`${item.file}:${item.line} must include the reviewed certificate preamble`)
  if(sharedPreamble===null)sharedPreamble=plan.certificatePreamble
  else assert.equal(plan.certificatePreamble,sharedPreamble,
    `${item.file}:${item.line} must use the same frozen certificate preamble`)
  const markers=parseStrictProofMarkers(theory)
  assert.equal(markers.accepted.length,1,`${item.file}:${item.line} must be accepted exactly once`)
  const accepted=markers.accepted[0]
  assert.equal(accepted.line,item.line)
  if(item.name)assert.equal(accepted.name,item.name,`${item.file}:${item.line} source name changed`)
  assert.equal(sourceMarkerMatches({marker:accepted,candidates,sourceText:source}),true,
    `${item.file}:${item.line} acceptance does not match the original upstream example`)
  const certMarkers=theory.split(/\r?\n/).filter(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT'))
  assert.equal(certMarkers.length,1,`${item.file}:${item.line} must include one checked source certificate`)
  const certificateLine=certMarkers[0]
  assert.match(certificateLine,new RegExp(`line ${item.line} lemma ${accepted.lemma} checker strict_cert_checked_${accepted.lemma}`),
    `${item.file}:${item.line} certificate must bind its exact source line and checked lemma`)
  const field=name=>{
    const match=certificateLine.match(new RegExp(` ${name} (.*?)(?= (?:type-raw-json|value-raw-json|dependency-env-raw-json|formula|proof) | \\*\\))`))
    assert.ok(match,`${item.file}:${item.line} certificate is missing ${name}`)
    return match[1]
  }
  const dependencyEnvRawJson=JSON.parse(field('dependency-env-raw-json'))
  const dependencyNames=JSON.parse(dependencyEnvRawJson).map(entry=>entry.name)
  assertStrictSourceCertificate({typeRawJson:JSON.parse(field('type-raw-json')),
    valueRawJson:JSON.parse(field('value-raw-json')),dependencyEnvRawJson,
    formula:JSON.parse(field('formula')),proof:JSON.parse(field('proof'))})
  assert.match(theory,new RegExp(`Thm_Deps\\.all_oracles @\\{thms ${accepted.lemma} strict_cert_checked_${accepted.lemma}\\}`),
    `${item.file}:${item.line} must guard source lemma and checker together`)
  if(item.stem==='OfficialOpenTermTacticSuccCongrArg'){
    assert.match(theory,/SCNatSuccCongr \(SCHyp 0\)/,
      'openTermTactic must replay the source congrArg proof through the exact Nat.succ constructor')
    assert.match(theory,/One_nat_def add_Suc_right add_0_right/,
      'x+1 source endpoints must use the pinned typed conversion witnesses')
    assert.deepEqual(dependencyNames,
      ['Nat.add','Nat.add._f','Nat.add.match_1','congrArg','id','instAddNat','rfl'],
      'openTermTactic certificate must pin the exact source dependency closure')
  }
  assert.equal(theory.split(sharedPreamble).length-1,1,
    `${item.file}:${item.line} must contain the shared preamble exactly once`)
  const withoutPreamble=theory.replace(sharedPreamble,'')
  const renamed=withoutPreamble.replace(/^theory Replay imports Main begin/m,
    `theory ${item.stem} imports ${STRICT_CERTIFICATE_THEORY_NAME} begin`)
  assert.notEqual(renamed,withoutPreamble,'generated theory header should import the shared certificate theory')
  assert.equal(renamed.slice(renamed.indexOf('\n')),withoutPreamble.slice(withoutPreamble.indexOf('\n')),
    `${item.file}:${item.line} generated body, provenance markers, and oracle guard must remain byte-for-byte unchanged`)
  assert.match(renamed,new RegExp(`Thm_Deps\\.all_oracles @\\{thms ${accepted.lemma} strict_cert_checked_${accepted.lemma}\\}`),
    `${item.file}:${item.line} imported theory must retain the combined oracle guard`)
  const renamedPath=resolve(outDir,`${item.stem}.thy`)
  writeFileSync(renamedPath,renamed)
  theories.push(item.stem)
  selected.push({file:item.file,line:item.line,name:accepted.name,lemma:accepted.lemma,
    proofTermAccepted:true,sourceTermCertificateAccepted:true,
    sourceSha256:createHash('sha256').update(source).digest('hex'),
    inputSha256:createHash('sha256').update(transformed).digest('hex'),
    theorySha256:createHash('sha256').update(renamed).digest('hex')})
}

assert.ok(sharedPreamble,'shared source certificate preamble was not captured')
const sharedTheory=renderStrictCertificateTheory(sharedPreamble)
assert.equal(strictCertificatePreambleFromTheory(sharedTheory),sharedPreamble,
  'shared source certificate theory must preserve the reviewed preamble exactly')
writeFileSync(resolve(outDir,'StrictProofCertificate.thy'),sharedTheory)
writeFileSync(resolve(outDir,'ROOT'),`session StrictOfficialSourceCertificateReplay = HOL +
  options [quick_and_dirty = false]
  theories StrictProofCertificate ${theories.join(' ')}
`)
const replayLog=execFileSync('isabelle',['build','-c','-o','threads=2','-o','quick_and_dirty=false','-o','timeout=1200','-D',outDir],
  {encoding:'utf8',timeout:1_350_000,shell:process.platform==='win32',env:{...process.env,
    _JAVA_OPTIONS:'-Xms64m -Xmx768m -XX:ActiveProcessorCount=2'}})
writeFileSync(resolve(outDir,'isabelle.log'),replayLog)
assert.match(replayLog,/Finished StrictOfficialSourceCertificateReplay\b/,
  'Isabelle did not finish the focused official source certificate session')
const report={schema:1,proofMode:'exact-proof-term-v1',upstreamCommit:execFileSync('git',['-C',upstream,'rev-parse','HEAD'],{encoding:'utf8'}).trim(),
  sourceCommit:execFileSync('git',['rev-parse','HEAD'],{encoding:'utf8'}).trim(),workflowRunId:process.env.GITHUB_RUN_ID??null,
  workflowAttempt:process.env.GITHUB_RUN_ATTEMPT??null,scope:'four pinned official examples',candidateCount:selected.length,
  exactProofTermsAccepted:selected.length,exactProofTermsIsabelleChecked:selected.length,
  sourceTermCertificatesAccepted:selected.length,sourceTermCertificatesIsabelleChecked:selected.length,
  certificateSubsetOfStrictAcceptances:true,fullInventoryCoverageClaim:false,
  sharedCertificatePreambleSha256:STRICT_CERTIFICATE_PREAMBLE_SHA256,
  sharedCertificateTheorySha256:createHash('sha256').update(sharedTheory).digest('hex'),selected}
writeFileSync(resolve(outDir,'report.json'),JSON.stringify(report,null,2)+'\n')
console.log(`PASS: ${selected.map(item=>`${item.file}:${item.line} ${item.name} ${item.lemma}`).join('; ')}; ${report.sourceTermCertificatesIsabelleChecked} source-term certificates checked; clean Isabelle replay`)
