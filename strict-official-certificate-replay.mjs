import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {resolve} from 'node:path'
import {regexCandidates} from './declaration-audit.mjs'
import {rewriteSurveyExamples} from './survey-provenance.mjs'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {sourceMarkerMatches} from './strict-proof-evidence.mjs'
import {splitStrictProofTheory} from './strict-proof-split.mjs'

const upstream=process.env.UPSTREAM_ROOT
assert.ok(upstream,'UPSTREAM_ROOT must point at the pinned Lean checkout')
const cases=[
  {file:'tests/elab/1037.lean',line:19,stem:'Official1037'},
  {file:'tests/elab/impLambdaTac.lean',line:1,stem:'OfficialImpLambdaTac'},
  {file:'tests/elab/solve_by_elim.lean',line:124,stem:'OfficialSolveByElim'},
  {file:'tests/elab/openTermTactic.lean',line:19,stem:'OfficialOpenTermTacticSuccCongrArg'}
]
const outDir='build/strict-official-certificate-replay'
mkdirSync(outDir,{recursive:true})
const theories=[]
const selected=[]
for(const item of cases){
  const sourcePath=resolve(upstream,item.file)
  const source=readFileSync(sourcePath,'utf8')
  const candidates=regexCandidates(source).map(({line,kind})=>[line,kind])
  assert.ok(candidates.some(([line,kind])=>line===item.line&&kind==='example'),
    `${item.file}:${item.line} is no longer the selected example`)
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
  splitStrictProofTheory(theory)
  const markers=parseStrictProofMarkers(theory)
  assert.equal(markers.accepted.length,1,`${item.file}:${item.line} must be accepted exactly once`)
  const accepted=markers.accepted[0]
  assert.equal(accepted.line,item.line)
  assert.equal(sourceMarkerMatches({marker:accepted,candidates,sourceText:source}),true,
    `${item.file}:${item.line} acceptance does not match the original upstream example`)
  const certMarkers=theory.split(/\r?\n/).filter(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT'))
  assert.equal(certMarkers.length,1,`${item.file}:${item.line} must include one checked source certificate`)
  assert.match(theory,new RegExp(`Thm_Deps\\.all_oracles @\\{thms ${accepted.lemma} strict_cert_checked_${accepted.lemma}\\}`),
    `${item.file}:${item.line} must guard source lemma and checker together`)
  if(item.stem==='OfficialOpenTermTacticSuccCongrArg'){
    assert.match(theory,/SCNatSuccCongr \(SCHyp 0\)/,
      'openTermTactic must replay the source congrArg proof through the exact Nat.succ constructor')
    assert.match(theory,/One_nat_def add_Suc_right add_0_right/,
      'x+1 source endpoints must use the pinned typed conversion witnesses')
    const dependencyMarker=theory.split(/\r?\n/).find(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT'))
    assert.ok(dependencyMarker?.includes('"congrArg"'),
      'openTermTactic certificate must pin the exact congrArg declaration evidence')
  }
  const renamed=theory.replace(/^theory Replay /m,`theory ${item.stem} `)
  assert.notEqual(renamed,theory,'generated theory header should be renamed for the combined session')
  const renamedPath=resolve(outDir,`${item.stem}.thy`)
  writeFileSync(renamedPath,renamed)
  theories.push(item.stem)
  selected.push({file:item.file,line:item.line,name:accepted.name,lemma:accepted.lemma,
    proofTermAccepted:true,sourceTermCertificateAccepted:true,
    theorySha256:createHash('sha256').update(renamed).digest('hex')})
}

writeFileSync(resolve(outDir,'ROOT'),`session StrictOfficialSourceCertificateReplay = HOL +
  options [quick_and_dirty = false]
  theories ${theories.join(' ')}
`)
const replayLog=execFileSync('isabelle',['build','-c','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=480','-D',outDir],
  {encoding:'utf8',timeout:540_000,shell:process.platform==='win32',env:{...process.env,
    _JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
writeFileSync(resolve(outDir,'isabelle.log'),replayLog)
assert.match(replayLog,/Finished StrictOfficialSourceCertificateReplay\b/,
  'Isabelle did not finish the focused official source certificate session')
const report={schema:1,proofMode:'exact-proof-term-v1',upstreamCommit:execFileSync('git',['-C',upstream,'rev-parse','HEAD'],{encoding:'utf8'}).trim(),
  sourceCommit:execFileSync('git',['rev-parse','HEAD'],{encoding:'utf8'}).trim(),workflowRunId:process.env.GITHUB_RUN_ID??null,
  workflowAttempt:process.env.GITHUB_RUN_ATTEMPT??null,scope:'four pinned official examples',candidateCount:selected.length,
  exactProofTermsAccepted:selected.length,exactProofTermsIsabelleChecked:selected.length,
  sourceTermCertificatesAccepted:selected.length,sourceTermCertificatesIsabelleChecked:selected.length,
  certificateSubsetOfStrictAcceptances:true,fullInventoryCoverageClaim:false,selected}
writeFileSync(resolve(outDir,'report.json'),JSON.stringify(report,null,2)+'\n')
console.log(`PASS: ${selected.map(item=>`${item.file}:${item.line} ${item.name} ${item.lemma}`).join('; ')}; ${report.sourceTermCertificatesIsabelleChecked} source-term certificates checked; clean Isabelle replay`)
