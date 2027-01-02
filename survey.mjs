// Exploratory file-level coverage. Run only in an isolated disposable checkout.
// Lean tests may execute arbitrary code. Do not run against pull requests.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync,mkdirSync,appendFileSync,rmSync,existsSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {spawnSync} from 'node:child_process'
import {delimiter,resolve} from 'node:path'
import {readFixtureBytes,readPinnedFixturesBytes} from './fixture.mjs'
import {rejectedFalse} from './negative.mjs'
import {usesVerifLakeProject,verifBuildCommand,verifBuildFailure as getVerifBuildFailure,surveyInvocation} from './verif-survey.mjs'
import {surveyFailureStatus} from './survey-status.mjs'
import {explicitNoTheoremCoverage,inheritedManifestPartMetadata,manifestRecoveryAccounting,manifestRecoveryLimits,manifestSourceAccounting,recoverTimedOutManifest} from './survey-manifest-recovery.mjs'
import {adaptSurveyBatchWidth,retryBatchEnd,surveyBatchCompleted} from './survey-batch.mjs'
import {surveyHolTimeout} from './survey-hol-timeout.mjs'
import {hasLiteralStringPosGetCandidate} from './literal-string-pos-timeout.mjs'
import {exitPosition} from './parser-inventory.mjs'
import {surveyShardAssignments,balancedSurveyLayout,balancedSurveyShardCount} from './survey-sharding.mjs'
import {isLargeArithmeticSingleton} from './survey-large-arithmetic.mjs'
import {sourceMarkerMatches} from './strict-proof-evidence.mjs'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {inspectInstalledLeanPrelude} from './strict-lean-source-provenance.mjs'
import {splitStrictProofTheory,renderStrictProofPart,renderStrictCertificateTheory,
  strictCertificatePreambleFromTheory,STRICT_CERTIFICATE_THEORY_NAME,
  STRICT_CERTIFICATE_PREAMBLE_SHA256} from './strict-proof-split.mjs'
import {inspectOfficialElabCheckout,isTrustedOfficialElabFile} from './official-elab.mjs'
import {removeGeneratedSurveyLemmas, rewriteSurveyExamples, separateGeneratedExtIff,
  guardedDiagnosticCases, surveyMapDeclarationName} from './survey-provenance.mjs'
const root = process.argv[2]
const officialElabCheckout = inspectOfficialElabCheckout(root)
const strictProofTerms=process.env.STRICT_PROOF_TERMS==='1'
const leanSourceProvenance=strictProofTerms?inspectInstalledLeanPrelude():null
const inventoryBytes=readFileSync('build/inventory.json')
const inventory=JSON.parse(inventoryBytes.toString('utf8'))
const {rows}=inventory
const candidates=rows.filter(r=>r.candidates.length)
const strictFiles=(process.env.STRICT_PROOF_FILES||'').split(/\r?\n/).map(x=>x.trim()).filter(Boolean)
if(new Set(strictFiles).size!==strictFiles.length)throw Error('duplicate strict proof-term file filter')
const base=resolve(strictProofTerms?'build/proof-term-survey/survey':'build/survey')
mkdirSync(base,{recursive:true})
const certificateSupportDir=resolve(base,'certificate-support')
const certificateSupportPath=resolve(certificateSupportDir,`${STRICT_CERTIFICATE_THEORY_NAME}.thy`)
const certificateSupportRootPath=resolve(certificateSupportDir,'ROOT')
if(strictProofTerms){
  rmSync(resolve(base,`${STRICT_CERTIFICATE_THEORY_NAME}.thy`),{force:true})
  rmSync(certificateSupportPath,{force:true})
  rmSync(certificateSupportRootPath,{force:true})
}
const splitSurveyTheory=sourceTheory=>splitStrictProofTheory(sourceTheory,{
  sharedCertificatePreamble:existsSync(certificateSupportPath)
    ?strictCertificatePreambleFromTheory(readFileSync(certificateSupportPath,'utf8')):undefined})
const sourceInputManifest=base+'/source-input-provenance.jsonl'
if(strictProofTerms)writeFileSync(sourceInputManifest,'')
const bridgeBytes=readFileSync('Bridge.lean')
const shardCount=Number(process.env.SHARD_COUNT ?? 4)
const shard=process.env.SHARD === undefined ? null : Number(process.env.SHARD)
const shardLayout=process.env.SHARD_LAYOUT??'modulo'
const runMetadata={schema:1,upstreamCommit:inventory.summary.commit,
  sourceCommit:process.env.GITHUB_SHA??null,workflowRunId:process.env.GITHUB_RUN_ID??null,
  workflowAttempt:process.env.GITHUB_RUN_ATTEMPT??null,
  inventorySha256:createHash('sha256').update(inventoryBytes).digest('hex'),
  bridgeSha256:createHash('sha256').update(bridgeBytes).digest('hex'),shard,shardCount,shardLayout,
  ...(strictProofTerms?{proofMode:'exact-proof-term-v1',sourceProvenanceSchema:'strict-source-input-v1',
    sourceProvenanceManifest:'source-input-provenance.jsonl',focusedFiles:strictFiles,
    leanSourceProvenance,certificateSupport:null}:{})}
writeFileSync(base+'/run-metadata.json',JSON.stringify(runMetadata,null,2)+'\n')
// Keep one frontend process per fixture. Only the translator is shared.
// A full survey always rebuilds it from this checkout before processing inputs.
let bridge=resolve('Bridge.lean')
let leanEnv=process.env
if(!process.argv[3] || process.env.PRECOMPILE_BRIDGE==='1'){
  const dir=resolve('build/driver')
  mkdirSync(dir,{recursive:true})
  const modulePath=resolve(dir,'Bridge.olean')
  const build=spawnSync('lean',['-o',modulePath,bridge],{stdio:'inherit'})
  if(build.error)throw build.error
  if(build.status!==0)throw Error('failed to compile the Lean bridge')
  bridge=resolve(dir,'Launch.lean')
  writeFileSync(bridge,'import Bridge\n')
  leanEnv={...process.env,LEAN_PATH:[dir,process.env.LEAN_PATH].filter(Boolean).join(delimiter)}
}
const resultPath=base+'/results.jsonl'
writeFileSync(resultPath,'')
const sessionEvidencePath=base+'/session-evidence.jsonl'
writeFileSync(sessionEvidencePath,'')
const counts={}
const report=(entry,status,extra={})=>{
  counts[status]=(counts[status]||0)+1
  appendFileSync(resultPath,JSON.stringify({file:entry.file,status,possibleDeclarations:entry.candidates.length,rejected:entry.rejected,programs:entry.programs,sources:entry.sources,generated:entry.generated||[],guardedDiagnostics:entry.diagnosticCases||[],unresolvedDiagnostics:entry.unresolvedDiagnostics||[],unreachable:entry.unreachable||[],unmapped:entry.unmapped,missing:entry.missing,...(entry.officialElab ? {officialElab:entry.officialElab} : {}),...(entry.proofTermEvidence?{proofTermEvidence:entry.proofTermEvidence}:{}),...extra})+'\n')
}
const strictProofMarkerRows=parseStrictProofMarkers
function bindStrictProofMarkers({markers,candidates,sourceCandidates=candidates,sourceText,sourceTheory}){
  const issues=[]
  const splitPlan=splitStrictProofTheory(sourceTheory)
  const bodyById=splitPlan.lemmaBlocks
  const accepted=[],seenNames=new Set(),seenIds=new Set(),seenLines=new Set()
  for(const marker of markers.accepted){
    const body=bodyById.get(marker.lemma)
    if(!candidates.some(([line])=>line===marker.line)||
       !sourceMarkerMatches({marker,candidates:sourceCandidates,sourceText})||!body){
      issues.push(`unbound accept line ${marker.line} ${marker.name} ${marker.lemma}`)
      continue
    }
    const markerText=`(* PROOF_TERM_ACCEPT ${JSON.stringify(marker.name)} ${marker.lemma} line ${marker.line} *)`
    if(body.split(/\r?\n/)[1]?.trim()!==markerText)
      issues.push(`accept marker is not adjacent to ${marker.lemma}`)
    if(seenNames.has(marker.name)||seenIds.has(marker.lemma)||seenLines.has(marker.line))
      issues.push(`duplicate accept ${marker.name} ${marker.lemma}`)
    seenNames.add(marker.name);seenIds.add(marker.lemma);seenLines.add(marker.line)
    accepted.push({line:marker.line,name:marker.name,lemma:marker.lemma,
      bodySha256:createHash('sha256').update(body).digest('hex')})
  }
  const rejected=[],seenRejects=new Set()
  for(const marker of markers.rejected){
    if(!candidates.some(([line])=>line===marker.line)||
       !sourceMarkerMatches({marker,candidates:sourceCandidates,sourceText})||seenNames.has(marker.name)||
       seenRejects.has(marker.line)||seenLines.has(marker.line)){
      issues.push(`unbound reject ${marker.name}`)
      continue
    }
    seenRejects.add(marker.line)
    rejected.push({...marker})
  }
  const sourceTypes=[],seenSourceTypes=new Set()
  for(const marker of markers.sourceTypes||[]){
    const key=`${marker.name}\0${marker.line}`
    if(!candidates.some(([line])=>line===marker.line)||
       !sourceMarkerMatches({marker,candidates:sourceCandidates,sourceText})||
       !markers.rejected.some(rejection=>rejection.name===marker.name&&rejection.line===marker.line)||
       seenSourceTypes.has(key)){
      issues.push(`unbound source declaration type ${marker.name} line ${marker.line}`)
      continue
    }
    seenSourceTypes.add(key)
    sourceTypes.push({...marker})
  }
  const markedLines=new Set([...seenLines,...seenRejects])
  const unmarked=candidates.filter(([line])=>!markedLines.has(line)).map(([line,kind])=>({line,kind}))
  const acceptedByKey=new Set(accepted.map(marker=>`${marker.name}\0${marker.line}\0${marker.lemma}`))
  const sourceTermCertificates=[]
  for(const certificate of splitPlan.certificates){
    const key=`${certificate.name}\0${certificate.line}\0${certificate.lemma}`
    if(!acceptedByKey.has(key)||!sourceMarkerMatches({marker:certificate,candidates:sourceCandidates,sourceText})){
      issues.push(`unbound source-term certificate line ${certificate.line} ${certificate.name} ${certificate.lemma}`)
      continue
    }
    sourceTermCertificates.push(certificate)
  }
  return {accepted,rejected,sourceTypes,unmarked,sourceTermCertificates,issues,valid:issues.length===0}
}
if(shardLayout!=='modulo' && shardLayout!==balancedSurveyLayout) throw Error('invalid survey layout')
if(shardLayout===balancedSurveyLayout && (shard===null || shardCount!==balancedSurveyShardCount))
  throw Error('balanced-v1 requires a shard and exactly 20 shards')
if(shard!==null && (!Number.isSafeInteger(shardCount) || shardCount<1 ||
    !Number.isSafeInteger(shard) || shard<0 || shard>=shardCount)) throw Error("invalid survey partition")
const shardAssignments=shard===null?undefined:surveyShardAssignments(candidates,shardCount,shardLayout)
if(shardLayout===balancedSurveyLayout){
  writeFileSync(base+'/partition.json',JSON.stringify({layout:shardLayout,shardCount,shard})+'\n')
} else rmSync(base+'/partition.json',{force:true})
const belongsToShard=(r,i)=>shard===null||shardAssignments.get(r.file)===shard
const fileSelected=r=>strictProofTerms&&strictFiles.length?strictFiles.includes(r.file):
  (!process.argv[3] || r.file.includes(process.argv[3]))
const selected=candidates.filter((r,i)=>belongsToShard(r,i) && fileSelected(r))
const pinnedSourceBytesByFile=strictProofTerms
  ? readPinnedFixturesBytes(root,selected.map(row=>row.file),inventory.summary.commit):undefined
const sourceProvenanceByFile=new Map()
const verifSelected=selected.filter(r=>usesVerifLakeProject(r.file))
let verifBuildFailure
if(verifSelected.length){
  const buildCommand=verifBuildCommand(process.env.LAKE_BIN||'lake')
  const build=spawnSync(buildCommand.command,buildCommand.args,{
    cwd:resolve(root,'tests/verif'),env:process.env,timeout:1800000,
    maxBuffer:16000000,encoding:'utf8'
  })
  verifBuildFailure=getVerifBuildFailure(build)
  if(verifBuildFailure) console.error('Verif Lake build failed:',verifBuildFailure)
}
const scripts=[]
for (const [i,r] of candidates.entries()){
  if(!belongsToShard(r,i) || !fileSelected(r)) continue
  if(i%100===0) console.log(i,candidates.length,counts)
  const rawSourceBytes=strictProofTerms?pinnedSourceBytesByFile.get(r.file):readFixtureBytes(root,r.file)
  if(!rawSourceBytes)throw Error('missing pinned source bytes: '+r.file)
  const rawSourceSha256=createHash('sha256').update(rawSourceBytes).digest('hex')
  if(strictProofTerms){
    if(!/^[a-f0-9]{64}$/.test(r.sourceSha256)||r.sourceSha256!==rawSourceSha256)
      throw Error('pinned inventory source hash differs from upstream Git blob: '+r.file)
    sourceProvenanceByFile.set(r.file,{schema:'strict-source-input-v1',upstreamFile:r.file,
      upstreamCommit:inventory.summary.commit,inventorySha256:runMetadata.inventorySha256,
      rawUpstreamSha256:rawSourceSha256,rawUpstreamByteLength:rawSourceBytes.length,
      inputStatus:'not-created',inputReason:'not-reached',rewrittenCandidates:[],
      inputArtifact:null,rewrittenInputSha256:null,rewrittenInputByteLength:null})
  }
  const raw=rawSourceBytes.toString('utf8')
  const officialElabCandidate=isTrustedOfficialElabFile({file:r.file,source:raw,...officialElabCheckout,enabled:true})
  const officialElab=process.env.OFFICIAL_ELAB_PARITY==='1' &&
    officialElabCandidate
  if(officialElab) r.officialElab='pinned-upstream'
  const exit=exitPosition(raw)
  r.diagnosticCases=guardedDiagnosticCases(raw,r.candidates)
  r.unreachable=exit?r.candidates.filter(([line])=>line>exit.line)
    .map(([line,kind])=>({line,kind,name:raw.split(/\r?\n/)[line-1]
      ?.match(/^\s*(?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)*(?:theorem|lemma)\s+([^\s({:]+)/)?.[1],
      reason:'after-#exit',exitLine:exit.line})):[]
  const unreachableKeys=new Set(r.unreachable.map(({line,kind})=>`${line}:${kind}`))
  const reachableCandidates=r.candidates.filter(([line,kind])=>!unreachableKeys.has(`${line}:${kind}`))
  const lines=reachableCandidates.map(([line])=>line)
  if(strictProofTerms && officialElabCandidate){
    sourceProvenanceByFile.get(r.file).inputReason='official-elab-uncovered'
    r.officialElab='unvalidated-under-strict-proof-term-mode'
    report(r,'strict-official-elab-uncovered',{reason:'official frontend mode has not been combined with strict proof-term mode'})
    continue
  }
  if (r.file.startsWith('tests/elab_fail/')) {
    if(strictProofTerms)sourceProvenanceByFile.get(r.file).inputReason='negative-suite'
    report(r,'negative-suite');continue
  }
  if (lines.length===0 && r.unreachable.length) {
    if(strictProofTerms)sourceProvenanceByFile.get(r.file).inputReason='unreachable-after-exit'
    report(r,'unreachable-after-exit')
    continue
  }
  if (usesVerifLakeProject(r.file) && verifBuildFailure) {
    if(strictProofTerms)sourceProvenanceByFile.get(r.file).inputReason='verif-build-error'
    r.rejected=[]; r.programs=[]; r.sources=[]; r.unmapped=[]
    r.missing=lines
    report(r,'lake-build-error',{detail:verifBuildFailure});continue
  }
  const input=base+'/Input.lean'
  const output=base+'/Replay.thy'
  rmSync(output,{force:true})
  // Conservative naming pass. If a fixture cannot be elaborated in isolation
  // with these names, no theorem from it gets credit.
  const rewrittenInputBytes=Buffer.from(rewriteSurveyExamples(raw,reachableCandidates),'utf8')
  writeFileSync(input,rewrittenInputBytes)
  const sourceInputArtifact=`source-input-${i}.lean`
  let sourceProvenance
  if(strictProofTerms){
    writeFileSync(resolve(base,sourceInputArtifact),rewrittenInputBytes)
    sourceProvenance=sourceProvenanceByFile.get(r.file)
    Object.assign(sourceProvenance,{inputStatus:'created',inputReason:null,
      rewrittenCandidates:reachableCandidates.map(([line,kind])=>[line,kind]),
      inputArtifact:sourceInputArtifact,
      rewrittenInputSha256:createHash('sha256').update(rewrittenInputBytes).digest('hex'),
      rewrittenInputByteLength:rewrittenInputBytes.length})
  }
  const manifest=base+'/lines'
  writeFileSync(manifest,lines.join(','))
  const useLake=usesVerifLakeProject(r.file)
  const invocation=surveyInvocation({file:r.file,root,bridge:useLake?resolve('Bridge.lean'):bridge,
    input:resolve(input),output:resolve(output),manifest:resolve(manifest),base,
    lean:process.env.LEAN_BIN||'lean',lake:process.env.LAKE_BIN||'lake',officialElab,strictProofTerms})
  const extendedLiteralLookupTimeout=hasLiteralStringPosGetCandidate(raw,lines)
  const timeout=extendedLiteralLookupTimeout?300000:
    (strictProofTerms&&lines.length>=20?180000:(process.platform==='win32'?300000:45000))
  const p=spawnSync(invocation.command,invocation.args,{cwd:invocation.cwd,
    env:useLake?process.env:leanEnv,timeout,
    maxBuffer:4000000,encoding:'utf8'})
  const log=(p.stdout||'')+'\n'+(p.stderr||'')
  let strictMarkers
  if(strictProofTerms){
    r.proofTermEvidence={mode:'exact-proof-term-v1',
      sourceProvenance,
      accepted:[],rejected:[],unmarked:[],issues:[],valid:false,
      markerAccepts:[],markerRejects:[],sourceTypes:[]}
  }
  if(!strictProofTerms && p.error?.code==='ETIMEDOUT' && lines.length>1 && new Set(lines).size===lines.length){
    let serial=0
    const recovered=await recoverTimedOutManifest(lines,async(subset,timeoutMs)=>{
      const suffix=`${i}-${serial++}`
      const retryManifest=resolve(base,`Recovery-${suffix}.lines`)
      const retryOutput=resolve(base,`Recovery-${suffix}.thy`)
      writeFileSync(retryManifest,subset.join(','))
      const retryInvocation=surveyInvocation({file:r.file,root,bridge:useLake?resolve('Bridge.lean'):bridge,
        input:resolve(input),output:retryOutput,manifest:retryManifest,base,
        lean:process.env.LEAN_BIN||'lean',lake:process.env.LAKE_BIN||'lake',officialElab,strictProofTerms})
      const attemptResult=spawnSync(retryInvocation.command,retryInvocation.args,{cwd:retryInvocation.cwd,
        env:useLake?process.env:leanEnv,timeout:timeoutMs,maxBuffer:4000000,encoding:'utf8'})
      const attemptLog=(attemptResult.stdout||'')+'\n'+(attemptResult.stderr||'')
      const logPath=resolve(base,`Recovery-${suffix}.log`)
      writeFileSync(logPath,attemptLog)
      if(attemptResult.status===0 && existsSync(retryOutput))
        return {ok:true,value:{output:retryOutput,log:attemptLog,logPath}}
      if(explicitNoTheoremCoverage(subset,attemptLog,Boolean(attemptResult.error)))
        return {ok:true,value:{noTheory:true,log:attemptLog,logPath}}
      return {timedOut:attemptResult.error?.code==='ETIMEDOUT',
        error:attemptResult.error?.message||attemptLog.slice(-350),value:{logPath}}
    },manifestRecoveryLimits({lineCount:lines.length,source:raw}))
    const accounting=manifestRecoveryAccounting(lines,recovered.outcomes)
    r.rejected=[];r.programs=[];r.sources=[];r.unmapped=[];r.generated=[]
    r.missing=[];r.unresolvedDiagnostics=[]
    const expectedCounts=new Map()
    for(const [line] of reachableCandidates)expectedCounts.set(line,(expectedCounts.get(line)||0)+1)
    const sourceChunks=[],parts=[],pendingScripts=[]
    let recoveryValid=accounting.exact
    for(const outcome of recovered.outcomes){
      if(outcome.status!=='ok'){
        parts.push({name:`Survey${i}Timeout${parts.length}`,map:[],status:'batch-unconfirmed',manifestLines:outcome.lines})
        continue
      }
      const {output:chunkOutput,log:chunkLog}=outcome.value
      const chunkSources=[...chunkLog.matchAll(/^SOURCE (\d+) (.+)$/gm)].map(m=>({line:Number(m[1]),name:m[2]}))
      if(chunkSources.some(row=>!outcome.lines.includes(row.line))){recoveryValid=false;continue}
      const chunkRejected=chunkLog.split(/\r?\n/).filter(line=>line.startsWith('REJECT '))
      const chunkPrograms=chunkLog.split(/\r?\n/).filter(line=>line.startsWith('PROGRAM '))
      const chunkUnmapped=chunkLog.split(/\r?\n/).filter(line=>line.startsWith('UNMAPPED '))
      const chunkRawMap=chunkLog.split(/\r?\n/).filter(line=>/^l\d+ .* (true|false)$/.test(line))
      const separatedChunk=separateGeneratedExtIff(chunkSources,raw)
      sourceChunks.push({lines:outcome.lines,sources:separatedChunk.sources})
      const generatedNames=new Set(separatedChunk.generated.map(row=>row.name))
      const chunkMapNames=chunkRawMap.map(line=>line.match(/^l\d+ (.+?) #\[/)?.[1]).filter(Boolean)
      const chunkRejectNames=chunkRejected.map(line=>line.trim().split(/\s+/)[2]).filter(Boolean)
      const chunkProgramNames=chunkPrograms.map(line=>line.slice('PROGRAM '.length).trim())
      const chunkUnmappedNames=chunkUnmapped.map(line=>line.slice('UNMAPPED '.length).trim())
      const sourceNames=chunkSources.map(row=>row.name)
      if(new Set(sourceNames).size!==sourceNames.length || sourceNames.some(name=>
        [chunkMapNames,chunkRejectNames,chunkProgramNames,chunkUnmappedNames]
          .filter(names=>names.includes(name)).length!==1)){recoveryValid=false;continue}
      r.generated.push(...separatedChunk.generated)
      r.sources.push(...separatedChunk.sources.map(({line,name})=>[line,name]))
      r.rejected.push(...chunkRejected.filter(line=>!generatedNames.has(line.trim().split(/\s+/)[2])))
      r.programs.push(...chunkPrograms.filter(line=>!generatedNames.has(line.slice('PROGRAM '.length).trim())))
      if(outcome.value.noTheory)continue
      let separatedTheory
      try {separatedTheory=removeGeneratedSurveyLemmas(readFileSync(chunkOutput,'utf8'),chunkRawMap,generatedNames)}
      catch {recoveryValid=false;continue}
      const chunkTheory=separatedTheory.theory
      const chunkStatements=chunkTheory.match(/^lemma l\d+:/gm)||[]
      const chunkMap=separatedTheory.mapLines
      if(chunkStatements.length!==chunkMap.length){recoveryValid=false;continue}
      if(!chunkMap.length)continue
      const name=`Survey${i}Recovery${parts.length}`
      outcome.theory=name
      const renamed=chunkTheory.replace(/^theory Replay /,`theory ${name} `)
      const sourceArtifact=`${name}.recovery-source`
      const sourceHash=createHash('sha256').update(renamed).digest('hex')
      writeFileSync(resolve(base,sourceArtifact),renamed)
      outcome.sourceArtifact=sourceArtifact
      outcome.sourceHash=sourceHash
      const blocks=renamed.replace(/\nend\s*$/,'\n').split(/(?=^lemma l\d+:)/m)
      const header=blocks.shift()
      if(blocks.length!==chunkMap.length){recoveryValid=false;continue}
      writeFileSync(resolve(base,`${name}.thy`),renamed)
      const chunkParts=[]
      const limit=process.env.SCOPE==='division'?12:48
      for(let start=0;start<chunkMap.length;start+=limit){
        const partName=chunkMap.length<=limit?name:`${name}P${chunkParts.length}`
        if(partName!==name)writeFileSync(resolve(base,`${partName}.thy`),header.replace(`theory ${name} `,`theory ${partName} `)+blocks.slice(start,start+limit).join('')+'end\n')
        chunkParts.push({name:partName,r,map:chunkMap.slice(start,start+limit),sourceTheory:name,
          sourceArtifact,sourceHash,manifestLines:outcome.lines})
      }
      parts.push(...chunkParts)
      for(const part of chunkParts)pendingScripts.push({...part,parts,original:`Survey${i}`,interpretation:false,modularPower:false})
    }
    const sourceAccounting=manifestSourceAccounting(expectedCounts,sourceChunks)
    if(sourceAccounting.invalid)recoveryValid=false
    r.missing=sourceAccounting.missing
    const guardedByLine=new Map((r.diagnosticCases||[]).map(row=>[row.line,row]))
    r.unresolvedDiagnostics=r.missing.filter(line=>guardedByLine.has(line)).map(line=>guardedByLine.get(line))
    r.missing=r.missing.filter(line=>!guardedByLine.has(line))
    if(!recoveryValid || !accounting.exact){
      report(r,'count-mismatch',{recovery:{attempts:recovered.attempts,accounting,sourceAccounting}});continue
    }
    if(!pendingScripts.length){
      const status=r.missing.length?'resource-error':r.rejected.length?'unsupported':
        r.programs.length===r.sources.length?'program-only':'unsupported'
      report(r,status,{recovery:{attempts:recovered.attempts,accounting,sourceAccounting,
        outcomes:recovered.outcomes.map(({lines,status,error,value,theory})=>
          ({lines,status,...(error?{error}:{}),...(value?.logPath?{diagnosticLog:value.logPath}:{}),...(theory?{theory}:{})}))}});continue
    }
    if(r.missing.length)parts.push({name:`Survey${i}Missing`,map:[],status:'batch-unconfirmed',manifestLines:r.missing})
    for(const script of pendingScripts)script.parts=parts
    scripts.push(...pendingScripts)
    r.recovery={attempts:recovered.attempts,accounting,sourceAccounting,outcomes:recovered.outcomes.map(({lines,status,error,value,theory,sourceArtifact,sourceHash})=>
      ({lines,status,...(error?{error}:{}),...(value?.logPath?{diagnosticLog:value.logPath}:{}),...(theory?{theory}:{}),
        ...(sourceArtifact?{sourceArtifact,sourceHash}:{})}))}
    continue
  }
  const rawRejected=log.split(/\r?\n/).filter(s=>s.startsWith("REJECT "))
  const rawPrograms=log.split(/\r?\n/).filter(s=>s.startsWith("PROGRAM "))
  const parsedSources=[...log.matchAll(/^SOURCE (\d+) (.+)$/gm)].map(m=>({line:Number(m[1]),name:m[2]}))
  const separated=separateGeneratedExtIff(parsedSources,raw)
  const generatedNames=new Set(separated.generated.map(row=>row.name))
  r.generated=separated.generated
  r.sources=separated.sources.map(({line,name})=>[line,name])
  const declarationName=line=>line.startsWith('REJECT ')?line.trim().split(/\s+/)[2]:line.slice('PROGRAM '.length).trim()
  r.rejected=rawRejected.filter(line=>!generatedNames.has(declarationName(line)))
  r.programs=rawPrograms.filter(line=>!generatedNames.has(declarationName(line)))
  r.unmapped=log.split(/\r?\n/).filter(s=>s.startsWith('UNMAPPED '))
  const mapOutput=log.split(/\r?\n/).filter(s=>/^MAP l\d+ .* (true|false)$/.test(s))
  const legacyMapOutput=log.split(/\r?\n/).filter(s=>/^l\d+ .* (true|false)$/.test(s))
  const rawMap=(strictProofTerms&&mapOutput.length?mapOutput.map(line=>line.slice(4)):legacyMapOutput)
  const logLines=log.split(/\r?\n/)
  const leakedUnreachable=r.unreachable.filter(row=>row.name).filter(({name})=>{
    const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')
    return logLines.some(line=>new RegExp(`^(?:SOURCE \\d+|UNMAPPED|PROGRAM) ${escaped}(?:$| )`).test(line) ||
      new RegExp(`^REJECT \\S+ ${escaped}(?:$| )`).test(line) ||
      new RegExp(`^l\\d+ ${escaped} #\\[`).test(line))
  })
  const mapName=surveyMapDeclarationName
  const sourceCounts=new Map()
  for(const [line] of r.sources)sourceCounts.set(line,(sourceCounts.get(line)||0)+1)
  const remaining=new Map(sourceCounts)
  r.missing=lines.filter(line=>{
    const count=remaining.get(line)||0
    if(count){remaining.set(line,count-1);return false}
    return true
  })
  const guardedByLine=new Map(r.diagnosticCases.map(row=>[row.line,row]))
  r.unresolvedDiagnostics=r.missing.filter(line=>guardedByLine.has(line)).map(line=>guardedByLine.get(line))
  r.missing=r.missing.filter(line=>!guardedByLine.has(line))
  if(leakedUnreachable.length){
    report(r,'exit-not-honored',{detail:leakedUnreachable.map(row=>row.name)})
    continue
  }
  if(p.status!==0 || !existsSync(output)){
    const status=surveyFailureStatus({candidateCount:lines.length,programs:r.programs,missing:r.missing,
      sources:r.sources,log,error:p.error})
    const diagnosticLog=`${i}-${r.file.replace(/[^A-Za-z0-9._-]/g,'_')}.log`
    writeFileSync(base+'/'+diagnosticLog,log)
    report(r,status,{detail:log.slice(-350),exitStatus:p.status,signal:p.signal,
      diagnosticLog,
      spawnError:p.error?{code:p.error.code,message:p.error.message}:undefined})
    continue
  }
  const thy=readFileSync(output,'utf8')
  if(strictProofTerms){
    strictMarkers=strictProofMarkerRows(thy)
    r.rejected=strictMarkers.rejected.filter(marker=>!generatedNames.has(marker.name)).map(marker=>
      `REJECT ${marker.line} ${marker.name} ${marker.reason}`)
    r.proofTermEvidence.markerAccepts=strictMarkers.accepted
    r.proofTermEvidence.markerRejects=strictMarkers.rejected
  }
  const rawStatements=thy.match(/^lemma l\d+:/gm)||[]
  let separatedTheory
  try { separatedTheory=removeGeneratedSurveyLemmas(thy,rawMap,generatedNames) }
  catch(error){report(r,'count-mismatch',{emitted:rawStatements.length,detail:error.message});continue}
  const sourceTheory=separatedTheory.theory
  const statements=sourceTheory.match(/^lemma l\d+:/gm)||[]
  const map=separatedTheory.mapLines
  if(strictProofTerms){
    const bound=bindStrictProofMarkers({markers:strictMarkers,candidates:reachableCandidates,
      sourceCandidates:r.candidates,sourceText:raw,sourceTheory})
    r.proofTermEvidence={...r.proofTermEvidence,...bound}
  }
  if(strictProofTerms && !r.proofTermEvidence.valid){
    report(r,'strict-proof-term-marker-mismatch',{detail:r.proofTermEvidence.issues})
    continue
  }
  const rawOutcomeCount=rawStatements.length+(strictProofTerms?strictMarkers.rejected.length:rawRejected.length)+rawPrograms.length
  if(r.sources.length+r.unresolvedDiagnostics.length!==lines.length || r.missing.length ||
     rawOutcomeCount!==parsedSources.length || rawStatements.length!==rawMap.length ||
     statements.length+r.rejected.length+r.programs.length!==r.sources.length || statements.length!==map.length ||
     r.generated.some(row=>!rawRejected.concat(rawPrograms).some(line=>declarationName(line)===row.name) &&
       !(strictProofTerms&&strictMarkers.rejected.some(marker=>marker.name===row.name)) &&
       !rawMap.some(line=>mapName(line)===row.name))){
    report(r,'count-mismatch',{emitted:statements.length,generatedRemoved:separatedTheory.removed});continue
  }
  const name='Survey'+i
  if(strictProofTerms)r.proofTermEvidence.sourceTheory=name
  const storedTheory=sourceTheory.replace(/^theory Replay /,'theory '+name+' ')
  writeFileSync(base+'/'+name+'.thy',storedTheory)
  if(strictProofTerms)r.proofTermEvidence.theorySha256=createHash('sha256').update(storedTheory).digest('hex')
  // All generated declarations precede the lemmas. Each proof is independent.
  // Retain original lemma IDs across parts so the log maps back to Lean names.
  const splitPlan=strictProofTerms?splitStrictProofTheory(sourceTheory):undefined
  if(splitPlan?.certificatePreamble){
    const artifactName=`${STRICT_CERTIFICATE_THEORY_NAME}.thy`
    const supportBytes=Buffer.from(renderStrictCertificateTheory(splitPlan.certificatePreamble),'utf8')
    mkdirSync(certificateSupportDir,{recursive:true})
    const supportPath=resolve(certificateSupportDir,artifactName)
    if(existsSync(supportPath))
      assert.equal(readFileSync(supportPath).toString('utf8'),supportBytes.toString('utf8'),
        'conflicting shared strict certificate theory contents')
    else writeFileSync(supportPath,supportBytes)
    const supportSha256=createHash('sha256').update(supportBytes).digest('hex')
    if(runMetadata.certificateSupport)
      assert.equal(runMetadata.certificateSupport.sha256,supportSha256,
        'shared strict certificate theory changed during survey')
    const supportRootText=`session LeanCertSupport = HOL +\n  theories\n    ${STRICT_CERTIFICATE_THEORY_NAME}\n`
    writeFileSync(certificateSupportRootPath,supportRootText)
    runMetadata.certificateSupport={name:STRICT_CERTIFICATE_THEORY_NAME,
      artifact:`certificate-support/${artifactName}`,sha256:supportSha256,
      preambleSha256:STRICT_CERTIFICATE_PREAMBLE_SHA256,rootArtifact:'certificate-support/ROOT',
      rootSha256:createHash('sha256').update(supportRootText).digest('hex')}
  }
  const blocks=splitPlan?.blocks??sourceTheory.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m).slice(1)
  const header=splitPlan?.header??sourceTheory.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)[0]
  if(blocks.length!==map.length || blocks.some((b,j)=>
    b.match(/^lemma (l\d+):/m)?.[1]!==map[j].match(/^(l\d+) /)?.[1]))
    throw Error('inconsistent theory mapping: '+r.file)
  if(map.length===0){
    const status=r.programs.length===r.sources.length?'program-only':'unsupported'
    report(r,status,{generatedProofsRemoved:separatedTheory.removed.length})
    continue
  }
  const parts=[]
  // Separate large guarded-list suites into one theory per lemma. Isabelle
  // can still build twenty together, and successful siblings are rechecked
  // whenever any theory in their session fails.
  const splitLists=map.length>30 && sourceTheory.includes('(lists ')
  const largeArithmeticBlocks=blocks.map(block=>isLargeArithmeticSingleton(block))
  const hasLargeArithmetic=largeArithmeticBlocks.some(Boolean)
  const limit=hasLargeArithmetic?1:process.env.SCOPE==='division'?12:splitLists?1:48
  for(let start=0;start<map.length;start+=limit){
    const part=map.length<=limit&&!splitPlan?.certificates.length?name:name+'P'+parts.length
    if(part!==name){
      const partBlocks=blocks.slice(start,start+limit)
      const partTheory=splitPlan?renderStrictProofPart({plan:splitPlan,theoryName:part,blocks:partBlocks}):
        header.replace(/^theory Replay /,'theory '+part+' ')+partBlocks.join('')+'end\n'
      writeFileSync(base+'/'+part+'.thy',partTheory)
    }
    parts.push({r,name:part,map:map.slice(start,start+limit),
      largeArithmetic:largeArithmeticBlocks.slice(start,start+limit).some(Boolean)})
  }
  for(const part of parts)scripts.push({...part,parts,original:name,interpretation:header.includes('fun bridge_interp '),modularPower:header.includes('definition bridge_powmod ')})
}
function record(s,status){
  const part=s.parts.find(p=>p.name===s.name)
  if(part.status)throw Error('duplicate result '+s.name)
  part.status=status
  if(s.parts.some(p=>!p.status))return
  const checked=s.parts.filter(p=>p.status==='batch-checked')
  const mapping=checked.flatMap(p=>p.map)
  let final=s.parts.length===1 && !checked.length?status:
    !checked.length?'batch-unconfirmed':
    checked.length!==s.parts.length || s.r.rejected.length || s.r.unresolvedDiagnostics?.length?'partial-checked':'batch-checked'
  if(s.r.recovery){
    const complete=checked.length===s.parts.length&&!s.r.rejected.length&&!s.r.missing.length&&
      !s.r.unresolvedDiagnostics?.length
    final=complete?'manifest-recovery-checked':checked.length?'manifest-recovery-partial':'batch-unconfirmed'
  }
  if(s.r.unreachable?.length){
    if(final==='batch-checked')final='unreachable-batch-checked'
    else if(final==='partial-checked')final='unreachable-partial-checked'
    else final=`unreachable-${final}`
  }
  report(s.r,final,{theory:s.original,mapping,parts:s.parts.map(({name,status,map,sourceTheory,sourceArtifact,sourceHash,manifestLines})=>
    ({name,status,map,...(sourceTheory?{sourceTheory}:{}),...(sourceArtifact?{sourceArtifact,sourceHash}:{}),...(manifestLines?{manifestLines}:{})})),
    ...(s.r.recovery?{recovery:s.r.recovery}:{})})
}
// Keep the original source order and partition even a single failed theory.
// Every child needs a fresh successful build before any proof gets credit.
function isolate(s){
  const source=readFileSync(base+'/'+s.name+'.thy','utf8')
  const splitPlan=strictProofTerms?splitSurveyTheory(source):undefined
  const blocks=splitPlan?.blocks??source.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m).slice(1)
  const header=splitPlan?.header??source.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)[0]
  const index=s.parts.findIndex(p=>p.name===s.name)
  if(index<0 || blocks.length!==s.map.length) throw Error('invalid partition '+s.name)
  const mid=Math.floor(blocks.length/2)
  const children=[0,mid].map((start,i)=>{
    const name=s.name+(i?'R':'L')
    const end=i?blocks.length:mid
    const childBlocks=blocks.slice(start,end)
    const childTheory=splitPlan?renderStrictProofPart({plan:splitPlan,theoryName:name,blocks:childBlocks}):
      header.replace('theory '+s.name+' ','theory '+name+' ')+childBlocks.join('')+'end\n'
    if(childTheory===header)throw Error('invalid header '+s.name)
    writeFileSync(base+'/'+name+'.thy',childTheory)
    return {name,r:s.r,map:s.map.slice(start,end),largeArithmetic:blocks.slice(start,end).some(isLargeArithmeticSingleton),
      ...inheritedManifestPartMetadata(s)}
  })
  s.parts.splice(index,1,...children)
  for(const child of children)check([{...child,parts:s.parts,original:s.original}])
}
// A failed multi-lemma build provides no evidence about any sibling.
// Queue separate theories so that successful ones can share a fresh build.
// Keep specialized arithmetic campaigns on their existing binary partitions.
const retries=[]
const retryWidths=new Map()
const retryTimeouts=new Map()
const initialBatchWidth=process.env.SCOPE==='division'?1:20
const defaultRetryWidth=20
function queueLemmas(s){
  const source=readFileSync(base+'/'+s.name+'.thy','utf8')
  const splitPlan=strictProofTerms?splitSurveyTheory(source):undefined
  const blocks=splitPlan?.blocks??source.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m).slice(1)
  const header=splitPlan?.header??source.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)[0]
  const index=s.parts.findIndex(p=>p.name===s.name)
  if(index<0 || blocks.length!==s.map.length || !header.startsWith('theory '+s.name+' '))
    throw Error('invalid partition '+s.name)
  const children=blocks.map((block,i)=>{
    // An existing P-number belongs to a chunk of the source file.
    // Preserve its prefix without colliding with any other chunk.
    const path=i.toString(2).padStart(Math.ceil(Math.log2(blocks.length)),'0')
    const name=s.name+(s.name===s.original?'P'+i:path.replaceAll('0','L').replaceAll('1','R'))
    const childTheory=splitPlan?renderStrictProofPart({plan:splitPlan,theoryName:name,blocks:[block]}):
      header.replace('theory '+s.name+' ','theory '+name+' ')+block+'end\n'
    writeFileSync(base+'/'+name+'.thy',childTheory)
    return {name,r:s.r,map:[s.map[i]],largeArithmetic:isLargeArithmeticSingleton(block),
      ...inheritedManifestPartMetadata(s)}
  })
  s.parts.splice(index,1,...children)
  for(const child of children)retries.push({...child,parts:s.parts,original:s.original,modularPower:s.modularPower})
}
let attempt=0
let sharedCertificateSessionFinished=false
function check(group,adaptFile=null){
  const sessionId=attempt++
  const theoryRows=group.map(s=>({name:s.name,
    sha256:createHash('sha256').update(readFileSync(base+'/'+s.name+'.thy')).digest('hex')}))
  const sharedTheoryRows=runMetadata.certificateSupport?[{name:STRICT_CERTIFICATE_THEORY_NAME,
    artifact:`certificate-support/${STRICT_CERTIFICATE_THEORY_NAME}.thy`,
    sha256:createHash('sha256').update(readFileSync(certificateSupportPath)).digest('hex')}]:[]
  if(sharedTheoryRows.length){
    assert.ok(existsSync(certificateSupportPath),'certificate checker has no shared Isabelle theory')
    assert.equal(sharedTheoryRows[0].sha256,runMetadata.certificateSupport.sha256,
      'shared strict certificate theory hash changed before Isabelle build')
  }
  const rootText=`session LeanSurvey = ${sharedTheoryRows.length?'LeanCertSupport':'HOL'} +\n  theories\n`+
    theoryRows.map(row=>'    '+row.name).join('\n')+'\n'
  writeFileSync(base+'/ROOT',rootText)
  const rootSnapshot=`session${sessionId}.root.json`
  const rootSha256=createHash('sha256').update(rootText).digest('hex')
  writeFileSync(base+'/'+rootSnapshot,JSON.stringify({sessionId,rootText,rootSha256})+'\n')
  let sharedRootSnapshot,sharedRootSha256
  if(sharedTheoryRows.length){
    const sharedRootText=readFileSync(certificateSupportRootPath,'utf8')
    sharedRootSha256=createHash('sha256').update(sharedRootText).digest('hex')
    assert.equal(sharedRootSha256,runMetadata.certificateSupport.rootSha256,
      'shared certificate session ROOT changed before Isabelle build')
    sharedRootSnapshot=`session${sessionId}.support-root.json`
    writeFileSync(base+'/'+sharedRootSnapshot,JSON.stringify({sessionId,rootText:sharedRootText,
      rootSha256:sharedRootSha256})+'\n')
  }
  const theories=theoryRows
  const sharedTheories=sharedTheoryRows
  const isabellePath=path=>process.platform==='win32'
    ?path.replace(/^([A-Za-z]):[\\/]/u,(_,drive)=>`/cygdrive/${drive.toLowerCase()}/`).replaceAll('\\','/')
    :path
  const isabelleBase=isabellePath(base)
  const isabelleSupportDir=isabellePath(certificateSupportDir)
  const sessionTimeout=sharedTheoryRows.length&&!sharedCertificateSessionFinished?480:
    surveyHolTimeout({strictProofTerms,scope:process.env.SCOPE,group})
  const p=spawnSync('isabelle',['build','-v','-o','threads=2','-o','quick_and_dirty=false','-o',
    `timeout=${sessionTimeout}`,...(sharedTheoryRows.length?['-d',isabelleSupportDir]:[]),'-D',isabelleBase],
    {shell:process.platform==='win32',encoding:'utf8',maxBuffer:16000000,timeout:720000,
     env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx768m -XX:ActiveProcessorCount=2'}})
  if(process.env.SCOPE==='division')
    console.log('HOL',group.map(s=>s.name+' ('+s.map.length+')').join(', '),p.status,p.error?.code||'')
  const log = (p.stdout||'')+'\n'+(p.stderr||'')
  if(sharedTheoryRows.length&&(/Finished LeanCertSupport\s*\(/.test(log)||
    (p.status===0&&/Finished LeanSurvey\s*\(/.test(log))))sharedCertificateSessionFinished=true
  const logPath=`session${sessionId}.log`
  writeFileSync(base+'/'+logPath,log)
  const finished=p.status===0 && !p.error && (/Finished LeanSurvey\s*\(/.test(log)||
    (/^Session .+\/LeanSurvey(?:\s|$)/m.test(log)&&/^Finished at .+$/m.test(log)))
  appendFileSync(sessionEvidencePath,JSON.stringify({sessionId,rootSnapshot,rootSha256,
    theories,...(sharedTheories.length?{sharedTheories,sharedRootSnapshot,sharedRootSha256}:{}),
    logPath,logSha256:createHash('sha256').update(log).digest('hex'),
    exitCode:p.status,runnerError:p.error?.code??null,finished})+'\n')
  if(surveyBatchCompleted(p.status)){
    if(!finished)throw Error('Isabelle returned success without a finished LeanSurvey log')
    if(adaptFile)retryTimeouts.delete(adaptFile)
    for(const s of group)record(s,/^tests\/lake\/tests\/(challenge-olean-issue|check-audit-reject)\/Solution\.lean$/.test(s.r.file)?'unexpected-acceptance':'batch-checked')
    return
  }
  const failed=group.filter(s=>log.includes('/'+s.name+'.thy'))
  if(failed.length || group.length===1){
    if(adaptFile)retryTimeouts.delete(adaptFile)
    for(const s of (failed.length?failed:group)){
      // Both Lake harnesses require rejection. Only count a specific HOL proof
      // failure at the false proposition, never timeouts or infrastructure errors.
      const negative = ['challenge-olean-issue','check-audit-reject'].some(test=>
        s.r.file==='tests/lake/tests/'+test+'/Solution.lean')
      const rejected=negative && rejectedFalse(s.name,readFileSync(base+'/'+s.name+'.thy','utf8'),log)
      if(!negative && s.map.length>1 && ['arithmetic','division'].includes(process.env.SCOPE)){
        isolate(s)
        continue
      }
      if(!negative && s.map.length>1){
        queueLemmas(s)
        continue
      }
      record(s,rejected?'expected-hol-rejection':'batch-unconfirmed')
    }
    if(failed.length && failed.length<group.length)check(group.filter(s=>!failed.includes(s)))
  }else if(log.includes('Timeout') || log.includes('exception Size raised') || p.error?.code==='ETIMEDOUT'){
    // A timeout gives no proof credit. Shrink later batches so one slow session
    // does not trigger the same recursive bisection across the remaining survey.
    if(adaptFile && group.every(s=>s.r.file===adaptFile)){
      const previousWidth=retryWidths.get(adaptFile)??defaultRetryWidth
      const expectedWidth=retryWidths.get(adaptFile)??defaultRetryWidth
      const consecutiveTimeouts=(retryTimeouts.get(adaptFile)??0)+1
      retryTimeouts.set(adaptFile,consecutiveTimeouts)
      const nextWidth=group.length===expectedWidth
        ? adaptSurveyBatchWidth(previousWidth,{timedOut:true,groupSize:group.length,consecutiveTimeouts})
        : previousWidth
      if(nextWidth<previousWidth){
        retryWidths.set(adaptFile,nextWidth)
        console.log(`survey lemma retry width ${previousWidth}->${nextWidth} after timeout in ${adaptFile}`)
      }
    }
    const half=Math.floor(group.length/2)
    check(group.slice(0,half))
    check(group.slice(half))
  }else throw Error('Isabelle infrastructure failure: '+log.slice(-500))
}
if(strictProofTerms){
  const manifestRows=[...sourceProvenanceByFile.values()]
  writeFileSync(sourceInputManifest,manifestRows.map(row=>JSON.stringify(row)).join('\n')+
    (manifestRows.length?'\n':''))
  writeFileSync(base+'/run-metadata.json',JSON.stringify(runMetadata,null,2)+'\n')
}
scripts.sort((a,b)=>a.map.length-b.map.length)
let batch=[]
for(const script of scripts){
  // Large exponents require many kernel-checked arithmetic reductions.
  // Keep this proof budget independent of unrelated theories.
  if(script.modularPower){
    check([script])
    continue
  }
  if(script.largeArithmetic){
    if(batch.length){check(batch);batch=[]}
    check([script])
    continue
  }
  if(batch.length===initialBatchWidth || (batch.length && batch.reduce((n,s)=>n+s.map.length,0)+script.map.length>100)){
    check(batch)
    batch=[]
  }
  batch.push(script)
}
if(batch.length)check(batch)
for(let i=0;i<retries.length;){
  const {file,end}=retryBatchEnd(retries,i,retryWidths,defaultRetryWidth)
  check(retries.slice(i,end),file)
  i=end
}
for(const script of scripts){
  if(script.parts.some(p=>!p.status))throw Error('missing result '+script.original)
}
console.log(counts)
writeFileSync(base+'/summary.json',JSON.stringify(counts,null,2))
if(!scripts.length || Object.keys(counts).some(k=>k!=='batch-checked' && k!=='expected-hol-rejection')) process.exitCode=1
