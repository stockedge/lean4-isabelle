import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {existsSync,mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs'
import {join,resolve} from 'node:path'
import {assertGeneratedDatatypeClosure} from './generated-datatype-closure.mjs'
import {surveyShardAssignments,balancedSurveyLayout,balancedSurveyShardCount} from './survey-sharding.mjs'
import {verifySessionEvidenceRecords} from './frontend-joint-coverage.mjs'
import {assertAcceptedEvidence,assertInventoryBinding,assertOracleGuard,findCheckedReplay,proofHoleMarkerMatches,sourceMarkerMatches,sourceTheoryBackedMarkers} from './strict-proof-evidence.mjs'
import {readFixture} from './fixture.mjs'
import {buildPinnedNegativeNonproofAudit,proofHoleDependenciesFromNegativeInventory} from './pinned-negative-nonproof-audit.mjs'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {splitStrictProofTheory} from './strict-proof-split.mjs'

const root=resolve(process.argv[2]||'')
const scope=process.argv[3]
assert.ok(['focused','all'].includes(scope),'usage: node strict-proof-report.mjs ARTIFACT_ROOT focused|all')
const pinned='6be762c4573d467cf3159beda61a8e74cc269a36'
const dirs=readdirSync(root).filter(name=>/^proof-term-survey-[0-9]+$/.test(name))
  .sort((a,b)=>Number(a.slice('proof-term-survey-'.length))-Number(b.slice('proof-term-survey-'.length)))
assert.equal(dirs.length,scope==='all'?balancedSurveyShardCount:1,`expected ${scope==='all'?balancedSurveyShardCount:1} artifacts`)
const sha=value=>createHash('sha256').update(value).digest('hex')
const readJson=path=>JSON.parse(readFileSync(path,'utf8'))
const parseTheoryMarkers=parseStrictProofMarkers
const lemmaBlocks=theory=>splitStrictProofTheory(theory).lemmaBlocks
const mapName=line=>line.match(/^l\d+ (.+?) #\[/)?.[1]
const mapId=line=>line.match(/^(l\d+) /)?.[1]
const oracleAudit=(id,block)=>{
  const ranges=Array.from(block.matchAll(/^lemma (range_\d+_\d+):/gm),m=>m[1])
  if(!ranges.length){assertOracleGuard(id,block);return}
  const names=[id,...ranges].join(' ')
  const expected='ML \\<open>if null (Thm_Deps.all_oracles @{thms '+names+'}) then () else error "oracle dependency: '+id+'"\\<close>'
  assert.ok(block.includes(expected),`missing oracle guard for ${id}`)
}

const artifacts=[],rows=[],metadata=[]
let inventoryBytes
for(const dir of dirs){
  const artifact=join(root,dir)
  const bytes=readFileSync(join(artifact,'inventory.json'))
  if(inventoryBytes)assert.equal(sha(bytes),sha(inventoryBytes),'mixed inventory revisions')
  else inventoryBytes=bytes
  const inventory=JSON.parse(bytes.toString('utf8'))
  assert.equal(inventory.summary.commit,pinned,'unrecognized upstream inventory')
  const base=join(artifact,'proof-term-survey','survey')
  const meta=readJson(join(base,'run-metadata.json'))
  assert.equal(meta.upstreamCommit,pinned)
  assert.equal(meta.proofMode,'exact-proof-term-v1')
  assertInventoryBinding(meta,bytes)
  assert.match(meta.bridgeSha256,/^[a-f0-9]{64}$/)
  metadata.push(meta)
  const shardRows=readFileSync(join(base,'results.jsonl'),'utf8').split(/\r?\n/).filter(Boolean).map(JSON.parse)
  for(const row of shardRows){row._artifact=artifact;row._base=base;rows.push(row)}
  artifacts.push({dir,artifact,base,inventory})
}
assert.ok(metadata.every(meta=>meta.bridgeSha256===metadata[0].bridgeSha256),'mixed Bridge commits')
assert.ok(metadata.every(meta=>meta.sourceCommit===metadata[0].sourceCommit&&
  meta.workflowRunId===metadata[0].workflowRunId&&meta.workflowAttempt===metadata[0].workflowAttempt),
  'mixed workflow run provenance')
const checkedInventory=readFileSync(resolve('build/inventory.json'))
assert.equal(sha(inventoryBytes),sha(checkedInventory),'artifact inventory does not match freshly audited pinned source')
assert.equal(metadata[0].bridgeSha256,sha(readFileSync(resolve('Bridge.lean'))),
  'artifact Bridge hash does not match checked out source')
if(process.env.GITHUB_SHA)assert.ok(metadata.every(meta=>meta.sourceCommit===process.env.GITHUB_SHA),'artifact came from another translator commit')
if(process.env.GITHUB_RUN_ID)assert.ok(metadata.every(meta=>String(meta.workflowRunId)===process.env.GITHUB_RUN_ID),
  'artifact came from another workflow run')
const inventory=JSON.parse(inventoryBytes.toString('utf8'))
const candidates=inventory.rows.filter(row=>row.candidates.length)
const denominator=candidates.reduce((n,row)=>n+row.candidates.length,0)
assert.equal(denominator,inventory.summary.all.declarations,'pinned inventory denominator')
const upstreamRoot=resolve('upstream')
const readSource=file=>readFixture(upstreamRoot,file)
const negativeInventory=readJson(resolve('reports/negative-inventory-52734356523.json'))
const proofHoleDependencies=proofHoleDependenciesFromNegativeInventory({inventory,negativeInventory,readSource})
const classification=buildPinnedNegativeNonproofAudit({inventory,upstreamCommit:pinned,readSource,proofHoleDependencies})
const selectedFiles=scope==='all'?candidates.map(row=>row.file):metadata[0].focusedFiles
assert.ok(Array.isArray(selectedFiles)&&selectedFiles.length>0,'missing focused scope')
assert.equal(new Set(selectedFiles).size,selectedFiles.length,'duplicate focused scope file')
for(const file of selectedFiles)assert.ok(candidates.some(row=>row.file===file),`non-inventory focus: ${file}`)
assert.deepEqual(metadata.map(meta=>meta.focusedFiles),metadata.map(()=>scope==='all'?[]:selectedFiles),'mixed focus scopes')
if(scope==='all'){
  assert.ok(metadata.every(meta=>meta.shardLayout===balancedSurveyLayout&&meta.shardCount===balancedSurveyShardCount&&
    Number.isSafeInteger(meta.shard)),'all scope requires balanced-v1 shards')
  assert.deepEqual(metadata.map(meta=>meta.shard).sort((a,b)=>a-b),
    Array.from({length:balancedSurveyShardCount},(_,i)=>i),'missing shard')
}else assert.equal(metadata[0].shard,null,'focused survey must not claim a partition')
const selected=new Set(selectedFiles)
const expected=scope==='all'
  ? new Map(candidates.map((row,index)=>[row.file,surveyShardAssignments(candidates,balancedSurveyShardCount,balancedSurveyLayout).get(row.file)]))
  : new Map(selectedFiles.map(file=>[file,null]))
const rowByFile=new Map()
for(const row of rows){
  assert.ok(selected.has(row.file),`unexpected file ${row.file}`)
  assert.ok(!rowByFile.has(row.file),`duplicate file ${row.file}`)
  rowByFile.set(row.file,row)
  const source=candidates.find(candidate=>candidate.file===row.file)
  assert.equal(row.possibleDeclarations,source.candidates.length,row.file+' declaration count')
  if(scope==='all'){
    const shard=Number(row._artifact.split(/[\\/]/).at(-1).slice('proof-term-survey-'.length))
    assert.equal(expected.get(row.file),shard,row.file+' assigned to wrong shard')
  }
}
assert.deepEqual([...rowByFile.keys()].sort(),[...selected].sort(),'missing focused or full inventory rows')

const checkedSessionByBase=new Map()
let checked=0,checkedSourceTermCertificates=0
const checkedProofKeys=new Set()
const validatedSourceTheoryFiles=new Set()
const diagnosticDeps=new Map(),diagnosticHeads=new Map()
let diagnosticMarkerCount=0,legacyMarkerCount=0,nullHeadCount=0
let mappedRejectsWithoutStoredTheory=0,rawRejectMarkersWithoutStoredTheory=0
const countDiagnostic=(counts,name)=>counts.set(name,(counts.get(name)||0)+1)
for(const artifact of artifacts){
  const base=artifact.base
  const records=readFileSync(join(base,'session-evidence.jsonl'),'utf8')
    .split(/\r?\n/).filter(Boolean).map(JSON.parse)
  const checkedParts=rows.filter(row=>row._base===base).flatMap(row=>(row.parts||[])
    .filter(part=>part.status==='batch-checked').map(({name,status})=>({name,status})))
  const readArtifact=name=>{
    assert.equal(name,name.split(/[\\/]/).at(-1),'unsafe session artifact path')
    return readFileSync(join(base,name))
  }
  verifySessionEvidenceRecords(records,{readArtifact,checkedParts})
  checkedSessionByBase.set(base,records)
}
function readTheory(row,name){
  assert.ok(name&&name===name.split(/[\\/]/).at(-1),'unsafe theory path')
  return readFileSync(join(row._base,`${name}.thy`),'utf8')
}
for(const row of rows){
  const evidence=row.proofTermEvidence
  if(!evidence){
    assert.ok(!row.mapping?.length,`${row.file}: theorem mapping has no strict proof-term evidence`)
    continue
  }
  assert.equal(evidence.mode,'exact-proof-term-v1',row.file)
  const theoryName=evidence.sourceTheory||row.theory
  if(!theoryName){
    assert.equal(evidence.accepted.length,0,row.file+' accepted marker without theory')
    assert.equal(evidence.sourceTermCertificates?.length||0,0,row.file+' source certificate without theory')
    mappedRejectsWithoutStoredTheory+=evidence.rejected.length
    rawRejectMarkersWithoutStoredTheory+=evidence.markerRejects?.length||0
    continue
  }
  const theory=readTheory(row,theoryName)
  assert.equal(sha(theory),evidence.theorySha256,row.file+' source theory changed')
  const markers=parseTheoryMarkers(theory)
  for(const marker of markers.rejected){
    if(!Object.hasOwn(marker,'deps')){legacyMarkerCount++;continue}
    diagnosticMarkerCount++
    for(const dependency of marker.deps)countDiagnostic(diagnosticDeps,dependency)
    if(marker.head===null)nullHeadCount++
    else countDiagnostic(diagnosticHeads,marker.head)
  }
  assert.deepEqual(evidence.markerAccepts,markers.accepted,row.file+' proof-term accept markers')
  assert.deepEqual(evidence.markerRejects,markers.rejected,row.file+' proof-term reject markers')
  assert.ok(evidence.valid,row.file+' invalid proof-term marker binding')
  const certificatePlan=splitStrictProofTheory(theory)
  assert.deepEqual(evidence.sourceTermCertificates||[],certificatePlan.certificates,
    row.file+' source-term certificate artifact binding')
  for(const certificate of certificatePlan.certificates){
    assert.ok(evidence.accepted.some(marker=>marker.name===certificate.name&&marker.line===certificate.line&&
      marker.lemma===certificate.lemma),row.file+' source certificate has no accepted strict proof-term marker')
  }
  validatedSourceTheoryFiles.add(row.file)
  assertGeneratedDatatypeClosure(theory,row.file+' '+theoryName)
  const blocks=lemmaBlocks(theory)
  const source=candidates.find(candidate=>candidate.file===row.file)
  const sourceText=readFixture(resolve('upstream'),row.file)
  for(const accepted of evidence.accepted){
    const block=blocks.get(accepted.lemma)
    assertAcceptedEvidence({accepted,sourceCandidates:source?.candidates||[],sourceText,block,sourceTheory:theory})
    oracleAudit(accepted.lemma,block)
  }
  for(const accepted of evidence.accepted){
    if(!checkedSessionByBase.has(row._base))checkedSessionByBase.set(row._base,
      readFileSync(join(row._base,'session-evidence.jsonl'),'utf8').split(/\r?\n/).filter(Boolean).map(JSON.parse))
    const replay=findCheckedReplay({accepted,parts:row.parts||[],
      readTheory:name=>readTheory(row,name),sessions:checkedSessionByBase.get(row._base)})
    if(!replay)continue
    const {part,session,theory:partTheory}=replay
    const partMarkers=parseTheoryMarkers(partTheory)
    assert.ok(partMarkers.accepted.some(marker=>marker.name===accepted.name&&marker.lemma===accepted.lemma&&marker.line===accepted.line),
      row.file+' checked part lost its proof-term marker')
    const sourceCertificate=evidence.sourceTermCertificates?.find(certificate=>certificate.lemma===accepted.lemma)
    if(sourceCertificate){
      const partCertificates=splitStrictProofTheory(partTheory).certificates
      assert.ok(partCertificates.some(certificate=>JSON.stringify(certificate)===JSON.stringify(sourceCertificate)),
        row.file+' checked split lost or changed its source-term certificate')
      checkedSourceTermCertificates++
    }
    const rootSnapshot=readJson(join(row._base,session.rootSnapshot))
    assert.equal(rootSnapshot.rootSha256,session.rootSha256,row.file+' Isabelle root provenance')
    assert.equal(sha(rootSnapshot.rootText),session.rootSha256,row.file+' Isabelle root hash')
    assert.ok(session.theories.every(theoryRow=>rootSnapshot.rootText.includes(theoryRow.name)),
      row.file+' Isabelle root does not contain recorded theories')
    const log=readFileSync(join(row._base,session.logPath),'utf8')
    assert.equal(sha(log),session.logSha256,row.file+' Isabelle log hash')
    assert.match(log,/Finished LeanSurvey\s*\(/,row.file+' incomplete Isabelle build')
    checked++
    const candidateRow=candidates.find(candidate=>candidate.file===row.file)
    const matched=candidateRow.candidates.filter(([line])=>line===accepted.line)
    assert.equal(matched.length,1,`${row.file}:${accepted.line} acceptance has an ambiguous inventory key`)
    checkedProofKeys.add(`${row.file}\0${accepted.line}\0${matched[0][1]}`)
  }
}

const statusCounts={}
let rawAcceptedMarkers=0,rawRejectedMarkers=0,accepted=0,rejected=0
for(const row of rows){
  statusCounts[row.status]=(statusCounts[row.status]||0)+1
  const evidence=row.proofTermEvidence
  if(!evidence)continue
  rawAcceptedMarkers+=evidence.markerAccepts?.length||0
  rawRejectedMarkers+=evidence.markerRejects?.length||0
}
const selectedCandidates=selectedFiles.reduce((n,file)=>n+candidates.find(row=>row.file===file).candidates.length,0)
let verifiedNonProofRejections=0,unclassifiedRejections=0,unverifiedAcceptances=0,unmarkedCandidates=0,unselectedCandidates=0
const selectedSourceByFile=new Map()
for(const file of selectedFiles)selectedSourceByFile.set(file,readFixture(resolve('upstream'),file))
const matchedMarkersByFile=new Map()
for(const row of rows){
  const markers=row.proofTermEvidence
  const sourceRow=candidates.find(item=>item.file===row.file)
  const backed=sourceTheoryBackedMarkers({evidence:markers,
    sourceTheoryValid:validatedSourceTheoryFiles.has(row.file)})
  const sourceText=selectedSourceByFile.get(row.file)
  const accepted=backed.accepted.filter(marker=>sourceMarkerMatches({marker,
    candidates:sourceRow.candidates,sourceText}))
  const rejected=backed.rejected.filter(marker=>sourceMarkerMatches({marker,
    candidates:sourceRow.candidates,sourceText}))
  matchedMarkersByFile.set(row.file,{accepted,rejected})
}
for(const candidate of classification.records){
  const row=rowByFile.get(candidate.file)
  if(!row){unselectedCandidates++;continue}
  const matched=matchedMarkersByFile.get(candidate.file)||{accepted:[],rejected:[]}
  const acceptedMarkers=matched.accepted.filter(marker=>marker.line===candidate.line)
  const rejectedMarkers=matched.rejected.filter(marker=>marker.line===candidate.line)
  assert.ok(acceptedMarkers.length<=1&&rejectedMarkers.length<=1,
    `${candidate.file}:${candidate.line}:${candidate.kind} has duplicate strict markers`)
  assert.ok(!(acceptedMarkers.length&&rejectedMarkers.length),
    `${candidate.file}:${candidate.line}:${candidate.kind} has both accept and reject markers`)
  const acceptedMarker=acceptedMarkers[0]
  let rejectedMarker=rejectedMarkers[0]
  const proofHoleEvidence=candidate.evidence.find(item=>item.kind==='kernel-proof-hole-dependency')
  if(acceptedMarker){
    accepted++
    assert.equal(candidate.classification,'unclassified',
      `${candidate.file}:${candidate.line}:${candidate.kind} accepted a candidate independently classified as non-proof`)
    if(!checkedProofKeys.has(`${candidate.file}\0${candidate.line}\0${candidate.kind}`))unverifiedAcceptances++
  }else if(rejectedMarker){
    rejected++
    if(candidate.classification==='kernel-proof-hole-dependency'&&
       !proofHoleMarkerMatches({marker:rejectedMarker,evidence:proofHoleEvidence}))
      rejectedMarker=null
    if(rejectedMarker&&candidate.classification!=='unclassified'&&candidate.evidence.length>0)
      verifiedNonProofRejections++
    else unclassifiedRejections++
  }else unmarkedCandidates++
}
const matchedMarkerCount=[...matchedMarkersByFile.values()].reduce((total,markers)=>
  total+markers.accepted.length+markers.rejected.length,0)
const unmatchedStrictMarkers=rawAcceptedMarkers+rawRejectedMarkers-matchedMarkerCount
const unclassifiedInventoryCandidates=unverifiedAcceptances+unclassifiedRejections+unmarkedCandidates+unselectedCandidates
const sourceTermCertificatesAccepted=rows.reduce((count,row)=>count+(row.proofTermEvidence?.sourceTermCertificates?.length||0),0)
assert.ok(sourceTermCertificatesAccepted<=accepted,'source-term certificates cannot exceed strict acceptances')
assert.ok(checkedSourceTermCertificates<=checked,'source-term certificates cannot exceed Isabelle-checked strict acceptances')
const report={schema:1,proofMode:'exact-proof-term-v1',upstreamCommit:pinned,
  sourceCommit:metadata[0].sourceCommit,workflowRunId:metadata[0].workflowRunId,
  workflowAttempt:metadata[0].workflowAttempt,bridgeSha256:metadata[0].bridgeSha256,scope,
  inventoryCandidates:denominator,selectedFiles:selectedFiles.length,selectedCandidates,
  exactProofTermsAccepted:accepted,exactProofTermsRejected:rejected,unmatchedStrictMarkers,
  sourceTermCertificatesAccepted,sourceTermCertificatesIsabelleChecked:checkedSourceTermCertificates,
  sourceTermCertificatesNotIsabelleChecked:sourceTermCertificatesAccepted-checkedSourceTermCertificates,
  sourceTermCertificatesAreSubset:true,
  strictRejectionDiagnostics:{markersWithStructuredTail:diagnosticMarkerCount,legacyMarkers:legacyMarkerCount,
    rawRejectMarkerCount:rawRejectedMarkers,rejectRecordsWithoutStoredTheory:mappedRejectsWithoutStoredTheory,
    rawRejectMarkersWithoutStoredTheory,unboundRejectMarkers:rawRejectMarkersWithoutStoredTheory-mappedRejectsWithoutStoredTheory,
    nullHeadCount,dependencies:Object.fromEntries([...diagnosticDeps].sort(([left],[right])=>left<right?-1:left>right?1:0)),
    heads:Object.fromEntries([...diagnosticHeads].sort(([left],[right])=>left<right?-1:left>right?1:0))},
  verifiedNonProofRejections,unclassifiedRejections,unmarkedSourceDeclarations:unmarkedCandidates,
  exactProofTermsIsabelleChecked:checked,acceptedProofTermsNotIsabelleChecked:unverifiedAcceptances,
  unclassifiedInventoryCandidates,unverifiedInventoryCandidates:denominator-checked,
  nonProofClassification:{schemaVersion:classification.schemaVersion,candidateCount:classification.candidateCount,
    counts:classification.counts,classificationDigest:classification.classificationDigest,
    fullyClassified:classification.fullyClassified,proofCredit:0,coverageAdjustment:0},statusCounts,
  files:rows.map(row=>({file:row.file,status:row.status,possibleDeclarations:row.possibleDeclarations,
    exactProofTermsAccepted:row.proofTermEvidence?.accepted.length||0,
    exactProofTermsRejected:row.proofTermEvidence?.rejected.length||0,
    sourceTermCertificatesAccepted:row.proofTermEvidence?.sourceTermCertificates?.length||0,
    unmarkedSourceDeclarations:row.proofTermEvidence?.unmarked.length||0}))}
mkdirSync('build',{recursive:true})
writeFileSync(resolve('build/proof-term-coverage.json'),JSON.stringify(report,null,2)+'\n')
writeFileSync(resolve('build/strict-negative-nonproof-classification.json'),JSON.stringify(classification,null,2)+'\n')
console.log(JSON.stringify(report,null,2))
