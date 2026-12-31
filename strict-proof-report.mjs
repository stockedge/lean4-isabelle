import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {existsSync,mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs'
import {join,resolve} from 'node:path'
import {assertGeneratedDatatypeClosure} from './generated-datatype-closure.mjs'
import {surveyShardAssignments,balancedSurveyLayout,balancedSurveyShardCount} from './survey-sharding.mjs'
import {verifySessionEvidenceRecords} from './frontend-joint-coverage.mjs'

const root=resolve(process.argv[2]||'')
const scope=process.argv[3]
assert.ok(['focused','all'].includes(scope),'usage: node strict-proof-report.mjs ARTIFACT_ROOT focused|all')
const pinned='6be762c4573d467cf3159beda61a8e74cc269a36'
const dirs=readdirSync(root).filter(name=>/^proof-term-survey-[0-9]+$/.test(name))
  .sort((a,b)=>Number(a.slice('proof-term-survey-'.length))-Number(b.slice('proof-term-survey-'.length)))
assert.equal(dirs.length,scope==='all'?balancedSurveyShardCount:1,`expected ${scope==='all'?balancedSurveyShardCount:1} artifacts`)
const sha=value=>createHash('sha256').update(value).digest('hex')
const readJson=path=>JSON.parse(readFileSync(path,'utf8'))
const parseTheoryMarkers=theory=>{
  const accepted=[],rejected=[]
  const accept=/\(\* PROOF_TERM_ACCEPT ("(?:\\.|[^"\\])*") (l\d+) line (\d+) \*\)/g
  const reject=/\(\* PROOF_TERM_REJECT ("(?:\\.|[^"\\])*") ("(?:\\.|[^"\\])*") line (\d+) \*\)/g
  for(const m of theory.matchAll(accept))accepted.push({name:JSON.parse(m[1]),lemma:m[2],line:Number(m[3])})
  for(const m of theory.matchAll(reject))rejected.push({name:JSON.parse(m[1]),reason:JSON.parse(m[2]),line:Number(m[3])})
  return {accepted,rejected}
}
const lemmaBlocks=theory=>{
  const blocks=theory.replace(/\nend\s*$/,'\n').split(/(?=^lemma l\d+:)/m)
  blocks.shift()
  return new Map(blocks.map(block=>[block.match(/^lemma (l\d+):/m)?.[1],block]))
}
const mapName=line=>line.match(/^l\d+ (.+?) #\[/)?.[1]
const mapId=line=>line.match(/^(l\d+) /)?.[1]
const oracleAudit=(id,block)=>{
  const ranges=Array.from(block.matchAll(/^lemma (range_\d+_\d+):/gm),m=>m[1])
  const names=[id,...ranges].join(' ')
  const expected='ML \\<open>if null (Thm_Deps.all_oracles @{thms '+names+'}) then () else error "oracle dependency: '+id+'"\\<close>'
  assert.ok(block.trimEnd().endsWith('\n'+expected),`missing oracle guard for ${id}`)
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
  assert.equal(meta.inventorySha256,sha(bytes))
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
assert.equal(denominator,inventory.summary.declarations,'pinned inventory denominator')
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
let checked=0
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
    continue
  }
  const theory=readTheory(row,theoryName)
  assert.equal(sha(theory),evidence.theorySha256,row.file+' source theory changed')
  const markers=parseTheoryMarkers(theory)
  assert.deepEqual(evidence.markerAccepts,markers.accepted,row.file+' proof-term accept markers')
  assert.deepEqual(evidence.markerRejects,markers.rejected,row.file+' proof-term reject markers')
  assert.ok(evidence.valid,row.file+' invalid proof-term marker binding')
  assertGeneratedDatatypeClosure(theory,row.file+' '+theoryName)
  const blocks=lemmaBlocks(theory)
  const source=candidates.find(candidate=>candidate.file===row.file)
  for(const accepted of evidence.accepted){
    assert.ok(source?.candidates.some(([line,name])=>line===accepted.line&&name===accepted.name),
      row.file+' accept marker does not match pinned source inventory')
    const block=blocks.get(accepted.lemma)
    assert.ok(block,row.file+' accepted marker has no theorem body '+accepted.lemma)
    assert.equal(sha(block),accepted.bodySha256,row.file+' accepted body hash '+accepted.lemma)
    assert.doesNotMatch(block,/\bby\s+(?:assumption|auto|simp|blast|metis|meson|fastforce|force|linarith|presburger)\b/i,
      row.file+' accepted proof contains a generic Isabelle fallback '+accepted.lemma)
    const markerText=`(* PROOF_TERM_ACCEPT ${JSON.stringify(accepted.name)} ${accepted.lemma} line ${accepted.line} *)`
    assert.equal(block.split(/\r?\n/)[1]?.trim(),markerText,row.file+' accept marker is detached from its lemma')
    oracleAudit(accepted.lemma,block)
  }
  for(const accepted of evidence.accepted){
    const part=(row.parts||[]).find(part=>part.status==='batch-checked'&&
      lemmaBlocks(readTheory(row,part.name)).has(accepted.lemma))
    if(!part)continue
    if(!checkedSessionByBase.has(row._base))checkedSessionByBase.set(row._base,
      readFileSync(join(row._base,'session-evidence.jsonl'),'utf8').split(/\r?\n/).filter(Boolean).map(JSON.parse))
    const sessions=checkedSessionByBase.get(row._base)
    const partTheory=readTheory(row,part.name)
    const partMarkers=parseTheoryMarkers(partTheory)
    assert.ok(partMarkers.accepted.some(marker=>marker.name===accepted.name&&marker.lemma===accepted.lemma&&marker.line===accepted.line),
      row.file+' checked part lost its proof-term marker')
    assert.equal(sha(lemmaBlocks(partTheory).get(accepted.lemma)),accepted.bodySha256,
      row.file+' checked theorem body differs from accepted body')
    const session=sessions.find(item=>item.finished&&item.exitCode===0&&
      item.theories?.some(theoryRow=>theoryRow.name===part.name&&theoryRow.sha256===sha(readTheory(row,part.name))))
    assert.ok(session,row.file+' missing Isabelle replay evidence for '+accepted.lemma)
    const rootSnapshot=readJson(join(row._base,session.rootSnapshot))
    assert.equal(rootSnapshot.rootSha256,session.rootSha256,row.file+' Isabelle root provenance')
    assert.equal(sha(rootSnapshot.rootText),session.rootSha256,row.file+' Isabelle root hash')
    assert.ok(session.theories.every(theoryRow=>rootSnapshot.rootText.includes(theoryRow.name)),
      row.file+' Isabelle root does not contain recorded theories')
    const log=readFileSync(join(row._base,session.logPath),'utf8')
    assert.equal(sha(log),session.logSha256,row.file+' Isabelle log hash')
    assert.match(log,/Finished LeanSurvey\s*\(/,row.file+' incomplete Isabelle build')
    checked++
  }
}

const statusCounts={}
let accepted=0,rejected=0,unmarked=0
for(const row of rows){
  statusCounts[row.status]=(statusCounts[row.status]||0)+1
  const evidence=row.proofTermEvidence
  if(!evidence)continue
  accepted+=evidence.accepted.length
  rejected+=evidence.rejected.length
  unmarked+=evidence.unmarked.length
}
const selectedCandidates=selectedFiles.reduce((n,file)=>n+candidates.find(row=>row.file===file).candidates.length,0)
const report={schema:1,proofMode:'exact-proof-term-v1',upstreamCommit:pinned,
  sourceCommit:metadata[0].sourceCommit,workflowRunId:metadata[0].workflowRunId,
  workflowAttempt:metadata[0].workflowAttempt,bridgeSha256:metadata[0].bridgeSha256,scope,
  inventoryCandidates:denominator,selectedFiles:selectedFiles.length,selectedCandidates,
  exactProofTermsAccepted:accepted,exactProofTermsRejected:rejected,unmarkedSourceDeclarations:unmarked,
  exactProofTermsIsabelleChecked:checked,unverifiedInventoryCandidates:denominator-checked,statusCounts,
  files:rows.map(row=>({file:row.file,status:row.status,possibleDeclarations:row.possibleDeclarations,
    exactProofTermsAccepted:row.proofTermEvidence?.accepted.length||0,
    exactProofTermsRejected:row.proofTermEvidence?.rejected.length||0,
    unmarkedSourceDeclarations:row.proofTermEvidence?.unmarked.length||0}))}
mkdirSync('build',{recursive:true})
writeFileSync(resolve('build/proof-term-coverage.json'),JSON.stringify(report,null,2)+'\n')
console.log(JSON.stringify(report,null,2))
