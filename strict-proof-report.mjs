import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {existsSync,lstatSync,mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs'
import {join,resolve} from 'node:path'
import {assertGeneratedDatatypeClosure} from './generated-datatype-closure.mjs'
import {surveyShardAssignments,balancedSurveyLayout,balancedSurveyShardCount} from './survey-sharding.mjs'
import {verifySessionEvidenceRecords} from './frontend-joint-coverage.mjs'
import {assertAcceptedEvidence,assertInventoryBinding,assertOracleGuard,assertStrictInputProvenance,
  assertStrictInputProvenanceManifest,findCheckedReplay,proofHoleMarkerMatches,typedNonPropositionMarkerMatches,sourceMarkerMatches,
  sourceTheoryBackedMarkers,sourceTypeMarkersBacked} from './strict-proof-evidence.mjs'
import {readPinnedFixturesBytes} from './fixture.mjs'
import {exitPosition} from './parser-inventory.mjs'
import {usesVerifLakeProject} from './verif-survey.mjs'
import {rewriteSurveyExamples} from './survey-provenance.mjs'
import {buildPinnedNegativeNonproofAudit,proofHoleDependenciesFromNegativeInventory} from './pinned-negative-nonproof-audit.mjs'
import {verifyOfficialCtestJUnit} from './official-negative-fixture-evidence.mjs'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {assertInstalledLeanPreludeProvenance} from './strict-lean-source-provenance.mjs'
import {splitStrictProofTheory,strictCertificatePreambleFromTheory,STRICT_CERTIFICATE_THEORY_NAME,
  STRICT_CERTIFICATE_PREAMBLE_SHA256} from './strict-proof-split.mjs'
import {summarizeStrictAxiomDependencies} from './strict-axiom-dependencies.mjs'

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
const inputProvenanceByBase=new Map()
const sharedCertificatePreambleByBase=new Map()
const sharedCertificateRootShaByBase=new Map()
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
  assert.equal(meta.sourceProvenanceSchema,'strict-source-input-v1',
    `${dir}: missing strict source provenance schema`)
  assert.equal(meta.sourceProvenanceManifest,'source-input-provenance.jsonl',
    `${dir}: missing strict source provenance manifest`)
  assertInventoryBinding(meta,bytes)
  assert.match(meta.bridgeSha256,/^[a-f0-9]{64}$/)
  const sharedCertificatePath=join(base,'certificate-support',`${STRICT_CERTIFICATE_THEORY_NAME}.thy`)
  const sharedCertificateRootPath=join(base,'certificate-support','ROOT')
  if(meta.certificateSupport){
    const support=meta.certificateSupport
    assert.equal(support.name,STRICT_CERTIFICATE_THEORY_NAME,`${dir}: unexpected shared certificate theory name`)
    assert.equal(support.artifact,`certificate-support/${STRICT_CERTIFICATE_THEORY_NAME}.thy`,
      `${dir}: unsafe shared certificate artifact`)
    assert.equal(support.rootArtifact,'certificate-support/ROOT',`${dir}: unsafe shared certificate ROOT artifact`)
    assert.match(support.sha256,/^[a-f0-9]{64}$/,`${dir}: invalid shared certificate theory hash`)
    assert.match(support.rootSha256,/^[a-f0-9]{64}$/,`${dir}: invalid shared certificate ROOT hash`)
    assert.equal(support.preambleSha256,STRICT_CERTIFICATE_PREAMBLE_SHA256,
      `${dir}: shared certificate preamble hash differs from the reviewed checker`)
    assert.ok(lstatSync(sharedCertificatePath).isFile(),`${dir}: shared certificate theory is not a regular file`)
    const supportBytes=readFileSync(sharedCertificatePath)
    assert.equal(sha(supportBytes),support.sha256,`${dir}: shared certificate theory changed`)
    sharedCertificatePreambleByBase.set(base,strictCertificatePreambleFromTheory(supportBytes.toString('utf8')))
    const supportRootText=readFileSync(sharedCertificateRootPath,'utf8')
    assert.equal(supportRootText,`session LeanCertSupport = HOL +\n  theories\n    ${STRICT_CERTIFICATE_THEORY_NAME}\n`,
      `${dir}: shared certificate ROOT changed`)
    assert.equal(sha(supportRootText),support.rootSha256,`${dir}: shared certificate ROOT hash changed`)
    sharedCertificateRootShaByBase.set(base,support.rootSha256)
  }else assert.ok(!existsSync(sharedCertificatePath)&&!existsSync(sharedCertificateRootPath),
    `${dir}: unbound shared certificate theory artifact`)
  metadata.push(meta)
  const provenanceRows=readFileSync(join(base,meta.sourceProvenanceManifest),'utf8')
    .split(/\r?\n/).filter(Boolean).map(JSON.parse)
  const shardRows=readFileSync(join(base,'results.jsonl'),'utf8').split(/\r?\n/).filter(Boolean).map(JSON.parse)
  const provenanceByFile=assertStrictInputProvenanceManifest({schema:meta.sourceProvenanceSchema,
    manifestName:meta.sourceProvenanceManifest,manifestRows:provenanceRows,resultRows:shardRows})
  const expectedInputArtifacts=new Set([...provenanceByFile.values()]
    .filter(row=>row.inputStatus==='created').map(row=>row.inputArtifact))
  const storedInputArtifacts=new Set(readdirSync(base).filter(name=>/^source-input-.*\.lean$/.test(name)))
  assert.deepEqual([...storedInputArtifacts].sort(),[...expectedInputArtifacts].sort(),
    `${dir}: rewritten input artifact set differs from the provenance manifest`)
  inputProvenanceByBase.set(base,provenanceByFile)
  for(const row of shardRows){row._artifact=artifact;row._artifactDir=dir;row._base=base;row._metadata=meta;rows.push(row)}
  artifacts.push({dir,artifact,base,inventory})
}
assert.ok(metadata.every(meta=>meta.bridgeSha256===metadata[0].bridgeSha256),'mixed Bridge commits')
assert.ok(metadata.every(meta=>meta.sourceCommit===metadata[0].sourceCommit&&
  meta.workflowRunId===metadata[0].workflowRunId&&meta.workflowAttempt===metadata[0].workflowAttempt),
  'mixed workflow run provenance')
assert.equal(new Set(metadata.map(meta=>meta.sourceProvenanceSchema)).size,1,
  'mixed strict input provenance schemas')
const checkedInventory=readFileSync(resolve('build/inventory.json'))
assert.equal(sha(inventoryBytes),sha(checkedInventory),'artifact inventory does not match freshly audited pinned source')
const checkedBridgeBytes=readPinnedFixturesBytes(resolve('.'),['Bridge.lean'],metadata[0].sourceCommit).get('Bridge.lean')
assert.ok(checkedBridgeBytes,'checked out Bridge.lean is missing from its Git commit')
assert.equal(metadata[0].bridgeSha256,sha(checkedBridgeBytes),
  'artifact Bridge hash does not match checked out source commit')
if(process.env.GITHUB_SHA)assert.ok(metadata.every(meta=>meta.sourceCommit===process.env.GITHUB_SHA),'artifact came from another translator commit')
if(process.env.GITHUB_RUN_ID)assert.ok(metadata.every(meta=>String(meta.workflowRunId)===process.env.GITHUB_RUN_ID),
  'artifact came from another workflow run')
const inventory=JSON.parse(inventoryBytes.toString('utf8'))
const candidates=inventory.rows.filter(row=>row.candidates.length)
const denominator=candidates.reduce((n,row)=>n+row.candidates.length,0)
assert.equal(denominator,inventory.summary.all.declarations,'pinned inventory denominator')
const upstreamRoot=resolve(process.env.STRICT_UPSTREAM_ROOT||'upstream')
const pinnedSourceBytesByFile=readPinnedFixturesBytes(upstreamRoot,candidates.map(row=>row.file),pinned)
const negativeFixtureEvidencePath=resolve('reports/official-negative-fixtures-52661682127.json')
const negativeFixtureReportPath=resolve('reports/negative-suite-52661682127-results.json')
const negativeFixtureXmlPath=resolve('reports/negative-suite-52661682127-ctest-results.xml')
const negativeFixtures=readJson(negativeFixtureEvidencePath)
const negativeFixtureReportBytes=readFileSync(negativeFixtureReportPath)
const negativeFixtureXmlBytes=readFileSync(negativeFixtureXmlPath)
const negativeFixtureReport=JSON.parse(negativeFixtureReportBytes.toString('utf8'))
const negativeFixtureReportSha256=sha(negativeFixtureReportBytes)
const negativeFixtureXmlSha256=sha(negativeFixtureXmlBytes)
assert.equal(negativeFixtureReport.commit,pinned,'official negative-suite report must match pinned upstream')
assert.equal(negativeFixtureReport.status,'passed','official negative-suite CTest did not pass')
assert.ok(Array.isArray(negativeFixtures),'official negative-fixture evidence must be a JSON array')
for(const evidence of negativeFixtures){
  assert.equal(evidence.ctestRunId,'52661682127','fixture evidence came from another official CTest run')
  assert.equal(evidence.ctestReportSha256,negativeFixtureReportSha256,
    'fixture evidence is not bound to the checked-in official CTest report')
  assert.equal(evidence.ctestResultsXmlSha256,negativeFixtureXmlSha256,
    'fixture evidence is not bound to the checked-in official CTest JUnit result')
}
const negativeFixtureOutputs=verifyOfficialCtestJUnit(negativeFixtureXmlBytes.toString('utf8'),
  inventory.rows.filter(row=>row.file.startsWith('tests/elab_fail/')).map(row=>row.file),negativeFixtures)
for(const evidence of negativeFixtures)
  assert.equal(evidence.fixtureTestOutputSha256,sha(negativeFixtureOutputs.get(evidence.fixtureTestName)),
    `${evidence.file}:${evidence.line}: fixture output hash differs from official CTest JUnit`)
const expectedOutputPaths=negativeFixtures.map(evidence=>evidence.expectedOutputPath)
for(const [file,bytes] of readPinnedFixturesBytes(upstreamRoot,expectedOutputPaths,pinned))
  pinnedSourceBytesByFile.set(file,bytes)
const readSource=file=>{
  const bytes=pinnedSourceBytesByFile.get(file)
  assert.ok(bytes,`missing pinned Git source bytes for ${file}`)
  return bytes.toString('utf8')
}
const negativeInventory=readJson(resolve('reports/negative-inventory-52734356523.json'))
const proofHoleDependencies=proofHoleDependenciesFromNegativeInventory({inventory,negativeInventory,readSource})
const typedNonPropositions=[]
const sourceTypeMarkerDiagnostics=[]
for(const row of rows){
  const inventoryRow=candidates.find(item=>item.file===row.file)
  const sourceTypeMarkers=row.proofTermEvidence?.sourceTypes||[]
  for(const marker of sourceTypeMarkers){
    const candidate=inventoryRow?.candidates.find(([line])=>line===marker.line)
    if(!candidate||!sourceMarkerMatches({marker,candidates:inventoryRow.candidates,sourceText:readSource(row.file)})){
      sourceTypeMarkerDiagnostics.push({file:row.file,line:marker.line,name:marker.name,
        reason:`unbound source declaration type ${marker.name} line ${marker.line}`})
      continue
    }
    typedNonPropositions.push({file:row.file,line:marker.line,kind:candidate[1],
      upstreamCommit:pinned,candidateSourceSha256:sha(readSource(row.file)),
      schema:'pinned-explicit-example-result-v1',declarationName:marker.name,
      sourceTypeName:marker.constantName,exprSchema:marker.exprSchema,
      declarationTypeRawJson:marker.declarationTypeRawJson,constantName:marker.constantName,
      constantTypeRawJson:marker.constantTypeRawJson})
  }
}
const classification=buildPinnedNegativeNonproofAudit({inventory,upstreamCommit:pinned,readSource,
  proofHoleDependencies,typedNonPropositions,negativeFixtures})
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
for(const [base,provenanceByFile] of inputProvenanceByBase){
  for(const [file,provenance] of provenanceByFile){
    const row=rowByFile.get(file)
    assert.ok(row&&row._base===base,`${file}: input provenance manifest has no selected result row`)
    if(provenance.inputStatus==='created'){
      assert.ok(row.proofTermEvidence,`${file}: input artifact has no strict proof evidence record`)
      assert.deepEqual(row.proofTermEvidence.sourceProvenance,provenance,
        `${file}: result evidence differs from its input provenance manifest`)
    }else assert.equal(row.proofTermEvidence,undefined,
      `${file}: no-input row unexpectedly has strict proof evidence`)
  }
}

const checkedSessionByBase=new Map()
let checked=0,checkedSourceTermCertificates=0,acceptedReplaysWithoutSourceCertificates=0
const checkedSourceTermCertificatesByFile=new Map(),checkedProofTermsByFile=new Map()
const checkedProofKeys=new Set()
const validatedSourceTheoryFiles=new Set()
const diagnosticDeps=new Map(),diagnosticHeads=new Map()
const axiomDependencyMarkers=[]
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
    assert.ok(name===name.split(/[\\/]/).at(-1)||
      name===`certificate-support/${STRICT_CERTIFICATE_THEORY_NAME}.thy`,'unsafe session artifact path')
    return readFileSync(join(base,name))
  }
  verifySessionEvidenceRecords(records,{readArtifact,checkedParts,
    sharedTheoryNames:sharedCertificatePreambleByBase.has(base)?[STRICT_CERTIFICATE_THEORY_NAME]:[],
    sharedRootSha256:sharedCertificateRootShaByBase.get(base)})
  checkedSessionByBase.set(base,records)
}
function readTheory(row,name){
  assert.ok(name&&name===name.split(/[\\/]/).at(-1),'unsafe theory path')
  return readFileSync(join(row._base,`${name}.thy`),'utf8')
}
for(const row of rows){
  const evidence=row.proofTermEvidence
  const manifestProvenance=inputProvenanceByBase.get(row._base)?.get(row.file)
  if(evidence){
    assert.ok(manifestProvenance,`${row.file}: proof evidence is absent from the input provenance manifest`)
    assert.deepEqual(evidence.sourceProvenance,manifestProvenance,
      `${row.file}: proof evidence was removed from or differs from the input provenance manifest`)
  }else assert.equal(manifestProvenance?.inputStatus,'not-created',
    `${row.file}: input provenance is missing for a row without proof evidence`)
  const sourceRow=candidates.find(candidate=>candidate.file===row.file)
  assert.ok(sourceRow,`${row.file}: strict evidence is absent from pinned inventory`)
  const sourceBytes=pinnedSourceBytesByFile.get(row.file)
  assert.ok(sourceBytes,`${row.file}: pinned source bytes are missing`)
  const sourceText=sourceBytes.toString('utf8')
  assert.equal(manifestProvenance?.upstreamCommit,pinned,`${row.file}: manifest uses another upstream commit`)
  assert.equal(manifestProvenance?.inventorySha256,row._metadata.inventorySha256,
    `${row.file}: manifest uses another inventory`)
  assert.equal(manifestProvenance?.rawUpstreamSha256,sha(sourceBytes),
    `${row.file}: manifest raw hash differs from pinned Git blob`)
  assert.equal(manifestProvenance?.rawUpstreamByteLength,sourceBytes.length,
    `${row.file}: manifest raw byte length differs from pinned Git blob`)
  if(!evidence){
    const exit=exitPosition(sourceText)
    const expectedReachable=sourceRow.candidates.filter(([line])=>!exit||line<=exit.line)
    const expectedUnreachable=sourceRow.candidates.filter(([line])=>exit&&line>exit.line)
    assert.deepEqual((row.unreachable||[]).map(({line,kind})=>[line,kind]),expectedUnreachable,
      `${row.file}: unreachable candidates differ from pinned source`)
    if(row.file.startsWith('tests/elab_fail/'))
      assert.equal(manifestProvenance?.inputReason,'negative-suite',`${row.file}: invalid negative-suite omission`)
    else if(row.status==='strict-official-elab-uncovered')
      assert.equal(manifestProvenance?.inputReason,'official-elab-uncovered',`${row.file}: invalid official-elab omission`)
    else if(expectedReachable.length===0&&expectedUnreachable.length>0)
      assert.equal(manifestProvenance?.inputReason,'unreachable-after-exit',`${row.file}: invalid #exit omission`)
    else if(row.status==='lake-build-error'&&usesVerifLakeProject(row.file))
      assert.equal(manifestProvenance?.inputReason,'verif-build-error',`${row.file}: invalid Verif omission`)
    else assert.fail(`${row.file}: successful or unexplained row has no rewritten input evidence`)
    assert.ok(!row.mapping?.length,`${row.file}: theorem mapping has no strict proof-term evidence`)
    continue
  }
  assert.equal(evidence.mode,'exact-proof-term-v1',row.file)
  const exit=exitPosition(sourceText)
  const reachableCandidates=sourceRow.candidates.filter(([line])=>!exit||line<=exit.line)
  const expectedUnreachable=sourceRow.candidates.filter(([line])=>exit&&line>exit.line)
  assert.deepEqual((row.unreachable||[]).map(({line,kind})=>[line,kind]),expectedUnreachable,
    `${row.file}: unreachable candidates differ from pinned source`)
  const expectedInputBytes=Buffer.from(rewriteSurveyExamples(sourceBytes.toString('utf8'),reachableCandidates),'utf8')
  const provenance=evidence.sourceProvenance
  assert.ok(provenance&&typeof provenance.inputArtifact==='string',
    `${row.file}: strict source input artifact is missing`)
  assert.equal(provenance.inputArtifact,provenance.inputArtifact.split(/[\\/]/).at(-1),
    `${row.file}: unsafe strict source input artifact path`)
  const inputArtifactPath=join(row._base,provenance.inputArtifact)
  assert.ok(lstatSync(inputArtifactPath).isFile(),`${row.file}: rewritten input artifact is not a regular file`)
  const artifactBytes=readFileSync(inputArtifactPath)
  const sourceInputText=artifactBytes.toString('utf8')
  const hasModuleHeader=/^module\s*\r?$/m.test(sourceInputText)
  assertStrictInputProvenance({provenance,upstreamFile:row.file,upstreamCommit:pinned,
    inventorySha256:row._metadata.inventorySha256,inventorySourceSha256:sourceRow.sourceSha256,
    sourceBytes,expectedInputBytes,expectedCandidates:reachableCandidates,artifactBytes})
  const theoryName=evidence.sourceTheory||row.theory
  if(!theoryName){
    assert.equal(evidence.accepted.length,0,row.file+' accepted marker without theory')
    assert.equal(evidence.sourceTermCertificates?.length||0,0,row.file+' source certificate without theory')
    assert.equal(evidence.sourceTypes?.length||0,0,row.file+' source type marker without theory')
    mappedRejectsWithoutStoredTheory+=evidence.rejected.length
    rawRejectMarkersWithoutStoredTheory+=evidence.markerRejects?.length||0
    continue
  }
  const theory=readTheory(row,theoryName)
  assert.equal(sha(theory),evidence.theorySha256,row.file+' source theory changed')
  const markers=parseTheoryMarkers(theory)
  for(const marker of markers.rejected){
    if(marker.reason==='axiom-dependency'||marker.reason==='axiom-use-mismatch')axiomDependencyMarkers.push(marker)
    if(!Object.hasOwn(marker,'deps')){legacyMarkerCount++;continue}
    diagnosticMarkerCount++
    for(const dependency of marker.deps)countDiagnostic(diagnosticDeps,dependency)
    if(marker.head===null)nullHeadCount++
    else countDiagnostic(diagnosticHeads,marker.head)
  }
  assert.deepEqual(evidence.markerAccepts,markers.accepted,row.file+' proof-term accept markers')
  assert.deepEqual(evidence.markerRejects,markers.rejected,row.file+' proof-term reject markers')
  const sourceTypeBinding=sourceTypeMarkersBacked({evidence,theoryMarkers:markers,
    sourceCandidates:sourceRow.candidates,sourceText})
  for(const marker of sourceTypeBinding.unbound)sourceTypeMarkerDiagnostics.push({file:row.file,
    line:marker.line,name:marker.name,reason:`unbound source declaration type ${marker.name} line ${marker.line}`})
  assert.ok(evidence.valid,row.file+' invalid proof-term marker binding')
  const certificatePlan=splitStrictProofTheory(theory)
  assert.deepEqual(evidence.sourceTermCertificates||[],certificatePlan.certificates,
    row.file+' source-term certificate artifact binding')
  for(const certificate of certificatePlan.certificates){
    const equalityDependencies=certificate.dependencyEnvRawJson.filter(item=>
      item?.name==='Eq.symm'||item?.name==='Eq.trans')
    if(hasModuleHeader&&equalityDependencies.length){
      assert.ok(equalityDependencies.every(item=>item.kind==='recovered'||
        item.kind==='theorem'||item.kind==='definition'),
        row.file+' module-mode equality proof has invalid visible/recovered declaration evidence')
      assertInstalledLeanPreludeProvenance(row._metadata.leanSourceProvenance)
    }
    for(const dependency of certificate.dependencyEnvRawJson.filter(item=>item?.kind==='recovered')){
      assert.equal(dependency.sourceVersion,row._metadata.leanSourceProvenance.toolchain,
        row.file+' recovered declaration toolchain differs from runtime source inspection')
      assert.equal(dependency.sourceOrigin,'Init.Prelude',row.file+' recovered declaration source origin')
      assert.equal(dependency.sourceImportMode,'OLeanLevel.private',
        row.file+' recovered declaration was not produced by private deterministic reimport')
    }
    assert.ok(evidence.accepted.some(marker=>marker.name===certificate.name&&marker.line===certificate.line&&
      marker.lemma===certificate.lemma),row.file+' source certificate has no accepted strict proof-term marker')
  }
  validatedSourceTheoryFiles.add(row.file)
  assertGeneratedDatatypeClosure(theory,row.file+' '+theoryName)
  const blocks=lemmaBlocks(theory)
  const source=candidates.find(candidate=>candidate.file===row.file)
  for(const accepted of evidence.accepted){
    const block=blocks.get(accepted.lemma)
    assertAcceptedEvidence({accepted,sourceCandidates:source?.candidates||[],sourceText,block,sourceTheory:theory})
    oracleAudit(accepted.lemma,block)
  }
  for(const accepted of evidence.accepted){
    if(!checkedSessionByBase.has(row._base))checkedSessionByBase.set(row._base,
      readFileSync(join(row._base,'session-evidence.jsonl'),'utf8').split(/\r?\n/).filter(Boolean).map(JSON.parse))
    const replay=findCheckedReplay({accepted,parts:row.parts||[],
      readTheory:name=>readTheory(row,name),sessions:checkedSessionByBase.get(row._base),
      sharedCertificatePreamble:sharedCertificatePreambleByBase.get(row._base)})
    if(!replay)continue
    const {part,session,theory:partTheory}=replay
    const partMarkers=parseTheoryMarkers(partTheory)
    assert.ok(partMarkers.accepted.some(marker=>marker.name===accepted.name&&marker.lemma===accepted.lemma&&marker.line===accepted.line),
      row.file+' checked part lost its proof-term marker')
    const sourceCertificate=evidence.sourceTermCertificates?.find(certificate=>certificate.lemma===accepted.lemma)
    if(sourceCertificate){
      const partCertificates=splitStrictProofTheory(partTheory,{sharedCertificatePreamble:
        sharedCertificatePreambleByBase.get(row._base)}).certificates
      assert.ok(partCertificates.some(certificate=>JSON.stringify(certificate)===JSON.stringify(sourceCertificate)),
        row.file+' checked split lost or changed its source-term certificate')
      checkedSourceTermCertificates++
      checkedSourceTermCertificatesByFile.set(row.file,(checkedSourceTermCertificatesByFile.get(row.file)||0)+1)
    }else{
      acceptedReplaysWithoutSourceCertificates++
    }
    const rootSnapshot=readJson(join(row._base,session.rootSnapshot))
    assert.equal(rootSnapshot.rootSha256,session.rootSha256,row.file+' Isabelle root provenance')
    assert.equal(sha(rootSnapshot.rootText),session.rootSha256,row.file+' Isabelle root hash')
    assert.ok(session.theories.every(theoryRow=>rootSnapshot.rootText.includes(theoryRow.name)),
      row.file+' Isabelle root does not contain recorded theories')
    const log=readFileSync(join(row._base,session.logPath),'utf8')
    assert.equal(sha(log),session.logSha256,row.file+' Isabelle log hash')
    assert.ok(/Finished LeanSurvey\s*\(/.test(log)||
      (/^Session .+\/LeanSurvey(?:\s|$)/m.test(log)&&/^Finished at .+$/m.test(log)),
      row.file+' incomplete Isabelle build')
    checked++
    checkedProofTermsByFile.set(row.file,(checkedProofTermsByFile.get(row.file)||0)+1)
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
let verifiedNonProofRejections=0,verifiedKernelProofHoleRejections=0,
  verifiedTypedNonPropositionRejections=0,verifiedOfficialNegativeFixtureRejections=0,
  unclassifiedRejections=0,unverifiedAcceptances=0,unmarkedCandidates=0,unselectedCandidates=0
const selectedSourceByFile=new Map()
for(const file of selectedFiles){
  const sourceBytes=pinnedSourceBytesByFile.get(file)
  assert.ok(sourceBytes,`missing pinned Git source bytes for selected file ${file}`)
  selectedSourceByFile.set(file,sourceBytes.toString('utf8'))
}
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
  const typedEvidence=candidate.evidence.find(item=>item.kind==='typed-non-proposition')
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
    if(candidate.classification==='typed-non-proposition'&&
       !typedNonPropositionMarkerMatches({marker:rejectedMarker,evidence:typedEvidence}))
      rejectedMarker=null
    if(rejectedMarker&&candidate.classification!=='unclassified'&&candidate.evidence.length>0){
      verifiedNonProofRejections++
      if(candidate.classification==='kernel-proof-hole-dependency')verifiedKernelProofHoleRejections++
      else if(candidate.classification==='typed-non-proposition')verifiedTypedNonPropositionRejections++
      else if(candidate.classification==='official-negative-fixture')verifiedOfficialNegativeFixtureRejections++
      else throw Error(`unknown verified non-proof classification: ${candidate.classification}`)
    }else unclassifiedRejections++
  }else unmarkedCandidates++
}
const matchedMarkerCount=[...matchedMarkersByFile.values()].reduce((total,markers)=>
  total+markers.accepted.length+markers.rejected.length,0)
const unmatchedStrictMarkers=rawAcceptedMarkers+rawRejectedMarkers-matchedMarkerCount
const unclassifiedInventoryCandidates=unverifiedAcceptances+unclassifiedRejections+unmarkedCandidates+unselectedCandidates
assert.equal(verifiedNonProofRejections,verifiedKernelProofHoleRejections+
  verifiedTypedNonPropositionRejections+verifiedOfficialNegativeFixtureRejections,
  'verified non-proof rejection categories do not sum to their total')
const sourceTermCertificatesAccepted=rows.reduce((count,row)=>count+(row.proofTermEvidence?.sourceTermCertificates?.length||0),0)
assert.ok(sourceTermCertificatesAccepted<=accepted,'source-term certificates cannot exceed strict acceptances')
assert.ok(checkedSourceTermCertificates<=checked,'source-term certificates cannot exceed Isabelle-checked strict acceptances')
const report={schema:1,proofMode:'exact-proof-term-v1',upstreamCommit:pinned,
  sourceCommit:metadata[0].sourceCommit,workflowRunId:metadata[0].workflowRunId,
  workflowAttempt:metadata[0].workflowAttempt,bridgeSha256:metadata[0].bridgeSha256,
  sourceProvenanceSchema:metadata[0].sourceProvenanceSchema??null,scope,
  inventoryCandidates:denominator,selectedFiles:selectedFiles.length,selectedCandidates,
  exactProofTermsAccepted:accepted,exactProofTermsRejected:rejected,unmatchedStrictMarkers,
  acceptedReplaysWithoutSourceCertificates,
  sourceTermCertificatesAccepted,sourceTermCertificatesIsabelleChecked:checkedSourceTermCertificates,
  sourceTermCertificatesNotIsabelleChecked:sourceTermCertificatesAccepted-checkedSourceTermCertificates,
  sourceTypeMarkerDiagnostics,
  sourceTermCertificatesAreSubset:true,
  strictRejectionDiagnostics:{markersWithStructuredTail:diagnosticMarkerCount,legacyMarkers:legacyMarkerCount,
    rawRejectMarkerCount:rawRejectedMarkers,rejectRecordsWithoutStoredTheory:mappedRejectsWithoutStoredTheory,
    rawRejectMarkersWithoutStoredTheory,unboundRejectMarkers:rawRejectMarkersWithoutStoredTheory-mappedRejectsWithoutStoredTheory,
    nullHeadCount,dependencies:Object.fromEntries([...diagnosticDeps].sort(([left],[right])=>left<right?-1:left>right?1:0)),
    heads:Object.fromEntries([...diagnosticHeads].sort(([left],[right])=>left<right?-1:left>right?1:0)),
    axiomOrigins:summarizeStrictAxiomDependencies(axiomDependencyMarkers)},
  verifiedNonProofRejections,verifiedKernelProofHoleRejections,verifiedTypedNonPropositionRejections,
  verifiedOfficialNegativeFixtureRejections,unclassifiedRejections,unmarkedSourceDeclarations:unmarkedCandidates,
  exactProofTermsIsabelleChecked:checked,acceptedProofTermsNotIsabelleChecked:unverifiedAcceptances,
  unclassifiedInventoryCandidates,unverifiedInventoryCandidates:denominator-checked,
  nonProofClassification:{schemaVersion:classification.schemaVersion,candidateCount:classification.candidateCount,
    counts:classification.counts,classificationDigest:classification.classificationDigest,
    fullyClassified:classification.fullyClassified,proofCredit:0,coverageAdjustment:0},statusCounts,
  files:rows.map(row=>({file:row.file,status:row.status,possibleDeclarations:row.possibleDeclarations,
    ...(inputProvenanceByBase.get(row._base)?.get(row.file)?{sourceProvenance:{
      ...inputProvenanceByBase.get(row._base).get(row.file),
      ...(inputProvenanceByBase.get(row._base).get(row.file).inputStatus==='created'?{
        inputArtifactPath:`${row._artifactDir}/proof-term-survey/survey/${inputProvenanceByBase.get(row._base).get(row.file).inputArtifact}`}: {})}}:{}),
    exactProofTermsAccepted:row.proofTermEvidence?.accepted.length||0,
    exactProofTermsRejected:row.proofTermEvidence?.rejected.length||0,
    sourceTermCertificatesAccepted:row.proofTermEvidence?.sourceTermCertificates?.length||0,
    exactProofTermsIsabelleChecked:checkedProofTermsByFile.get(row.file)||0,
    acceptedProofTermsNotIsabelleChecked:(row.proofTermEvidence?.accepted.length||0)-(checkedProofTermsByFile.get(row.file)||0),
    sourceTermCertificatesIsabelleChecked:checkedSourceTermCertificatesByFile.get(row.file)||0,
    sourceTermCertificatesNotIsabelleChecked:(row.proofTermEvidence?.sourceTermCertificates?.length||0)-
      (checkedSourceTermCertificatesByFile.get(row.file)||0),
    acceptedReplaysWithoutSourceCertificates:(checkedProofTermsByFile.get(row.file)||0)-
      (checkedSourceTermCertificatesByFile.get(row.file)||0),
    unmarkedSourceDeclarations:row.proofTermEvidence?.unmarked.length||0}))}
mkdirSync('build',{recursive:true})
writeFileSync(resolve('build/proof-term-coverage.json'),JSON.stringify(report,null,2)+'\n')
writeFileSync(resolve('build/strict-negative-nonproof-classification.json'),JSON.stringify(classification,null,2)+'\n')
console.log(JSON.stringify(report,null,2))
