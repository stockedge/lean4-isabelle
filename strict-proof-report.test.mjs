import test from 'node:test'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {assertAcceptedEvidence,assertCompleteCoverage,assertInventoryBinding,assertOracleGuard,
  assertEmittedProofGrammar,assertStrictInputProvenance,assertStrictInputProvenanceManifest,findCheckedReplay,
  proofHoleMarkerMatches,sourceMarkerMatches,sourceTheoryBackedMarkers,sourceTypeMarkersBacked} from './strict-proof-evidence.mjs'
import {rewriteSurveyExamples} from './survey-provenance.mjs'
import {assertInstalledLeanPreludeProvenance,pinnedLeanPreludeSource} from './strict-lean-source-provenance.mjs'

const sha=value=>createHash('sha256').update(value).digest('hex')
const accepted={name:'identity',line:7,lemma:'l0'}
const marker=`(* PROOF_TERM_ACCEPT "identity" l0 line 7 *)`
const block=`lemma l0: "P ⟹ P"\n${marker}\n  by (rule H0)\n`
const bound={...accepted,bodySha256:sha(block)}
const sourceText='\n\n\n\n\n\ntheorem identity : P := h\n'
const readTheory=()=>`theory Part imports Main begin\n${block}end\n`

test('strict report requires a source-line marker tied to the pinned inventory',()=>{
  assertAcceptedEvidence({accepted:bound,sourceCandidates:[[7,'theorem']],sourceText,block})
  assert.throws(()=>assertAcceptedEvidence({accepted:bound,sourceCandidates:[[7,'theorem']],
    sourceText:sourceText.replace('theorem identity','theorem other'),block}),/pinned source inventory/)
})

test('runtime Lean source evidence distinguishes observed bytes from the pinned Prelude hash',()=>{
  const provenance={schema:'installed-lean-source-v1',toolchain:pinnedLeanPreludeSource.toolchain,binaryVersion:'4.37.1',
    sourcePath:pinnedLeanPreludeSource.sourcePath,observedSha256:pinnedLeanPreludeSource.sourceSha256,
    pinnedSha256:pinnedLeanPreludeSource.sourceSha256,byteLength:1}
  assert.equal(assertInstalledLeanPreludeProvenance(provenance),provenance)
  assert.throws(()=>assertInstalledLeanPreludeProvenance({...provenance,observedSha256:'0'.repeat(64)}),
    /installed Lean source bytes do not match/)
  assert.throws(()=>assertInstalledLeanPreludeProvenance({...provenance,pinnedSha256:'0'.repeat(64)}),
    /Expected values to be strictly equal/)
})

test('same-line inventory candidates are ambiguous and receive no marker credit',()=>{
  assert.equal(sourceMarkerMatches({marker:accepted,candidates:[[7,'theorem'],[7,'example']],sourceText}),false)
  assert.equal(sourceMarkerMatches({marker:accepted,candidates:[[7,'theorem']],sourceText}),true)
})

test('example markers use the exact inventory ordinal and private names use the ReplayInput prefix',()=>{
  const examples=[[4,'example'],[9,'example']]
  assert.equal(sourceMarkerMatches({marker:{name:'SurveyExample1',line:4},candidates:examples,sourceText}),true)
  assert.equal(sourceMarkerMatches({marker:{name:'SurveyExample2',line:9},candidates:examples,sourceText}),true)
  assert.equal(sourceMarkerMatches({marker:{name:'SurveyExample1',line:9},candidates:examples,sourceText}),false)
  assert.equal(sourceMarkerMatches({marker:{name:'notAnExample',line:4},candidates:examples,sourceText}),false)
  const privateSource='\n\n\n\n\n\nprivate theorem identity : P := h\n'
  assert.equal(sourceMarkerMatches({marker:{name:'_private.ReplayInput.0.identity',line:7},
    candidates:[[7,'theorem']],sourceText:privateSource}),true)
  assert.equal(sourceMarkerMatches({marker:{name:'_private.Other.0.identity',line:7},
    candidates:[[7,'theorem']],sourceText:privateSource}),false)
})

test('source names match exact root, universe, namespace, and guillemet syntax',()=>{
  const cases=[
    {line:'theorem universeName.{u, v} (h : P) : P := h',name:'universeName'},
    {line:'theorem _root_.List.rootName (h : P) : P := h',name:'List.rootName'},
    {line:'theorem «name with spaces» (h : P) : P := h',name:'«name with spaces»'},
    {line:'theorem «A.B» (h : P) : P := h',name:'«A.B»'},
    {line:'theorem «123».foo (h : P) : P := h',name:'«123».foo'},
  ]
  for(const {line,name} of cases){
    const sourceText=`${line}\n`
    assert.equal(sourceMarkerMatches({marker:{name,line:1},candidates:[[1,'theorem']],sourceText}),true,line)
  }
  const universeSource='theorem universeName.{u, v} (h : P) : P := h\n'
  assert.equal(sourceMarkerMatches({marker:{name:'other.universeName',line:1},candidates:[[1,'theorem']],sourceText:universeSource}),false)
  for(const name of ['universeName2','Other.List.rootName','name','name with spaces','A.B','_root_.Other.List.rootName']){
    const line=name.includes('name with spaces')?'theorem «name with spaces» (h : P) : P := h\n':
      name==='A.B'?'theorem «A.B» (h : P) : P := h\n':
      name.includes('List.')||name.includes('rootName')?'theorem _root_.List.rootName (h : P) : P := h\n':'theorem universeName.{u, v} (h : P) : P := h\n'
    assert.equal(sourceMarkerMatches({marker:{name,line:1},candidates:[[1,'theorem']],sourceText:line}),false,name)
  }
  assert.equal(sourceMarkerMatches({marker:{name:'universeName.{u}',line:1},candidates:[[1,'theorem']],sourceText:universeSource}),false)
  const quotedNamespace='namespace «A.B» -- a dotted single-component namespace\ntheorem foo : P := h\nend «A.B»\n'
  assert.equal(sourceMarkerMatches({marker:{name:'«A.B».foo',line:2},candidates:[[2,'theorem']],sourceText:quotedNamespace}),true)
  assert.equal(sourceMarkerMatches({marker:{name:'A.B.foo',line:2},candidates:[[2,'theorem']],sourceText:quotedNamespace}),false)
  const namespaceSource='namespace Alpha\ntheorem beta : P := h\nend Alpha\n'
  assert.equal(sourceMarkerMatches({marker:{name:'Alpha.beta',line:2},candidates:[[2,'theorem']],sourceText:namespaceSource}),true)
  assert.equal(sourceMarkerMatches({marker:{name:'Other.Alpha.beta',line:2},candidates:[[2,'theorem']],sourceText:namespaceSource}),false)
})

test('bare theorem binders preserve the exact declaration-name boundary',()=>{
  const sourceText='def f3 x y := x + y + 1\ntheorem f3eq x y : f3 x y = x + y + 1 := rfl\n'
  const candidates=[[2,'theorem']]
  assert.equal(sourceMarkerMatches({marker:{name:'f3eq',line:2},candidates,sourceText}),true)
  for(const name of ['f3','f3eq.other','Other.f3eq','f3eq2'])
    assert.equal(sourceMarkerMatches({marker:{name,line:2},candidates,sourceText}),false,name)
})

test('module declarations are private by default except in public sections',()=>{
  const sourceText=[
    'module',
    'theorem secret : P := h',
    'public theorem explicitPublic : P := h',
    'public section',
    'theorem sectionPublic : P := h',
    'private section',
    'theorem sectionPrivate : P := h',
  ].join('\n')+'\n'
  const candidates=[[2,'theorem'],[3,'theorem'],[5,'theorem'],[7,'theorem']]
  const marker=(name,line)=>sourceMarkerMatches({marker:{name,line},candidates,sourceText})
  assert.equal(marker('_private.ReplayInput.0.secret',2),true)
  assert.equal(marker('secret',2),false)
  assert.equal(marker('explicitPublic',3),true)
  assert.equal(marker('_private.ReplayInput.1.explicitPublic',3),false)
  assert.equal(marker('sectionPublic',5),true)
  assert.equal(marker('_private.ReplayInput.2.sectionPrivate',7),true)
})

test('module visibility follows attributed sections and ignores comments',()=>{
  const sourceText=[
    'module',
    '/- public section -/',
    'theorem hidden : P := h',
    '@[expose] public section -- explanatory comment',
    'theorem visible : P := h',
    'end',
    'theorem hiddenAgain : P := h',
    '-- public section',
    'public',
    'theorem previousLinePublic : P := h',
  ].join('\n')+'\n'
  const candidates=[[3,'theorem'],[5,'theorem'],[7,'theorem'],[10,'theorem']]
  const marker=(name,line)=>sourceMarkerMatches({marker:{name,line},candidates,sourceText})
  assert.equal(marker('_private.ReplayInput.0.hidden',3),true)
  assert.equal(marker('hidden',3),false)
  assert.equal(marker('visible',5),true)
  assert.equal(marker('_private.ReplayInput.1.hiddenAgain',7),true)
  assert.equal(marker('hiddenAgain',7),false)
  assert.equal(marker('previousLinePublic',10),true)
  assert.equal(marker('_private.ReplayInput.2.previousLinePublic',10),false)
})

test('sorryAx classification requires the exact proof-hole rejection marker',()=>{
  const evidence={declarationName:'identity'}
  assert.equal(proofHoleMarkerMatches({marker:{name:'identity',reason:'proof-hole'},evidence}),true)
  assert.equal(proofHoleMarkerMatches({marker:{name:'identity',reason:'axiom-dependency'},evidence}),false)
  assert.equal(proofHoleMarkerMatches({marker:{name:'other',reason:'proof-hole'},evidence}),false)
})

test('marker-mismatch rows without a stored source theory receive no rejection credit',()=>{
  const marker={name:'identity',reason:'proof-hole',line:7,deps:['sorryAx'],head:'sorryAx'}
  const evidence={valid:false,markerAccepts:[],markerRejects:[marker],
    rejected:[{...marker}]}
  assert.deepEqual(sourceTheoryBackedMarkers({evidence,sourceTheoryValid:false}),
    {accepted:[],rejected:[]})
  assert.throws(()=>sourceTheoryBackedMarkers({evidence,sourceTheoryValid:true}),
    /invalid strict marker binding/)
  const valid={...evidence,valid:true}
  assert.deepEqual(sourceTheoryBackedMarkers({evidence:valid,sourceTheoryValid:true}),
    {accepted:[],rejected:[marker]})
  assert.throws(()=>sourceTheoryBackedMarkers({evidence:{...valid,rejected:[]},sourceTheoryValid:true}),
    /projected rejects differ/)
})

test('source declaration type evidence must match stored theory markers, while invalid extras retain diagnostics',()=>{
  const source=`\nexample : Nat := 1\n`
  const valid={name:'SurveyExample1',line:2,exprSchema:'strict-raw-expr-v1',
    declarationTypeRawJson:'{"kind":"const","name":"Nat","levels":[]}',
    constantName:'Nat',constantTypeRawJson:'{"kind":"sort","level":{"kind":"succ","of":{"kind":"zero"}}}'}
  const candidates=[[2,'example']]
  const evidence={sourceTypes:[valid],issues:[]}
  assert.deepEqual(sourceTypeMarkersBacked({evidence,theoryMarkers:{sourceTypes:[valid]},
    sourceCandidates:candidates,sourceText:source}),{bound:[valid],unbound:[]})
  assert.throws(()=>sourceTypeMarkersBacked({evidence,theoryMarkers:{sourceTypes:[]},
    sourceCandidates:candidates,sourceText:source}),/differ from stored theory/)
  const changed={...valid,declarationTypeRawJson:'{"kind":"const","name":"Bool","levels":[]}'}
  assert.throws(()=>sourceTypeMarkersBacked({evidence,theoryMarkers:{sourceTypes:[changed]},
    sourceCandidates:candidates,sourceText:source}),/differ from stored theory/)
  const extra={...valid,name:'SurveyExample9',line:99}
  const extraEvidence={sourceTypes:[],issues:['unbound source declaration type SurveyExample9 line 99']}
  assert.deepEqual(sourceTypeMarkersBacked({evidence:extraEvidence,theoryMarkers:{sourceTypes:[extra]},
    sourceCandidates:candidates,sourceText:source}),{bound:[],unbound:[extra]})
  assert.throws(()=>sourceTypeMarkersBacked({evidence:{sourceTypes:[],issues:[]},
    theoryMarkers:{sourceTypes:[extra]},sourceCandidates:candidates,sourceText:source}),
    /without an explicit diagnostic/)
})

test('rejection and source-type markers cannot appear in an emitted proof body',()=>{
  const typeMarker='(* SOURCE_DECL_TYPE "SurveyExample2" line 9 expr-schema strict-raw-expr-v1 declaration-type-raw-json "{\\"kind\\":\\"const\\",\\"name\\":\\"Nat\\",\\"levels\\":[]}" constant-name "Nat" constant-type-raw-json "{\\"kind\\":\\"sort\\",\\"level\\":{\\"kind\\":\\"succ\\",\\"of\\":{\\"kind\\":\\"zero\\"}}}" *)'
  const rejectMarker='(* PROOF_TERM_REJECT "SurveyExample2" "unsupported-strict-goal-type" line 9 *)'
  const block=`lemma l0: "True"\n  by (rule TrueI)\n${typeMarker}\n${rejectMarker}\n`
  assert.throws(()=>assertEmittedProofGrammar(block),/unrecognized strict emitted proof command/)
})

test('strict report rejects a missing or detached acceptance marker',()=>{
  const noMarker=`lemma l0: "P ⟹ P"\n  by (rule H0)\n`
  assert.throws(()=>assertAcceptedEvidence({accepted:bound,sourceCandidates:[[7,'theorem']],sourceText,block:noMarker}),/body changed|detached/)
})

test('strict report rejects a marker paired with a generic auto proof',()=>{
  for(const tactic of ['by simp','by (auto)','apply simp','by (rule H0 | simp)']){
    const forged=block.replace('by (rule H0)',tactic)
    assert.throws(()=>assertAcceptedEvidence({accepted:{...bound,bodySha256:sha(forged)},
      sourceCandidates:[[7,'theorem']],sourceText,block:forged}),/generic Isabelle fallback|unrecognized strict emitted proof command/)
  }
})

test('strict grammar ignores audit words inside quoted propositions',()=>{
  const quoted=`lemma l0: "P \\<and> \"sorry\""\n${marker}\n  by (rule H0)\n`
  assert.doesNotThrow(()=>assertAcceptedEvidence({accepted:{...bound,bodySha256:sha(quoted)},
    sourceCandidates:[[7,'theorem']],sourceText,block:quoted}))
})

test('oracle guard remains tied to an accepted lemma when later rejects follow',()=>{
  const guard='ML \\<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\\<close>'
  assert.doesNotThrow(()=>assertOracleGuard('l0',block+guard+'\n(* PROOF_TERM_REJECT "other" "unsupported" line 8 *)\n'))
  assert.throws(()=>assertOracleGuard('l0',block+guard+'\nby simp\n'),/non-marker content follows oracle guard/)
  assert.throws(()=>assertOracleGuard('l0',block),/missing or duplicate oracle guard/)
})

test('strict grammar accepts named implication and equality facts, then rejects nested fallback',()=>{
  const samples=[
    `by (rule mp[OF H0 H1])`,
    `proof -\n  have strict_mp_premise: "P"\n    by (rule H1)\n  show "Q" by (rule mp[OF H0 strict_mp_premise])\nqed`,
    `proof -\n  have strict_eq_premise: "a = b"\n    by (rule H0)\n  show "b = a" by (rule HOL.sym[OF strict_eq_premise])\nqed`,
    `proof -\n  have strict_eq_first: "a = b"\n    by (rule H0)\n  have strict_eq_second: "b = c"\n    by (rule H1)\n  show "a = c" by (rule HOL.trans[OF strict_eq_first strict_eq_second])\nqed`,
    `proof -\n  have strict_eq_premise: "a = b"\n    by (rule H0)\n  show "f a = f b" by (rule arg_cong[OF strict_eq_premise])\nqed`
  ]
  for(const proof of samples){
    const sampleBlock=`lemma l0: "P"\n${marker}\n  ${proof.replace(/\n/g,'\n  ')}\n`
    assert.doesNotThrow(()=>assertAcceptedEvidence({accepted:{...bound,bodySha256:sha(sampleBlock)},
      sourceCandidates:[[7,'theorem']],sourceText,block:sampleBlock}))
  }
  const nested=`proof -\n  have strict_eq_premise: "a = b"\n    by (rule H0)\n  show "b = a" by (rule HOL.sym[OF strict_eq_premise] | simp)\nqed`
  const forged=`lemma l0: "P"\n${marker}\n  ${nested.replace(/\n/g,'\n  ')}\n`
  assert.throws(()=>assertAcceptedEvidence({accepted:{...bound,bodySha256:sha(forged)},
    sourceCandidates:[[7,'theorem']],sourceText,block:forged}),/unrecognized strict emitted proof command/)
})

test('strict grammar allows one leading Let_def conversion only before an exact child proof',()=>{
  const valid=`lemma l0: "P"
${marker}
  proof -
    show "P"
      unfolding Let_def
      by (rule TrueI)
  qed
`
  assert.doesNotThrow(()=>assertAcceptedEvidence({accepted:{...bound,bodySha256:sha(valid)},
    sourceCandidates:[[7,'theorem']],sourceText,block:valid}))
  for(const proof of [
    `proof -\n  have strict_eq_premise: "P"\n    unfolding Let_def\n    by (rule H0)\nqed`,
    `proof -\n  show "P"\n    unfolding Let_def\n    by simp\nqed`,
    `proof -\n  show "P"\n    unfolding Let_def\n    by (rule TrueI)\n  show "P"\n    unfolding Let_def\n    by (rule TrueI)\nqed`
  ]){
    const forged=`lemma l0: "P"\n${marker}\n  ${proof.replace(/\n/g,'\n  ')}\n`
    assert.throws(()=>assertAcceptedEvidence({accepted:{...bound,bodySha256:sha(forged)},
      sourceCandidates:[[7,'theorem']],sourceText,block:forged}),/Let_def|unrecognized strict emitted proof command|generic Isabelle fallback/)
  }
})

test('strict report binds acceptance to a checked part and completed session',()=>{
  const part={name:'Part',status:'batch-checked'}
  const theory=readTheory()
  const session={finished:true,exitCode:0,theories:[{name:'Part',sha256:sha(theory)}]}
  const replay=findCheckedReplay({accepted:bound,parts:[part],readTheory,sessions:[session]})
  assert.equal(replay.part,part)
  assert.equal(replay.session,session)
  assert.equal(findCheckedReplay({accepted:bound,parts:[],readTheory,sessions:[session]}),null,
    'zero checked parts must never earn credit')
  assert.throws(()=>findCheckedReplay({accepted:bound,parts:[part],readTheory,sessions:[]}),/missing successful Isabelle replay/)
})

test('strict report rejects a mismatched pinned inventory hash',()=>{
  const bytes=Buffer.from('{"pinned":true}')
  assertInventoryBinding({inventorySha256:sha(bytes)},bytes)
  assert.throws(()=>assertInventoryBinding({inventorySha256:sha(Buffer.from('other'))},bytes),/wrong source inventory hash/)
})

test('strict proof evidence binds raw upstream bytes and the exact rewritten input artifact',()=>{
  const sourceBytes=Buffer.from('example : True := by trivial\n','utf8')
  const rewrittenInputBytes=Buffer.from(rewriteSurveyExamples(sourceBytes.toString('utf8'),[[1,'example']]),'utf8')
  const artifactBytes=Buffer.from(rewrittenInputBytes)
  const inventorySha256=sha(Buffer.from('pinned-inventory'))
  const provenance={schema:'strict-source-input-v1',upstreamFile:'tests/elab/provenance.lean',
    upstreamCommit:'pinned-commit',inventorySha256,rawUpstreamSha256:sha(sourceBytes),
    rawUpstreamByteLength:sourceBytes.length,inputStatus:'created',inputReason:null,
    rewrittenCandidates:[[1,'example']],inputArtifact:'source-input-4.lean',
    rewrittenInputSha256:sha(rewrittenInputBytes),rewrittenInputByteLength:rewrittenInputBytes.length}
  const valid={provenance,upstreamFile:provenance.upstreamFile,upstreamCommit:provenance.upstreamCommit,
    inventorySha256,inventorySourceSha256:sha(sourceBytes),sourceBytes,
    expectedInputBytes:rewrittenInputBytes,expectedCandidates:[[1,'example']],artifactBytes}
  assert.doesNotThrow(()=>assertStrictInputProvenance(valid))
  assert.throws(()=>assertStrictInputProvenance({...valid,
    sourceBytes:Buffer.from(sourceBytes.toString('utf8').replace('trivial','True.intro'),'utf8')}),
    /raw upstream source bytes changed/)
  assert.throws(()=>assertStrictInputProvenance({...valid,
    artifactBytes:Buffer.from(rewrittenInputBytes.toString('utf8').replace('SurveyExample1','SurveyExample2'),'utf8')}),
    /stored rewritten Lean input bytes differ/)
  const substitutedBytes=Buffer.from(rewrittenInputBytes.toString('utf8').replace('SurveyExample1','SurveyExample2'),'utf8')
  assert.throws(()=>assertStrictInputProvenance({...valid,
    provenance:{...provenance,rewrittenInputSha256:sha(substitutedBytes),rewrittenInputByteLength:substitutedBytes.length},
    artifactBytes:substitutedBytes}),/exact pinned-source rewrite/)
  assert.throws(()=>assertStrictInputProvenance({...valid,
    inventorySha256:sha(Buffer.from('substituted-inventory'))}),/another pinned inventory/)
})

test('strict report cannot drop the provenance schema, manifest entry, or proof evidence',()=>{
  const provenance={schema:'strict-source-input-v1',upstreamFile:'tests/elab/provenance.lean',
    upstreamCommit:'pinned-commit',inventorySha256:sha(Buffer.from('inventory')),
    rawUpstreamSha256:sha(Buffer.from('source')),rawUpstreamByteLength:6,inputStatus:'created',inputReason:null,
    rewrittenCandidates:[[1,'example']],inputArtifact:'source-input-4.lean',
    rewrittenInputSha256:sha(Buffer.from('rewritten')),rewrittenInputByteLength:9}
  const noInput={schema:'strict-source-input-v1',upstreamFile:'tests/elab/no-input.lean',
    upstreamCommit:'pinned-commit',inventorySha256:provenance.inventorySha256,
    rawUpstreamSha256:sha(Buffer.from('no input')),rawUpstreamByteLength:8,inputStatus:'not-created',
    inputReason:'negative-suite',rewrittenCandidates:[],inputArtifact:null,rewrittenInputSha256:null,
    rewrittenInputByteLength:null}
  const manifestRows=[provenance,noInput]
  const resultRows=[{file:provenance.upstreamFile,proofTermEvidence:{sourceProvenance:provenance}}]
  resultRows.push({file:noInput.upstreamFile,status:'negative-suite'})
  assert.doesNotThrow(()=>assertStrictInputProvenanceManifest({schema:'strict-source-input-v1',
    manifestName:'source-input-provenance.jsonl',manifestRows,resultRows}))
  assert.throws(()=>assertStrictInputProvenanceManifest({schema:undefined,
    manifestName:'source-input-provenance.jsonl',manifestRows,resultRows}),/missing strict source provenance schema/)
  assert.throws(()=>assertStrictInputProvenanceManifest({schema:'strict-source-input-v1',
    manifestName:'source-input-provenance.jsonl',manifestRows,resultRows:[{file:provenance.upstreamFile}]}),
    /proof evidence was removed/)
  assert.throws(()=>assertStrictInputProvenanceManifest({schema:'strict-source-input-v1',
    manifestName:'source-input-provenance.jsonl',manifestRows:[],resultRows}),
    /proof evidence (?:was removed|exists without)/)
  assert.throws(()=>assertStrictInputProvenanceManifest({schema:'strict-source-input-v1',
    manifestName:'source-input-provenance.jsonl',manifestRows,resultRows:[]}),
    /no selected result row/)
  assert.throws(()=>assertStrictInputProvenanceManifest({schema:'strict-source-input-v1',
    manifestName:'source-input-provenance.jsonl',manifestRows,resultRows:[resultRows[0],
      {file:noInput.upstreamFile,proofTermEvidence:{}}]}),/without a rewritten Lean input/)
  assert.doesNotThrow(()=>assertStrictInputProvenanceManifest({schema:'strict-source-input-v1',
    manifestName:'source-input-provenance.jsonl',manifestRows:[],resultRows:[{file:'tests/elab/no-input.lean'}]}))
})

test('full-scope gate separates complete measurement from complete coverage',()=>{
  const full={scope:'all',inventoryCandidates:2,selectedCandidates:2,selectedFiles:1,exactProofTermsAccepted:1,
    exactProofTermsRejected:1,unmatchedStrictMarkers:0,verifiedNonProofRejections:1,unclassifiedRejections:0,
    verifiedKernelProofHoleRejections:1,verifiedTypedNonPropositionRejections:0,
    verifiedOfficialNegativeFixtureRejections:0,
    unclassifiedInventoryCandidates:0,unmarkedSourceDeclarations:0,
    exactProofTermsIsabelleChecked:1,acceptedProofTermsNotIsabelleChecked:0,
    sourceTermCertificatesAccepted:1,sourceTermCertificatesIsabelleChecked:1,
    sourceTermCertificatesNotIsabelleChecked:0,sourceTermCertificatesAreSubset:true,
    acceptedReplaysWithoutSourceCertificates:0,files:[{file:'one.lean',exactProofTermsAccepted:1,
      sourceTermCertificatesAccepted:1,exactProofTermsIsabelleChecked:1,
      acceptedProofTermsNotIsabelleChecked:0,sourceTermCertificatesIsabelleChecked:1,
      sourceTermCertificatesNotIsabelleChecked:0,acceptedReplaysWithoutSourceCertificates:0}]}
  assert.doesNotThrow(()=>assertCompleteCoverage(full))
  assert.throws(()=>assertCompleteCoverage({...full,acceptedProofTermsNotIsabelleChecked:1}),/lack Isabelle replay/)
  assert.throws(()=>assertCompleteCoverage({...full,unclassifiedInventoryCandidates:1}),/some candidates have no strict result/)
  assert.throws(()=>assertCompleteCoverage({...full,exactProofTermsAccepted:0,exactProofTermsRejected:2,
    verifiedNonProofRejections:2,exactProofTermsIsabelleChecked:0}),/at least one Isabelle-checked/)
  assert.throws(()=>assertCompleteCoverage({...full,verifiedNonProofRejections:0,unclassifiedRejections:1,
    unclassifiedInventoryCandidates:1}),/rejected proof terms lack an independently verified/)
  assert.throws(()=>assertCompleteCoverage({...full,verifiedTypedNonPropositionRejections:1}),
    /category counts do not sum/)
  assert.throws(()=>assertCompleteCoverage({...full,unmatchedStrictMarkers:1}),/do not map one-to-one/)
  assert.throws(()=>assertCompleteCoverage({...full,exactProofTermsRejected:undefined}),/missing or invalid coverage count/)
  assert.throws(()=>assertCompleteCoverage({...full,sourceTermCertificatesAccepted:undefined}),/missing or invalid coverage count/)
  assert.throws(()=>assertCompleteCoverage({...full,sourceTermCertificatesAccepted:0}),/not every accepted proof term/)
  assert.throws(()=>assertCompleteCoverage({...full,sourceTermCertificatesIsabelleChecked:0}),/certificate replay count differs/)
  assert.throws(()=>assertCompleteCoverage({...full,sourceTermCertificatesNotIsabelleChecked:1}),/lack Isabelle replay/)
  assert.throws(()=>assertCompleteCoverage({...full,acceptedReplaysWithoutSourceCertificates:1}),/lack raw source-term certificates/)
  assert.throws(()=>assertCompleteCoverage({...full,files:[{...full.files[0],sourceTermCertificatesIsabelleChecked:0}]}),
    /not all Isabelle checked/)
  assert.throws(()=>assertCompleteCoverage({...full,files:undefined}),/missing per-file certificate accounting/)
  assert.throws(()=>assertCompleteCoverage({...full,selectedFiles:2}),/missing per-file rows/)
  assert.throws(()=>assertCompleteCoverage({...full,files:[{...full.files[0],
    exactProofTermsIsabelleChecked:0}]}),/accepted proofs are not all Isabelle checked/)
  assert.throws(()=>assertCompleteCoverage({...full,files:[{...full.files[0],
    acceptedReplaysWithoutSourceCertificates:1}]}),/accepted replay\/source certificate accounting differs/)
  assert.throws(()=>assertCompleteCoverage({...full,sourceTermCertificatesAreSubset:false}),/not marked as a subset/)
  const empty={...full,inventoryCandidates:0,selectedCandidates:0,exactProofTermsAccepted:0,
    exactProofTermsRejected:0,verifiedNonProofRejections:0,exactProofTermsIsabelleChecked:0,
    verifiedKernelProofHoleRejections:0,verifiedTypedNonPropositionRejections:0,
    verifiedOfficialNegativeFixtureRejections:0,
    sourceTermCertificatesAccepted:0,sourceTermCertificatesIsabelleChecked:0}
  assert.throws(()=>assertCompleteCoverage(empty),/at least one Isabelle-checked proof term/)
  assert.throws(()=>assertCompleteCoverage({...full,scope:'focused'}),/requires all scope/)
})
