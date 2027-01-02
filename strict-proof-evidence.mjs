import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {codeLines} from './declaration-audit.mjs'
import {splitStrictProofTheory} from './strict-proof-split.mjs'

const sha=value=>createHash('sha256').update(value).digest('hex')
const markerText=accepted=>`(* PROOF_TERM_ACCEPT ${JSON.stringify(accepted.name)} ${accepted.lemma} line ${accepted.line} *)`
const SOURCE_CONTEXT_CACHE=new Map()

export function sourceMarkerMatches({marker,candidates,sourceText}){
  const matching=candidates.filter(([candidateLine])=>candidateLine===marker.line)
  if(matching.length!==1)return false
  const [line,kind]=matching[0]
  if(line!==marker.line||!kind)return false
  if(kind==='example'){
    const ordinal=candidates.filter(([candidateLine,candidateKind])=>
      candidateKind==='example'&&candidateLine<=line).length
    if(ordinal<=0)return false
    const expected=`SurveyExample${ordinal}`
    return marker.name===expected||marker.name.endsWith(`.${expected}`)
  }
  const sourceLine=sourceText.split(/\r?\n/)[marker.line-1]||''
  const context=sourceContext(sourceText)
  const cleanLine=context.codeLines[marker.line-1]||''
  const declaration=sourceLine.match(/^\s*(?:@\[.*?\]\s*)?(?:(?:private|public|protected|noncomputable|partial|unsafe)\s+)*(?:theorem|lemma)\s+(.+)$/)?.[1]
  const parsed=declarationName(declaration)
  if(!parsed)return false
  const modifiers=modifiersBefore(context.codeLines,marker.line)
  parsed.private=modifiers.has('private')||context.lines[marker.line-1].privateDefault&&!modifiers.has('public')
  const namespace=context.lines[marker.line-1].namespace
  const declared=parsed.rootQualified||!namespace?parsed.name:`${namespace}.${parsed.name}`
  const emitted=typeof marker.name==='string'?marker.name:''
  if(!parsed.private&&(emitted===declared||emitted===`_root_.${declared}`))return true
  return parsed.private&&new RegExp(`^_private\\.ReplayInput\\.\\d+\\.${escapeRegex(declared)}$`,'u').test(emitted)
}

function escapeRegex(value){
  return value.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')
}

function declarationName(text){
  if(typeof text!=='string')return ''
  const parsed=parseLeanNamePrefix(text)
  if(!parsed)return ''
  let rest=parsed.rest
  // Universe parameters decorate a declaration but are not part of its Lean Name.
  const universe=rest.match(/^\.\{([^{}]*)\}/u)
  if(universe)rest=rest.slice(universe[0].length)
  if(!parsed.name||!/^(?:\s|\(|\{|\[|:|$)/u.test(rest))return ''
  return parsed
}

function parseLeanNamePrefix(text){
  if(typeof text!=='string')return undefined
  let rest=text.trimStart()
  const rootQualified=rest.startsWith('_root_.')
  if(rootQualified)rest=rest.slice('_root_.'.length)
  let name='',offset=0
  while(offset<rest.length){
    if(rest[offset]==='«'){
      const close=rest.indexOf('»',offset+1)
      if(close<0)return undefined
      name+=rest.slice(offset,close+1)
      offset=close+1
    }else{
      const start=offset
      while(offset<rest.length&&!/[\s({[:.]/u.test(rest[offset]))offset++
      if(start===offset)return undefined
      name+=rest.slice(start,offset)
    }
    if(rest[offset]==='.'&&!rest.startsWith('.{',offset)){name+='.';offset++;continue}
    break
  }
  return name?{name,rootQualified,rest:rest.slice(offset)}:undefined
}

function sourceContext(sourceText){
  const cached=SOURCE_CONTEXT_CACHE.get(sourceText)
  if(cached){SOURCE_CONTEXT_CACHE.delete(sourceText);SOURCE_CONTEXT_CACHE.set(sourceText,cached);return cached}
  const context={lines:[],codeLines:[]}
  const raw=sourceText.split(/\r?\n/)
  const clean=codeLines(sourceText)
  context.codeLines=clean
  const scopes=[]
  let inModule=false
  let privateMode=false
  for(let index=0;index<clean.length;index++){
    const text=clean[index]||''
    context.lines[index]={namespace:scopes.filter(scope=>scope.kind==='namespace').map(scope=>scope.name).join('.'),
      privateDefault:inModule&&privateMode}
    if(/^\s*module\s*$/u.test(text)){inModule=true;privateMode=true;continue}
    const namespaceCommand=text.match(/^\s*namespace\s+/u)
    const namespace=namespaceCommand?parseLeanNamePrefix(raw[index].slice(namespaceCommand[0].length))?.name:undefined
    if(namespace){scopes.push({kind:'namespace',name:namespace});continue}
    const section=text.match(/^\s*(?:@\[[^\]]*\]\s*)*(?:(public|private)\s+)?section(?:\s+([^\s]+))?\s*$/u)
    if(section){
      const rawSectionPos=raw[index].indexOf('section')
      const sectionName=section[2]?parseLeanNamePrefix(raw[index].slice(rawSectionPos+'section'.length))?.name:undefined
      scopes.push({kind:'section',name:sectionName,previous:privateMode})
      if(section[1]==='public')privateMode=false
      else if(section[1]==='private')privateMode=true
      continue
    }
    const closed=text.match(/^\s*end(?:\s+([^\s]+))?\s*$/u)
    if(!closed)continue
    const rawEnd=raw[index].match(/^\s*end\b/u)
    const target=closed[1]&&rawEnd?parseLeanNamePrefix(raw[index].slice(rawEnd[0].length))?.name:undefined
    let found=target?scopes.findLastIndex(scope=>scope.name===target):scopes.length-1
    if(found<0)continue
    while(scopes.length>found){
      const scope=scopes.pop()
      if(scope.kind==='section')privateMode=scope.previous
    }
  }
  SOURCE_CONTEXT_CACHE.set(sourceText,context)
  if(SOURCE_CONTEXT_CACHE.size>8)SOURCE_CONTEXT_CACHE.delete(SOURCE_CONTEXT_CACHE.keys().next().value)
  return context
}

function modifiersBefore(lines,line){
  const modifiers=new Set()
  for(let index=line-1;index>=0;index--){
    const text=(lines[index]||'').trim()
    if(!text)continue
    if(/^(?:@\[[^\]]*\]\s*)+$/u.test(text))continue
    const command=text.match(/^(?:@\[[^\]]*\]\s*)*(private|public|protected|noncomputable|partial|unsafe)$/u)
    if(command){
      modifiers.add(command[1])
      continue
    }
    const inline=text.match(/^(?:(?:@\[[^\]]*\])\s*)*((?:(?:private|public|protected|noncomputable|partial|unsafe)\s+)*)(?:theorem|lemma)\b/u)
    if(inline){
      for(const word of inline[1].trim().split(/\s+/u))if(word)modifiers.add(word)
      if(!inline[1])continue
    }
    break
  }
  return modifiers
}

export function proofHoleMarkerMatches({marker,evidence}){
  return marker?.reason==='proof-hole'&&typeof evidence?.declarationName==='string'&&
    marker.name===evidence.declarationName
}

export function typedNonPropositionMarkerMatches({marker,evidence}){
  return typeof marker?.name==='string'&&typeof evidence?.declarationName==='string'&&
    marker.name===evidence.declarationName
}

export function sourceTypeMarkersBacked({evidence,theoryMarkers,sourceCandidates,sourceText}){
  const bound=evidence?.sourceTypes||[]
  const actual=theoryMarkers?.sourceTypes||[]
  const boundKeys=new Set()
  for(const marker of bound){
    const key=JSON.stringify(marker)
    assert.ok(!boundKeys.has(key),'duplicate bound source declaration type marker')
    boundKeys.add(key)
  }
  const sourceMatched=[],sourceUnmatched=[]
  for(const marker of actual){
    if(sourceMarkerMatches({marker,candidates:sourceCandidates,sourceText}))sourceMatched.push(marker)
    else sourceUnmatched.push(marker)
  }
  assert.deepEqual(bound,sourceMatched,'bound source declaration type markers differ from stored theory')
  for(const marker of sourceUnmatched){
    const issue=`unbound source declaration type ${marker.name} line ${marker.line}`
    assert.ok(evidence?.issues?.includes(issue),
      `stored theory has an unbound source declaration type marker without an explicit diagnostic: ${marker.name}:${marker.line}`)
  }
  return {bound,unbound:sourceUnmatched}
}

export function sourceTheoryBackedMarkers({evidence,sourceTheoryValid}){
  if(!sourceTheoryValid)return {accepted:[],rejected:[]}
  assert.ok(evidence?.valid,'stored source theory has invalid strict marker binding')
  const accepted=evidence.markerAccepts||[]
  const rejected=evidence.markerRejects||[]
  const project=markers=>markers.map(({name,reason,line})=>({name,reason,line}))
  assert.deepEqual(project(evidence.rejected||[]),project(rejected),
    'projected rejects differ from stored-theory markers')
  return {accepted,rejected}
}

export function assertEmittedProofGrammar(block){
  const lines=block.trimEnd().split(/\r?\n/).map(line=>line.trim()).filter(Boolean)
  let previousLine='',pendingLetChild=false,letUnfoldings=0
  for(const line of lines){
    if(pendingLetChild){
      assert.ok(/^(?:by \(rule .+\)|proof (?:-|\(rule .+\)))$/.test(line),
        'Let_def must lead directly to an exact child proof')
      pendingLetChild=false
    }
    if(line==='unfolding Let_def'){
      assert.ok(/^show ".*"$/.test(previousLine),'Let_def may only unfold the emitted goal')
      assert.equal(++letUnfoldings,1,'strict output may use one leading Let_def conversion')
      pendingLetChild=true
      previousLine=line
      continue
    }
    if(/^lemma l\d+: .+$/.test(line)||/^\(\* PROOF_TERM_ACCEPT .* \*\)$/.test(line)||
      /^ML \\<open>if null \(Thm_Deps\.all_oracles @\{thms l\d+\}\) then \(\) else error "oracle dependency: l\d+"\\<close>$/.test(line)||
      /^(?:proof \(rule (?:allI|impI|conjI|disjI1|disjI2|iffI|exI(?:\[where x = ‹.*›\])?|FalseE|arg_cong|HOL\.sym|HOL\.trans)\)|proof -)$/.test(line)||
      /^fix x\d+ :: .+$/.test(line)||/^assume H\d+: ".*"$/.test(line)||/^show ".*"$/.test(line)||
      /^by \(rule (?:H\d+|refl|TrueI|mp\[OF H\d+ H\d+\]|conjunct1\[OF H\d+\]|conjunct2\[OF H\d+\])\)$/.test(line)||
      /^have strict_(?:mp_premise|iff_premise|iff_argument|eq_premise|eq_argument|eq_first|eq_second|of_eq_true_premise|eq_self_premise|forward|backward): ".*"$/.test(line)||
      /^show ".*" by \(rule (?:mp\[OF H\d+ H\d+\]|mp\[OF H\d+ strict_mp_premise\]|iffD[12]\[OF strict_iff_premise strict_iff_argument\]|iffD[12]\[OF strict_eq_premise strict_eq_argument\]|eqTrueE\[OF strict_of_eq_true_premise\]|eqTrueI\[OF strict_eq_self_premise\]|HOL\.sym\[OF strict_eq_premise\]|HOL\.trans\[OF strict_eq_first strict_eq_second\]|arg_cong\[OF strict_eq_premise\])\)$/.test(line)||
      /^assume strict_(?:left|right): ".*"$/.test(line)||
      /^from strict_(?:forward strict_left|backward strict_right) show ".*" by \(rule mp\)$/.test(line)||
      line==='next'||line==='qed'){
      previousLine=line
      continue
    }
    assert.fail(`unrecognized strict emitted proof command: ${line}`)
  }
  assert.ok(!pendingLetChild,'Let_def has no exact child proof')
}

export function assertInventoryBinding(meta,inventoryBytes){
  assert.equal(meta.inventorySha256,sha(inventoryBytes),'wrong source inventory hash')
}

export function assertStrictInputProvenance({provenance,upstreamFile,upstreamCommit,inventorySha256,
  inventorySourceSha256,sourceBytes,expectedInputBytes,expectedCandidates,artifactBytes}){
  assert.ok(provenance&&provenance.schema==='strict-source-input-v1',
    'missing strict rewritten-input provenance')
  assert.equal(provenance.upstreamFile,upstreamFile,'strict input is bound to another upstream file')
  assert.equal(provenance.upstreamCommit,upstreamCommit,'strict input is bound to another upstream commit')
  assert.equal(provenance.inventorySha256,inventorySha256,'strict input is bound to another pinned inventory')
  assert.match(provenance.rawUpstreamSha256,/^[a-f0-9]{64}$/,'invalid raw upstream source hash')
  assert.equal(provenance.rawUpstreamSha256,sha(sourceBytes),'raw upstream source bytes changed')
  assert.equal(provenance.rawUpstreamSha256,inventorySourceSha256,
    'raw upstream source hash differs from the pinned inventory')
  assert.equal(provenance.rawUpstreamByteLength,sourceBytes.length,'raw upstream source byte length changed')
  assert.equal(provenance.inputStatus,'created','strict input evidence does not record a created input')
  assert.equal(provenance.inputReason,null,'created strict input has an unexpected omission reason')
  assert.deepEqual(provenance.rewrittenCandidates,expectedCandidates,
    'rewritten candidate list differs from the deterministic pinned-source selection')
  assert.match(provenance.rewrittenInputSha256,/^[a-f0-9]{64}$/,'invalid rewritten input hash')
  assert.equal(provenance.rewrittenInputSha256,sha(expectedInputBytes),
    'rewritten Lean input differs from the exact pinned-source rewrite')
  assert.equal(provenance.rewrittenInputByteLength,expectedInputBytes.length,
    'rewritten Lean input byte length changed')
  assert.ok(typeof provenance.inputArtifact==='string'&&provenance.inputArtifact===
    provenance.inputArtifact.split(/[\\/]/).at(-1)&&provenance.inputArtifact.endsWith('.lean'),
    'unsafe rewritten Lean input artifact path')
  assert.deepEqual(Buffer.from(artifactBytes),Buffer.from(expectedInputBytes),
    'stored rewritten Lean input bytes differ from the exact pinned-source rewrite')
  assert.equal(sha(artifactBytes),provenance.rewrittenInputSha256,
    'stored rewritten Lean input artifact hash changed')
  return true
}

export function assertStrictInputProvenanceManifest({schema,manifestName,manifestRows,resultRows}){
  assert.equal(schema,'strict-source-input-v1','missing strict source provenance schema')
  assert.equal(manifestName,'source-input-provenance.jsonl','missing strict source provenance manifest')
  const byFile=new Map(),artifacts=new Set()
  const noInputReasons=new Set(['official-elab-uncovered','negative-suite','unreachable-after-exit','verif-build-error'])
  for(const provenance of manifestRows){
    assert.equal(provenance.schema,schema,'invalid strict source provenance entry')
    assert.ok(typeof provenance.upstreamFile==='string'&&!byFile.has(provenance.upstreamFile),
      'duplicate or invalid source provenance file')
    assert.match(provenance.rawUpstreamSha256,/^[a-f0-9]{64}$/,'invalid manifest raw source hash')
    assert.ok(Number.isSafeInteger(provenance.rawUpstreamByteLength)&&provenance.rawUpstreamByteLength>=0,
      'invalid manifest raw source byte length')
    if(provenance.inputStatus==='created'){
      assert.equal(provenance.inputReason,null,'created input has an omission reason')
      assert.ok(Array.isArray(provenance.rewrittenCandidates)&&provenance.rewrittenCandidates.every(candidate=>
        Array.isArray(candidate)&&candidate.length===2&&Number.isSafeInteger(candidate[0])&&candidate[0]>0&&
        ['theorem','lemma','example'].includes(candidate[1])),'invalid rewritten candidate list')
      assert.ok(typeof provenance.inputArtifact==='string'&&
        provenance.inputArtifact===provenance.inputArtifact.split(/[\\/]/).at(-1)&&
        provenance.inputArtifact.endsWith('.lean')&&!artifacts.has(provenance.inputArtifact),
        'duplicate or invalid source provenance artifact')
      assert.match(provenance.rewrittenInputSha256,/^[a-f0-9]{64}$/,'invalid manifest rewritten input hash')
      assert.ok(Number.isSafeInteger(provenance.rewrittenInputByteLength)&&provenance.rewrittenInputByteLength>=0,
        'invalid manifest rewritten input byte length')
      artifacts.add(provenance.inputArtifact)
    }else{
      assert.equal(provenance.inputStatus,'not-created','invalid strict input status')
      assert.ok(noInputReasons.has(provenance.inputReason),'invalid strict input omission reason')
      assert.deepEqual(provenance.rewrittenCandidates,[],'uncreated input has rewritten candidates')
      assert.equal(provenance.inputArtifact,null,'uncreated input has an artifact path')
      assert.equal(provenance.rewrittenInputSha256,null,'uncreated input has an input hash')
      assert.equal(provenance.rewrittenInputByteLength,null,'uncreated input has an input byte length')
    }
    byFile.set(provenance.upstreamFile,provenance)
  }
  const results=new Map()
  for(const row of resultRows){
    assert.ok(typeof row.file==='string'&&!results.has(row.file),'duplicate or invalid source result file')
    results.set(row.file,row)
    const provenance=byFile.get(row.file)
    if(provenance?.inputStatus==='created')
      assert.deepEqual(row.proofTermEvidence?.sourceProvenance,provenance,
        `${row.file}: proof evidence was removed from or differs from the input provenance manifest`)
    else assert.equal(row.proofTermEvidence,undefined,
      `${row.file}: proof evidence exists without a rewritten Lean input`)
  }
  for(const file of byFile.keys()){
    const row=results.get(file)
    const provenance=byFile.get(file)
    assert.ok(row,`${file}: input provenance manifest has no selected result row`)
    if(provenance.inputStatus==='created')
      assert.ok(row.proofTermEvidence,`${file}: input artifact has no strict proof evidence record`)
    else assert.equal(row.proofTermEvidence,undefined,
      `${file}: no-input inventory row has strict proof evidence`)
  }
  return byFile
}

export function assertAcceptedEvidence({accepted,sourceCandidates,sourceText,block,sourceTheory}){
  assert.ok(sourceMarkerMatches({marker:accepted,candidates:sourceCandidates,sourceText}),
    'accept marker does not match pinned source inventory')
  assert.ok(block,'accepted marker has no theorem body')
  assert.equal(sha(block),accepted.bodySha256,'accepted theorem body changed')
  assert.doesNotMatch(block,/\bby\s+(?:assumption|auto|simp|blast|metis|meson|fastforce|force|linarith|presburger)\b/i,
    'accepted proof contains a generic Isabelle fallback')
  const hasCertificate=block.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')
  if(hasCertificate){
    assert.ok(sourceTheory,'certificate-backed proof evidence requires the complete source theory')
    const certificate=splitStrictProofTheory(sourceTheory).certificates.find(item=>
      item.name===accepted.name&&item.line===accepted.line&&item.lemma===accepted.lemma)
    assert.ok(certificate,'accepted proof has no independently reconstructed source-term certificate')
  }else assertEmittedProofGrammar(block)
  assert.equal(block.split(/\r?\n/)[1]?.trim(),markerText(accepted),'accept marker is detached from its lemma')
}

export function assertOracleGuard(id,block){
  const certificate=block.match(/SOURCE_TERM_CERTIFICATE_ACCEPT .* checker (strict_cert_checked_l\d+)/)
  const expected=certificate
    ?`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id} ${certificate[1]}}) then () else error "oracle dependency: ${id}"\\<close>`
    :`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id}}) then () else error "oracle dependency: ${id}"\\<close>`
  assert.equal(block.split(expected).length-1,1,`missing or duplicate oracle guard for ${id}`)
  const after=block.slice(block.indexOf(expected)+expected.length).split(/\r?\n/).map(line=>line.trim()).filter(Boolean)
  assert.ok(after.every(line=>/^\(\* PROOF_TERM_REJECT .* \*\)$/.test(line)),
    `non-marker content follows oracle guard for ${id}`)
}

export function findCheckedReplay({accepted,parts,readTheory,sessions,sharedCertificatePreamble}){
  const part=parts.find(part=>part.status==='batch-checked'&&readTheory(part.name).includes(`lemma ${accepted.lemma}:`))
  if(!part)return null
  const theory=readTheory(part.name)
  const block=splitStrictProofTheory(theory,{sharedCertificatePreamble}).lemmaBlocks.get(accepted.lemma)
  assert.ok(block,'checked part lost accepted theorem')
  assert.equal(sha(block),accepted.bodySha256,'checked theorem body differs from accepted body')
  assert.ok(block.split(/\r?\n/)[1]?.trim()===markerText(accepted),'checked part lost line-bound acceptance marker')
  const theorySha=sha(theory)
  const session=sessions.find(item=>item.finished&&item.exitCode===0&&
    item.theories?.some(row=>row.name===part.name&&row.sha256===theorySha))
  assert.ok(session,'missing successful Isabelle replay session')
  return {part,theory,session}
}

export function assertCompleteCoverage(report){
  assert.equal(report.scope,'all','full-coverage gate requires all scope')
  const counts=['inventoryCandidates','selectedCandidates','exactProofTermsAccepted','exactProofTermsRejected',
    'unmatchedStrictMarkers','verifiedNonProofRejections','verifiedKernelProofHoleRejections',
    'verifiedTypedNonPropositionRejections','verifiedOfficialNegativeFixtureRejections',
    'unclassifiedRejections','unmarkedSourceDeclarations',
    'exactProofTermsIsabelleChecked','unclassifiedInventoryCandidates','acceptedProofTermsNotIsabelleChecked',
    'sourceTermCertificatesAccepted','sourceTermCertificatesIsabelleChecked',
    'sourceTermCertificatesNotIsabelleChecked','acceptedReplaysWithoutSourceCertificates']
  for(const key of counts)assert.ok(Number.isSafeInteger(report[key])&&report[key]>=0,`missing or invalid coverage count: ${key}`)
  assert.equal(report.selectedCandidates,report.inventoryCandidates,'survey did not measure every inventory candidate')
  assert.equal(report.exactProofTermsAccepted+report.exactProofTermsRejected+
    report.unmarkedSourceDeclarations,report.inventoryCandidates,
    'strict proof-term outcomes do not equal the pinned inventory')
  assert.ok(report.exactProofTermsIsabelleChecked>0,'full coverage requires at least one Isabelle-checked proof term')
  assert.equal(report.exactProofTermsRejected,report.verifiedNonProofRejections,
    'rejected proof terms lack an independently verified non-proof classification')
  assert.equal(report.verifiedNonProofRejections,report.verifiedKernelProofHoleRejections+
    report.verifiedTypedNonPropositionRejections+report.verifiedOfficialNegativeFixtureRejections,
    'independently verified non-proof category counts do not sum to the rejection total')
  assert.equal(report.unclassifiedRejections,0,'unsupported rejections remain unclassified')
  assert.equal(report.unmatchedStrictMarkers,0,'strict markers do not map one-to-one to inventory candidates')
  assert.equal(report.unclassifiedInventoryCandidates,0,'some candidates have no strict result')
  assert.equal(report.unmarkedSourceDeclarations,0,'some declarations have no accept or reject marker')
  assert.equal(report.acceptedProofTermsNotIsabelleChecked,0,'accepted proof terms lack Isabelle replay')
  assert.equal(report.sourceTermCertificatesAreSubset,true,'source-term certificate accounting is not marked as a subset')
  assert.equal(report.sourceTermCertificatesAccepted,report.exactProofTermsAccepted,
    'not every accepted proof term has a source-term certificate')
  assert.equal(report.sourceTermCertificatesIsabelleChecked,report.exactProofTermsIsabelleChecked,
    'source-term certificate replay count differs from checked proof-term count')
  assert.equal(report.sourceTermCertificatesIsabelleChecked,report.sourceTermCertificatesAccepted,
    'accepted source-term certificates lack Isabelle replay')
  assert.equal(report.sourceTermCertificatesNotIsabelleChecked,0,
    'accepted source-term certificates lack Isabelle replay')
  assert.equal(report.acceptedReplaysWithoutSourceCertificates,0,
    'accepted Isabelle replays lack raw source-term certificates')
  assert.ok(Array.isArray(report.files),'full-coverage report is missing per-file certificate accounting')
  assert.equal(report.files.length,report.selectedFiles,'full-coverage report is missing per-file rows')
  const files=new Set()
  for(const row of report.files){
    assert.ok(typeof row.file==='string'&&!files.has(row.file),'duplicate or invalid per-file coverage row')
    files.add(row.file)
    assert.equal(row.exactProofTermsIsabelleChecked,row.exactProofTermsAccepted,
      `${row.file}: accepted proofs are not all Isabelle checked`)
    assert.equal(row.sourceTermCertificatesIsabelleChecked,row.sourceTermCertificatesAccepted,
      `${row.file}: accepted source certificates are not all Isabelle checked`)
    assert.equal(row.acceptedReplaysWithoutSourceCertificates,
      row.exactProofTermsIsabelleChecked-row.sourceTermCertificatesIsabelleChecked,
      `${row.file}: accepted replay/source certificate accounting differs`)
  }
  const sum=key=>report.files.reduce((total,row)=>{
    assert.ok(Number.isSafeInteger(row[key])&&row[key]>=0,`missing or invalid per-file coverage count: ${key}`)
    return total+row[key]
  },0)
  for(const [key,total] of [['exactProofTermsIsabelleChecked',report.exactProofTermsIsabelleChecked],
    ['acceptedProofTermsNotIsabelleChecked',report.acceptedProofTermsNotIsabelleChecked],
    ['sourceTermCertificatesIsabelleChecked',report.sourceTermCertificatesIsabelleChecked],
    ['sourceTermCertificatesNotIsabelleChecked',report.sourceTermCertificatesNotIsabelleChecked],
    ['acceptedReplaysWithoutSourceCertificates',report.acceptedReplaysWithoutSourceCertificates]])
    assert.equal(sum(key),total,`per-file ${key} totals differ from report totals`)
  assert.equal(report.exactProofTermsIsabelleChecked+report.verifiedNonProofRejections,report.inventoryCandidates,
    'not every inventory candidate has checked proof or independent non-proof evidence')
}
