import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'

const sha=value=>createHash('sha256').update(value).digest('hex')
const markerText=accepted=>`(* PROOF_TERM_ACCEPT ${JSON.stringify(accepted.name)} ${accepted.lemma} line ${accepted.line} *)`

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
  const declaration=sourceLine.match(/^\s*(?:@\[.*?\]\s*)?(?:(?:private|public|protected|noncomputable|partial|unsafe)\s+)*(?:theorem|lemma)\s+(.+)$/)?.[1]
  const parsed=declarationName(declaration)
  if(!parsed)return false
  parsed.private=/(?:^|\s)private\s+(?:theorem|lemma)\b/u.test(sourceLine)
  const namespace=namespaceAt(sourceText,marker.line)
  const declared=parsed.rootQualified||!namespace?parsed.name:`${namespace}.${parsed.name}`
  const emitted=typeof marker.name==='string'?marker.name:''
  if(emitted===declared||emitted===`_root_.${declared}`)return true
  return parsed.private&&new RegExp(`^_private\\.ReplayInput\\.\\d+\\.${escapeRegex(declared)}$`,'u').test(emitted)
}

function escapeRegex(value){
  return value.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')
}

function declarationName(text){
  if(typeof text!=='string')return ''
  let rest=text.trim()
  const rootQualified=rest.startsWith('_root_.')
  if(rootQualified)rest=rest.slice('_root_.'.length)
  let name=''
  if(rest.startsWith('«')){
    const close=rest.indexOf('»',1)
    if(close<0)return ''
    name=rest.slice(0,close+1)
    rest=rest.slice(close+1)
  }else{
    let end=0
    while(end<rest.length&&!/[\s({:]/u.test(rest[end])&&!rest.startsWith('.{',end))end++
    name=rest.slice(0,end)
    rest=rest.slice(end)
  }
  // Universe parameters decorate a declaration but are not part of its Lean Name.
  const universe=rest.match(/^\.\{([^{}]*)\}/u)
  if(universe)rest=rest.slice(universe[0].length)
  if(!name||!/^\s*(?:\(|\{|:|$)/u.test(rest))return ''
  return {name,rootQualified}
}

function namespaceAt(sourceText,line){
  const stack=[]
  const lines=sourceText.split(/\r?\n/)
  for(let index=0;index<line-1;index++){
    const text=lines[index]||''
    const opened=text.match(/^\s*namespace\s+([^\s]+)\s*$/u)?.[1]
    if(opened){stack.push(opened);continue}
    const closed=text.match(/^\s*end(?:\s+([^\s]+))?\s*$/u)
    if(!closed)continue
    const name=closed[1]
    if(!name){stack.pop();continue}
    const found=stack.lastIndexOf(name)
    if(found>=0)stack.length=found
  }
  return stack.join('.')
}

export function proofHoleMarkerMatches({marker,evidence}){
  return marker?.reason==='proof-hole'&&typeof evidence?.declarationName==='string'&&
    marker.name===evidence.declarationName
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

function assertEmittedProofGrammar(block){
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
      /^\(\* PROOF_TERM_REJECT .* \*\)$/.test(line)||/^ML \\<open>if null \(Thm_Deps\.all_oracles @\{thms l\d+\}\) then \(\) else error "oracle dependency: l\d+"\\<close>$/.test(line)||
      /^(?:proof \(rule (?:allI|impI|conjI|disjI1|disjI2|exI(?:\[where x = ‹.*›\])?|FalseE|arg_cong|HOL\.sym|HOL\.trans)\)|proof -)$/.test(line)||
      /^fix x\d+ :: .+$/.test(line)||/^assume H\d+: ".*"$/.test(line)||/^show ".*"$/.test(line)||
      /^by \(rule (?:H\d+|refl|TrueI|mp\[OF H\d+ H\d+\]|conjunct1\[OF H\d+\]|conjunct2\[OF H\d+\])\)$/.test(line)||
      /^have strict_(?:mp_premise|eq_premise|eq_first|eq_second): ".*"$/.test(line)||
      /^show ".*" by \(rule (?:mp\[OF H\d+ H\d+\]|mp\[OF H\d+ strict_mp_premise\]|HOL\.sym\[OF strict_eq_premise\]|HOL\.trans\[OF strict_eq_first strict_eq_second\]|arg_cong\[OF strict_eq_premise\])\)$/.test(line)||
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

export function assertAcceptedEvidence({accepted,sourceCandidates,sourceText,block}){
  assert.ok(sourceMarkerMatches({marker:accepted,candidates:sourceCandidates,sourceText}),
    'accept marker does not match pinned source inventory')
  assert.ok(block,'accepted marker has no theorem body')
  assert.equal(sha(block),accepted.bodySha256,'accepted theorem body changed')
  assert.doesNotMatch(block,/\bby\s+(?:assumption|auto|simp|blast|metis|meson|fastforce|force|linarith|presburger)\b/i,
    'accepted proof contains a generic Isabelle fallback')
  assertEmittedProofGrammar(block)
  assert.equal(block.split(/\r?\n/)[1]?.trim(),markerText(accepted),'accept marker is detached from its lemma')
}

export function assertOracleGuard(id,block){
  const expected=`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id}}) then () else error "oracle dependency: ${id}"\\<close>`
  assert.equal(block.split(expected).length-1,1,`missing or duplicate oracle guard for ${id}`)
  const after=block.slice(block.indexOf(expected)+expected.length).split(/\r?\n/).map(line=>line.trim()).filter(Boolean)
  assert.ok(after.every(line=>/^\(\* PROOF_TERM_REJECT .* \*\)$/.test(line)),
    `non-marker content follows oracle guard for ${id}`)
}

export function findCheckedReplay({accepted,parts,readTheory,sessions}){
  const part=parts.find(part=>part.status==='batch-checked'&&readTheory(part.name).includes(`lemma ${accepted.lemma}:`))
  if(!part)return null
  const theory=readTheory(part.name)
  const blocks=theory.replace(/\nend\s*$/,'\n').split(/(?=^lemma l\d+:)/m)
  blocks.shift()
  const block=blocks.find(value=>value.startsWith(`lemma ${accepted.lemma}:`))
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
    'unmatchedStrictMarkers','verifiedNonProofRejections','unclassifiedRejections','unmarkedSourceDeclarations',
    'exactProofTermsIsabelleChecked','unclassifiedInventoryCandidates','acceptedProofTermsNotIsabelleChecked']
  for(const key of counts)assert.ok(Number.isSafeInteger(report[key])&&report[key]>=0,`missing or invalid coverage count: ${key}`)
  assert.equal(report.selectedCandidates,report.inventoryCandidates,'survey did not measure every inventory candidate')
  assert.equal(report.exactProofTermsAccepted+report.exactProofTermsRejected+
    report.unmarkedSourceDeclarations,report.inventoryCandidates,
    'strict proof-term outcomes do not equal the pinned inventory')
  assert.ok(report.exactProofTermsIsabelleChecked>0,'full coverage requires at least one Isabelle-checked proof term')
  assert.equal(report.exactProofTermsRejected,report.verifiedNonProofRejections,
    'rejected proof terms lack an independently verified non-proof classification')
  assert.equal(report.unclassifiedRejections,0,'unsupported rejections remain unclassified')
  assert.equal(report.unmatchedStrictMarkers,0,'strict markers do not map one-to-one to inventory candidates')
  assert.equal(report.unclassifiedInventoryCandidates,0,'some candidates have no strict result')
  assert.equal(report.unmarkedSourceDeclarations,0,'some declarations have no accept or reject marker')
  assert.equal(report.acceptedProofTermsNotIsabelleChecked,0,'accepted proof terms lack Isabelle replay')
  assert.equal(report.exactProofTermsIsabelleChecked+report.verifiedNonProofRejections,report.inventoryCandidates,
    'not every inventory candidate has checked proof or independent non-proof evidence')
}
