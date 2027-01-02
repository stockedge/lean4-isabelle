import {createHash} from 'node:crypto'
import {assertStrictSourceCertificateBlock} from './strict-source-certificate.mjs'
import {parseStrictProofMarkers,parseStrictProofRejectLine,parseStrictSourceTypeLine} from './strict-proof-markers.mjs'

const checkerPattern=/^lemma (strict_cert_checked_(l\d+)): "[^\r\n]*"\r?\n[ \t]+by \(simp add: strict_cert_check\.simps\)[ \t]*(?:\r?\n|$)/gm
export const STRICT_CERTIFICATE_THEORY_NAME='StrictProofCertificate'
export const STRICT_CERTIFICATE_IMPORT='LeanCertSupport.StrictProofCertificate'
export const STRICT_CERTIFICATE_PREAMBLE_SHA256='7fe46665b6890903c4c292a6bdc251f2ce2d5024713202ad03891b00dfbece53'
const certificateTheoryPrefix=`theory ${STRICT_CERTIFICATE_THEORY_NAME} imports Main begin\nunbundle bit_operations_syntax\n`
function assertReviewedCertificatePreamble(preamble){
  if(typeof preamble!=='string'||createHash('sha256').update(preamble.replace(/\r\n/g,'\n')).digest('hex')!==
    STRICT_CERTIFICATE_PREAMBLE_SHA256)
    throw Error('source certificate preamble differs from the reviewed Isabelle checker definitions')
  return preamble
}

export function renderStrictCertificateTheory(preamble){
  return certificateTheoryPrefix+assertReviewedCertificatePreamble(preamble)+'end\n'
}

export function strictCertificatePreambleFromTheory(sourceTheory){
  const normalized=sourceTheory.replace(/\r\n/g,'\n')
  if(!normalized.startsWith(certificateTheoryPrefix)||!normalized.endsWith('end\n'))
    throw Error('invalid shared strict certificate theory wrapper')
  const preamble=normalized.slice(certificateTheoryPrefix.length,-'end\n'.length)
  return assertReviewedCertificatePreamble(preamble)
}
function jsonStringAt(line,offset){
  while(line[offset]===' ')offset++
  if(line[offset]!=='"')return null
  let escaped=false
  for(let index=offset+1;index<line.length;index++){
    const character=line[index]
    if(escaped){escaped=false;continue}
    if(character==='\\'){escaped=true;continue}
    if(character==='"'){
      const raw=line.slice(offset,index+1)
      try{return {raw,value:JSON.parse(raw),next:index+1}}catch{return null}
    }
  }
  return null
}

function parseCertificateMarker(line){
  const header=line.match(/^\(\* SOURCE_TERM_CERTIFICATE_ACCEPT ("(?:\\.|[^"\\])*") line (\d+) lemma (l\d+) checker (strict_cert_checked_l\d+) expr-schema strict-raw-expr-v1 type-raw-json /u)
  if(!header)return null
  let offset=header[0].length
  const typeRaw=jsonStringAt(line,offset)
  if(!typeRaw)return null
  offset=typeRaw.next
  const fields=[]
  for(const label of ['value-raw-json ','dependency-env-raw-json ','formula ','proof ']){
    while(line[offset]===' ')offset++
    if(!line.startsWith(label,offset))return null
    offset+=label.length
    const parsed=jsonStringAt(line,offset)
    if(!parsed)return null
    fields.push(parsed)
    offset=parsed.next
  }
  if(line.slice(offset).trimStart()!=='*)')return null
  return {nameJson:header[1],line:header[2],lemma:header[3],checker:header[4],
    typeRawJson:typeRaw.value,valueRawJson:fields[0].value,dependencyEnvRawJson:fields[1].value,
    formulaJson:fields[2].raw,proofJson:fields[3].raw}
}

function stripTrailingRejectMarkers(block){
  const lines=block.replace(/\r\n/g,'\n').trimEnd().split('\n')
  while(parseStrictProofRejectLine(lines.at(-1)))lines.pop()
  return lines.join('\n')
}

export function splitStrictProofTheory(sourceTheory,{sharedCertificatePreamble}={}){
  const theory=sourceTheory.replace(/\nend\s*$/,'\n')
  parseStrictProofMarkers(theory)
  const hasCertificateMarker=theory.includes('SOURCE_TERM_CERTIFICATE_ACCEPT')
  const preambleStart=theory.search(/^datatype strict_cert_(?:nat|formula)\b/m)
  const firstChecker=theory.search(/^lemma strict_cert_checked_l\d+:/m)
  const importedCertificateTheory=new RegExp(`^theory \\S+ imports ${STRICT_CERTIFICATE_IMPORT.replaceAll('.','\\.')} begin$`,'u')
    .test(theory.split(/\r?\n/,1)[0])
  if(sharedCertificatePreamble!==undefined&&hasCertificateMarker&&!importedCertificateTheory)
    throw Error('shared certificate replay theory does not import the verified preamble')
  if(importedCertificateTheory&&(!hasCertificateMarker||preambleStart>=0||firstChecker<0))
    throw Error('imported source certificate theory has an incomplete or duplicated checker block')
  if(hasCertificateMarker&&((preambleStart<0&&!importedCertificateTheory)||
    (preambleStart>=0&&firstChecker<preambleStart)))
    throw Error('source certificate marker has no shared Isabelle checker preamble')
  if((preambleStart>=0)!==(firstChecker>=0)&&!importedCertificateTheory)
    throw Error('incomplete source certificate preamble/checker output')

  let certificatePreamble=''
  let withoutPreamble=theory
  if(importedCertificateTheory){
    if(!hasCertificateMarker||firstChecker<0||typeof sharedCertificatePreamble!=='string')
      throw Error('imported source certificate checker is missing its verified shared preamble')
    certificatePreamble=assertReviewedCertificatePreamble(sharedCertificatePreamble)
  }else if(preambleStart>=0){
    certificatePreamble=theory.slice(preambleStart,firstChecker)
    assertReviewedCertificatePreamble(certificatePreamble)
    withoutPreamble=theory.slice(0,preambleStart)+theory.slice(firstChecker)
  }

  const checkers=new Map()
  const checkerMatches=[...withoutPreamble.matchAll(checkerPattern)]
  for(const match of checkerMatches){
    const checkerName=match[1],lemmaId=match[2]
    if(checkers.has(lemmaId))throw Error(`duplicate source certificate checker for ${lemmaId}`)
    checkers.set(lemmaId,{checkerName,text:match[0]})
  }
  const declaredCheckerCount=(withoutPreamble.match(/^lemma strict_cert_checked_l\d+:/gm)||[]).length
  if(declaredCheckerCount!==checkerMatches.length)
    throw Error('source certificate checker uses an unsupported emitted proof form')
  if(checkers.size&&!certificatePreamble)
    throw Error('source certificate checker has no shared Isabelle checker preamble')

  let clean=withoutPreamble
  for(const match of [...checkerMatches].reverse())
    clean=clean.slice(0,match.index)+clean.slice(match.index+match[0].length)
  const lemmaStarts=[...clean.matchAll(/^lemma l\d+:/gm)]
  const markerStarts=[...clean.matchAll(/^\(\* (?:SOURCE_DECL_TYPE|PROOF_TERM_REJECT) /gm)]
  const header=clean.slice(0,lemmaStarts[0]?.index??clean.length)
  const blocks=[]
  for(let index=0;index<lemmaStarts.length;index++){
    const start=lemmaStarts[index].index
    const nextLemma=lemmaStarts[index+1]?.index??clean.length
    const nextMarker=markerStarts.find(marker=>marker.index>start&&marker.index<nextLemma)
    const end=nextMarker?.index??nextLemma
    if(nextMarker){
      const previous=clean.slice(start,end).trimEnd().split(/\r?\n/).at(-1)?.trim()||''
      if(!/^(?:qed|by\s+.+|ML\s+.+)$/.test(previous))
        throw Error('source rejection marker appears before the preceding lemma is complete')
      const gap=clean.slice(end,nextLemma).split(/\r?\n/).map(line=>line.trim()).filter(Boolean)
      for(const line of gap)if(!parseStrictSourceTypeLine(line)&&!parseStrictProofRejectLine(line))
        throw Error('non-marker content follows source rejection metadata before the next lemma')
    }
    blocks.push(clean.slice(start,end))
  }
  const sourceIds=new Set()
  const certificates=[]
  for(let index=0;index<blocks.length;index++){
    const id=blocks[index].match(/^lemma (l\d+):/m)?.[1]
    if(!id)throw Error('strict source block is missing its lemma id')
    if(sourceIds.has(id))throw Error(`duplicate strict source lemma ${id}`)
    sourceIds.add(id)
    const checker=checkers.get(id)
    const certificateMarkers=blocks[index].split(/\r?\n/).filter(line=>line.includes('SOURCE_TERM_CERTIFICATE_ACCEPT'))
    const hasMarker=certificateMarkers.length>0
    if(Boolean(checker)!==hasMarker)
      throw Error(`source certificate marker/checker mismatch for ${id}`)
    if(checker){
      if(certificateMarkers.length!==1)throw Error(`source certificate marker is not unique for ${id}`)
      const markerMatch=parseCertificateMarker(certificateMarkers[0])
      if(!markerMatch)throw Error(`malformed source certificate marker for ${id}`)
      const {nameJson:markerNameJson,line,lemma:markerLemma,checker:markerChecker,typeRawJson,valueRawJson,
        dependencyEnvRawJson,formulaJson,proofJson}=markerMatch
      const acceptNameMatch=blocks[index].match(/^\(\* PROOF_TERM_ACCEPT ("(?:\\.|[^"\\])*") (l\d+) line (\d+) \*\)$/m)
      const acceptNameJson=acceptNameMatch?.[1]
      if(!acceptNameMatch||acceptNameMatch[2]!==id||Number(acceptNameMatch[3])!==Number(line)||markerLemma!==id||markerChecker!==checker.checkerName)
        throw Error(`source certificate marker is detached from its accepted theorem ${id}`)
      if(JSON.parse(markerNameJson)!==JSON.parse(acceptNameJson))
        throw Error(`source certificate name differs from proof-term acceptance for ${id}`)
      const formula=JSON.parse(formulaJson),proof=JSON.parse(proofJson)
      if(typeof formula!=='string'||typeof proof!=='string')
        throw Error(`source certificate payload is incomplete for ${id}`)
      const certificateSourceBlock=stripTrailingRejectMarkers(blocks[index])
      const certificateLine=certificateMarkers[0]
      const proofTermMarker=`(* PROOF_TERM_ACCEPT ${JSON.stringify(JSON.parse(markerNameJson))} ${id} line ${line} *)`
      const reconstructed=assertStrictSourceCertificateBlock({block:blocks[index],name:JSON.parse(markerNameJson),line:Number(line),lemma:id,
        checker:checker.checkerName,marker:certificateLine,proofTermMarker,
        typeRawJson,valueRawJson,dependencyEnvRawJson,formula,proof})
      const checkerStatement=withoutPreamble.match(new RegExp(`^lemma ${checker.checkerName}: "([^\\r\\n]*)"`,'m'))?.[1]
      if(!checkerStatement||checkerStatement!==`strict_cert_check [] (${proof}) (${formula})`)
        throw Error(`source certificate checker proposition differs from marker AST for ${id}`)
      if((certificateSourceBlock.match(new RegExp(`strict_cert_sound\\[OF ${checker.checkerName}\\]`,'g'))||[]).length!==1)
        throw Error(`source lemma ${id} does not consume its certificate checker`)
      const oracleGuard=`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${id} ${checker.checkerName}}) then () else error "oracle dependency: ${id}"\\<close>`
      if((certificateSourceBlock.match(/Thm_Deps\.all_oracles/g)||[]).length!==1||
        (certificateSourceBlock.match(/^ML /gm)||[]).length!==1||
        certificateSourceBlock.includes('axiomatization')||certificateSourceBlock.includes('sorry'))
        throw Error(`source certificate lemma or oracle guard was altered for ${id}`)
      // Isabelle escapes these delimiters as cartouches in the rendered file.
      const normalizedBlock=certificateSourceBlock.replaceAll('\\<open>','<open>').replaceAll('\\<close>','<close>')
      const normalizedGuard=oracleGuard.replaceAll('\\<open>','<open>').replaceAll('\\<close>','<close>')
      if(!normalizedBlock.includes(normalizedGuard))
        throw Error(`source certificate oracle guard differs from reviewed form for ${id}`)
      const checkerProof=`lemma ${checker.checkerName}: "${checkerStatement}"\n  by (simp add: strict_cert_check.simps)`
      if(checker.text.trimEnd()!==checkerProof)
        throw Error(`source certificate checker proof differs from the exact executable predicate for ${id}`)
      certificates.push({name:JSON.parse(markerNameJson),line:Number(line),lemma:id,
        checker:checker.checkerName,formula,proof,
        ...(reconstructed.normalization?{
          normalization:true,normalizationFacts:reconstructed.normalizationFacts,
          normalizationProof:reconstructed.normalizationProof,
          sourceBodyGoalText:reconstructed.sourceBodyGoalText,bodyGoalText:reconstructed.bodyGoalText
        }:{}),
        dependencyEnvRawJson:JSON.parse(dependencyEnvRawJson),
        markerSha256:createHash('sha256').update(certificateMarkers[0]).digest('hex'),
        checkedBlockSha256:createHash('sha256').update(checker.text+certificateSourceBlock).digest('hex')})
      blocks[index]=checker.text+blocks[index]
    }
  }
  for(const id of checkers.keys())if(!sourceIds.has(id))
    throw Error(`source certificate checker has no matching lemma ${id}`)
  const lemmaBlocks=new Map()
  for(const block of blocks){
    const match=block.match(/^lemma (l\d+):/m)
    if(!match)throw Error('strict split block is missing its source lemma')
    if(lemmaBlocks.has(match[1]))throw Error(`duplicate strict source lemma block ${match[1]}`)
    lemmaBlocks.set(match[1],block.slice(match.index))
  }
  return {header,blocks,lemmaBlocks,certificatePreamble,checkers:[...checkers.keys()],certificates}
}

export function renderStrictProofPart({plan,theoryName,blocks}){
  if(!plan||typeof theoryName!=='string'||!Array.isArray(blocks)||!blocks.length)
    throw Error('invalid strict theory part request')
  let header=plan.header.replace(new RegExp(`^theory (\\S+) imports ${STRICT_CERTIFICATE_IMPORT.replaceAll('.','\\.')} begin$`,'m'),
    'theory $1 imports Main begin')
    .replace(/^theory \S+ /,`theory ${theoryName} `)
  if(header===plan.header)throw Error('unable to rename strict split theory header')
  const carriesCertificate=blocks.some(block=>/^lemma strict_cert_checked_l\d+:/m.test(block))
  if(carriesCertificate&&!plan.certificatePreamble)
    throw Error('certificate source block has no checker preamble')
  if(carriesCertificate){
    const imported=header.replace(/^theory (\S+) imports Main begin$/m,
      `theory $1 imports ${STRICT_CERTIFICATE_IMPORT} begin`)
    if(imported===header)throw Error('certificate source block has an unsupported strict theory header')
    header=imported
  }
  return header+blocks.join('')+'end\n'
}

export function strictProofLemmaBlocks(sourceTheory){
  return splitStrictProofTheory(sourceTheory).lemmaBlocks
}
