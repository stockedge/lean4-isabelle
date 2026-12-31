const jsonString='"(?:\\\\.|[^"\\\\])*"'
const jsonStringArray=`\\[(?:\\s*${jsonString}(?:\\s*,\\s*${jsonString})*\\s*)?\\]`
const rejectLinePattern=new RegExp(`^\\(\\* PROOF_TERM_REJECT (${jsonString}) (${jsonString}) line ([1-9]\\d*)(?: deps (${jsonStringArray}) head (null|${jsonString}))? \\*\\)$`,'u')

// Accept only the canonical, whole-line comment form emitted by Bridge. A
// marker is unsafe to treat as a trailing comment if its JSON payload can
// open or close a nested Isabelle comment.
export function parseStrictProofRejectLine(line){
  if(typeof line!=='string')return null
  const match=line.match(rejectLinePattern)
  if(!match)return null
  try{
    const name=JSON.parse(match[1]),reason=JSON.parse(match[2])
    const lineNumber=Number(match[3])
    if(typeof name!=='string'||typeof reason!=='string'||!Number.isSafeInteger(lineNumber))return null
    const parsed={name,reason,line:lineNumber}
    if(match[4]!==undefined){
      const deps=JSON.parse(match[4]),head=match[5]==='null'?null:JSON.parse(match[5])
      if(!Array.isArray(deps)||deps.some(dep=>typeof dep!=='string')||
        (head!==null&&typeof head!=='string'))return null
      parsed.deps=deps
      parsed.head=head
    }
    if([name,reason,...(parsed.deps||[]),...(parsed.head===null||parsed.head===undefined?[]:[parsed.head])]
      .some(value=>value.includes('(*')||value.includes('*)')))return null
    const canonical=`(* PROOF_TERM_REJECT ${JSON.stringify(name)} ${JSON.stringify(reason)} line ${lineNumber}`+
      (match[4]===undefined?'':` deps ${JSON.stringify(parsed.deps)} head ${JSON.stringify(parsed.head)}`)+' *)'
    return canonical===line?parsed:null
  }catch{return null}
}

export function parseStrictProofMarkers(theory){
  const accepted=[],rejected=[]
  const accept=new RegExp(`\\(\\* PROOF_TERM_ACCEPT (${jsonString}) (l\\d+) line (\\d+) \\*\\)`,'g')
  const reject=new RegExp(`\\(\\* PROOF_TERM_REJECT (${jsonString}) (${jsonString}) line (\\d+)(?: deps (${jsonStringArray}) head (null|${jsonString}))? \\*\\)`,'g')
  for(const marker of theory.matchAll(accept))
    accepted.push({name:JSON.parse(marker[1]),lemma:marker[2],line:Number(marker[3])})
  for(const marker of theory.matchAll(reject)){
    const parsed={name:JSON.parse(marker[1]),reason:JSON.parse(marker[2]),line:Number(marker[3])}
    if(marker[4]!==undefined){
      parsed.deps=JSON.parse(marker[4])
      parsed.head=marker[5]==='null'?null:JSON.parse(marker[5])
    }
    rejected.push(parsed)
  }
  const acceptCount=(theory.match(/\(\* PROOF_TERM_ACCEPT /g)||[]).length
  const rejectCount=(theory.match(/\(\* PROOF_TERM_REJECT /g)||[]).length
  if(accepted.length!==acceptCount||rejected.length!==rejectCount)
    throw Error('malformed strict proof-term marker comment')
  return {accepted,rejected}
}
