const jsonString='"(?:\\\\.|[^"\\\\])*"'
const jsonStringArray=`\\[(?:\\s*${jsonString}(?:\\s*,\\s*${jsonString})*\\s*)?\\]`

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
