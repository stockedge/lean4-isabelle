import {parseStrictProofRejectLine} from './strict-proof-markers.mjs'

function stripMetadata(expr){
  if(expr?.kind==='mdata')return stripMetadata(expr.body)
  return expr
}

function fail(message){throw Error(`unsupported strict raw certificate expression: ${message}`)}

function bvarIndex(expr){
  if(expr?.kind!=='bvar'||typeof expr.index!=='string'||!/^\d+$/.test(expr.index))return undefined
  const index=Number(expr.index)
  return Number.isSafeInteger(index)?index:undefined
}

function sortZero(expr){return expr?.kind==='sort'&&expr.level?.kind==='zero'}

function formulaOf(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    if(position<0)fail('formula uses an out-of-range bound variable')
    const binder=context[position]
    if(binder.kind!=='atom')fail('formula uses a proof binder as an atom')
    const atomIndex=context.slice(0,position+1).filter(item=>item.kind==='atom').length-1
    return {kind:'atom',index:atomIndex}
  }
  if(expr?.kind==='forallE'){
    const left=formulaOf(context,expr.domain)
    const right=formulaOf([...context,{kind:'proof'}],expr.body)
    return {kind:'imp',left,right}
  }
  fail(`formula node ${expr?.kind??'missing'} is outside the atom/implication fragment`)
}

function formulaText(formula){
  return formula.kind==='atom'?`SCAtom ${formula.index}`:
    `SCImp (${formulaText(formula.left)}) (${formulaText(formula.right)})`
}

function proofText(proof){
  return proof.kind==='hyp'?`SCHyp ${proof.index}`:`SCLam (${proofText(proof.body)})`
}

function formulaAsGoal(formula,dataNames){
  return formula.kind==='atom'?dataNames[formula.index]:
    `(${formulaAsGoal(formula.left,dataNames)} \\<longrightarrow> ${formulaAsGoal(formula.right,dataNames)})`
}

function goalFromExpr(context,rawExpr,dataNames){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='forallE'){
    if(sortZero(stripMetadata(expr.domain))){
      const name=`x${dataNames.length}`
      const rest=goalFromExpr([...context,{kind:'atom'}],expr.body,[...dataNames,name])
      return {full:`(\\<forall>${name}::bool. ${rest.full})`,body:rest.body,names:rest.names}
    }
    const premise=formulaOf(context,expr.domain)
    const left=formulaAsGoal(premise,dataNames)
    const rest=goalFromExpr([...context,{kind:'proof'}],expr.body,dataNames)
    return {full:`(${left} \\<longrightarrow> ${rest.full})`,body:rest.body,names:rest.names}
  }
  const conclusion=formulaOf(context,expr)
  const body=formulaAsGoal(conclusion,dataNames)
  return {full:body,body,names:dataNames}
}

function stableJson(value){
  if(Array.isArray(value))return `[${value.map(stableJson).join(',')}]`
  if(value&&typeof value==='object')return `{${Object.keys(value).sort().map(key=>`${JSON.stringify(key)}:${stableJson(value[key])}`).join(',')}}`
  return JSON.stringify(value)
}

export function reconstructStrictSourceCertificate({typeRaw,valueRaw}){
  if(!typeRaw||!valueRaw||typeof typeRaw!=='object'||typeof valueRaw!=='object')
    fail('type/value must be raw Expr JSON objects')
  const context=[],assumptions=[]
  let type=stripMetadata(typeRaw),value=stripMetadata(valueRaw)
  while(type?.kind==='forallE'){
    if(value?.kind!=='lam')fail('source value does not preserve the declaration binder structure')
    const domain=stripMetadata(type.domain),proofDomain=stripMetadata(value.domain)
    if(stableJson(domain)!==stableJson(proofDomain))fail('source lambda domain differs from its declaration binder')
    if(sortZero(domain)){
      context.push({kind:'atom'})
    }else{
      const premise=formulaOf(context,domain)
      assumptions.push(premise)
      context.push({kind:'proof'})
    }
    type=stripMetadata(type.body)
    value=stripMetadata(value.body)
  }
  if(value?.kind==='lam')fail('source proof has an extra lambda')
  let formula=formulaOf(context,type)
  for(const premise of assumptions.reverse())formula={kind:'imp',left:premise,right:formula}

  const index=bvarIndex(value)
  if(index===undefined)fail(`proof node ${value?.kind??'missing'} is not a direct assumption reference`)
  const position=context.length-1-index
  if(position<0||context[position]?.kind!=='proof')fail('proof does not reference an exact proposition assumption')
  const proofIndex=context.slice(position+1).filter(item=>item.kind==='proof').length
  let proof={kind:'hyp',index:proofIndex}
  for(const _premise of assumptions)proof={kind:'lam',body:proof}
  const goal=goalFromExpr([],typeRaw,[])
  return {formula:formulaText(formula),proof:proofText(proof),goalText:goal.full,
    bodyGoalText:formulaAsGoal(formula,goal.names),dataNames:goal.names}
}

export function assertStrictSourceCertificate({typeRawJson,valueRawJson,formula,proof}){
  if(typeof typeRawJson!=='string'||typeof valueRawJson!=='string')
    fail('raw Expr payloads must be encoded as JSON strings')
  const reconstructed=reconstructStrictSourceCertificate({
    typeRaw:JSON.parse(typeRawJson),valueRaw:JSON.parse(valueRawJson)})
  if(reconstructed.formula!==formula||reconstructed.proof!==proof)
    throw Error('source certificate AST does not match the exact raw Lean type/value expressions')
  return reconstructed
}

export function assertStrictSourceCertificateBlock({block,name,line,lemma,checker,marker,
  proofTermMarker,typeRawJson,valueRawJson,formula,proof}){
  const reconstructed=assertStrictSourceCertificate({typeRawJson,valueRawJson,formula,proof})
  const validName=`strict_cert_valid_${lemma}`
  const valuation=`(\\<lambda>i. nth [${reconstructed.dataNames.join(', ')}] i)`
  const fixed=reconstructed.dataNames.map(value=>`  fix ${value} :: bool`).join('\n')
  const proofBody=`proof (rule allI)+\n${fixed}\n`+
    `  have ${validName}: "strict_cert_holds ${valuation} (${formula})"\n`+
    `    by (rule strict_cert_sound[OF ${checker}])\n`+
    `  note ${validName} = ${validName}[unfolded strict_cert_holds.simps One_nat_def nth_Cons_Suc nth_Cons_0]\n`+
    `  show "${reconstructed.bodyGoalText}" using ${validName} .\nqed`
  const oracleGuard=`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${lemma} ${checker}}) then () else error "oracle dependency: ${lemma}"\\<close>`
  const expected=`lemma ${lemma}: "${reconstructed.goalText}"\n${proofTermMarker}\n${marker}\n${proofBody}\n${oracleGuard}`
  const normalized=block.replace(/\r\n/g,'\n').trimEnd()
  const rows=normalized.split('\n')
  while(parseStrictProofRejectLine(rows.at(-1)))rows.pop()
  const expectedRows=expected.split('\n')
  const mismatch=rows.findIndex((row,index)=>row!==expectedRows[index])
  if(mismatch>=0||rows.length!==expectedRows.length)
    throw Error(`source certificate source theorem block differs for ${name}:${line} at line ${mismatch+1}`)
  return reconstructed
}
