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

function isabelleNat(index){
  if(!Number.isSafeInteger(index)||index<0)fail('natural index is invalid')
  if(index===0)return '0'
  return `(${`Suc (`.repeat(index-1)}Suc 0${')'.repeat(index-1)})`
}

function appParts(expr){
  const args=[]
  let head=stripMetadata(expr)
  while(head?.kind==='app'){
    args.unshift(head.argument)
    head=stripMetadata(head.function)
  }
  return {head,args}
}

function namedApp(expr,name,arity,levels=[]){
  const {head,args}=appParts(expr)
  if(head?.kind!=='const'||head.name!==name||stableJson(head.levels)!==stableJson(levels)||args.length!==arity)
    return undefined
  return args
}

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
  if(expr?.kind==='const'&&Array.isArray(expr.levels)&&expr.levels.length===0){
    if(expr.name==='True')return {kind:'true'}
    if(expr.name==='False')return {kind:'false'}
  }
  if(expr?.kind==='forallE'){
    const left=formulaOf(context,expr.domain)
    const right=formulaOf([...context,{kind:'proof',formula:left}],expr.body)
    return {kind:'imp',left,right}
  }
  const conjunction=namedApp(expr,'And',2)
  if(conjunction)return {kind:'and',left:formulaOf(context,conjunction[0]),right:formulaOf(context,conjunction[1])}
  fail(`formula node ${expr?.kind??'missing'} is outside the atom/implication fragment`)
}

function formulaText(formula){
  if(formula.kind==='atom')return `SCAtom ${isabelleNat(formula.index)}`
  if(formula.kind==='true')return 'SCTrue'
  if(formula.kind==='false')return 'SCFalse'
  return formula.kind==='imp'?`SCImp (${formulaText(formula.left)}) (${formulaText(formula.right)})`:
    `SCAnd (${formulaText(formula.left)}) (${formulaText(formula.right)})`
}

function exactConst(expr,name){
  const value=stripMetadata(expr)
  return value!==null&&typeof value==='object'&&Object.keys(value).sort().join(',')==='kind,levels,name'&&
    value.kind==='const'&&value.name===name&&Array.isArray(value.levels)&&value.levels.length===0
}

function certifiedTrivialEnvironment(evidence){
  return evidence!==null&&typeof evidence==='object'&&
    Object.keys(evidence).sort().join(',')==='levelParams,name,type,value'&&
    evidence.name==='trivial'&&Array.isArray(evidence.levelParams)&&evidence.levelParams.length===0&&
    exactConst(evidence.type,'True')&&exactConst(evidence.value,'True.intro')
}

function proofText(proof){
  if(proof.kind==='hyp')return `SCHyp ${isabelleNat(proof.index)}`
  if(proof.kind==='trueIntro')return 'SCTrueIntro'
  if(proof.kind==='falseElim')return `SCFalseElim (${formulaText(proof.target)}) (${proofText(proof.proof)})`
  if(proof.kind==='id')return `SCId (${proofText(proof.proof)})`
  if(proof.kind==='lam')return `SCLam (${proofText(proof.body)})`
  if(proof.kind==='app')return `SCApp (${formulaText(proof.domain)}) (${proofText(proof.function)}) (${proofText(proof.argument)})`
  if(proof.kind==='andIntro')return `SCAndIntro (${proofText(proof.left)}) (${proofText(proof.right)})`
  if(proof.kind==='andLeft')return `SCAndLeft (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.proof)})`
  if(proof.kind==='andRight')return `SCAndRight (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.proof)})`
  fail(`proof constructor ${proof.kind} is unsupported`)
}

function proofOf(context,rawExpr,trivialEnvironment=null){
  const expr=stripMetadata(rawExpr)
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    if(position<0||context[position]?.kind!=='proof')fail('proof references an out-of-range or non-proof binder')
    const proofIndex=context.slice(position+1).filter(item=>item.kind==='proof').length
    return {proof:{kind:'hyp',index:proofIndex},formula:context[position].formula,usesTrivial:false}
  }
  if(exactConst(expr,'trivial')){
    if(!certifiedTrivialEnvironment(trivialEnvironment))
      fail('trivial requires exact exported declaration type/body evidence with no universe parameters')
    return {proof:{kind:'trueIntro'},formula:{kind:'true'},usesTrivial:true}
  }
  const expressionHead=appParts(expr).head
  if(expressionHead?.kind==='const'&&expressionHead.name==='False.elim'&&
      stableJson(expressionHead.levels)!==stableJson([{kind:'zero'}]))
    fail('False.elim has an unsupported universe level')
  const trueIntro=namedApp(expr,'True.intro',0)
  if(trueIntro)return {proof:{kind:'trueIntro'},formula:{kind:'true'},usesTrivial:false}
  const falseElim=namedApp(expr,'False.elim',2,[{kind:'zero'}])
  if(falseElim){
    const target=formulaOf(context,falseElim[0])
    const contradiction=proofOf(context,falseElim[1],trivialEnvironment)
    if(contradiction.formula?.kind!=='false')fail('False.elim argument is not an exact False proof')
    return {proof:{kind:'falseElim',target,proof:contradiction.proof},formula:target,
      usesTrivial:contradiction.usesTrivial}
  }
  const idWrapper=namedApp(expr,'id',2,[{kind:'zero'}])
  if(idWrapper){
    if(bvarIndex(stripMetadata(idWrapper[1]))===undefined)
      fail('id wrapper must contain one direct local proof reference')
    const declaredType=formulaOf(context,idWrapper[0])
    const argument=proofOf(context,idWrapper[1],trivialEnvironment)
    if(stableJson(declaredType)!==stableJson(argument.formula))
      fail('id wrapper type argument differs from its exact proof argument')
    return {proof:{kind:'id',proof:argument.proof},formula:argument.formula,usesTrivial:argument.usesTrivial}
  }
  const idHead=appParts(expr).head
  if(idHead?.kind==='const'&&idHead.name==='id')
    fail('id wrapper has unsupported universe or application shape')
  const intro=namedApp(expr,'And.intro',4)
  if(intro){
    const left=formulaOf(context,intro[0]),right=formulaOf(context,intro[1])
    const leftProof=proofOf(context,intro[2],trivialEnvironment),rightProof=proofOf(context,intro[3],trivialEnvironment)
    if(stableJson(leftProof.formula)!==stableJson(left)||stableJson(rightProof.formula)!==stableJson(right))
      fail('conjunction introduction proofs do not match their exact component types')
    return {proof:{kind:'andIntro',left:leftProof.proof,right:rightProof.proof},formula:{kind:'and',left,right},
      usesTrivial:leftProof.usesTrivial||rightProof.usesTrivial}
  }
  const leftProjection=namedApp(expr,'And.left',3)
  const rightProjection=namedApp(expr,'And.right',3)
  if(leftProjection||rightProjection){
    const args=leftProjection||rightProjection
    const left=formulaOf(context,args[0]),right=formulaOf(context,args[1])
    const pair=proofOf(context,args[2],trivialEnvironment)
    if(stableJson(pair.formula)!==stableJson({kind:'and',left,right}))
      fail('conjunction projection argument has a different exact pair type')
    const isLeft=Boolean(leftProjection)
    return {proof:{kind:isLeft?'andLeft':'andRight',left,right,proof:pair.proof},formula:isLeft?left:right,
      usesTrivial:pair.usesTrivial}
  }
  if(expr?.kind==='app'){
    const fn=proofOf(context,expr.function,trivialEnvironment),argument=proofOf(context,expr.argument,trivialEnvironment)
    if(fn.formula?.kind!=='imp'||stableJson(fn.formula.left)!==stableJson(argument.formula))
      fail('proof application argument does not match the exact implication premise')
    return {proof:{kind:'app',domain:fn.formula.left,function:fn.proof,argument:argument.proof},
      formula:fn.formula.right,usesTrivial:fn.usesTrivial||argument.usesTrivial}
  }
  fail(`proof node ${expr?.kind??'missing'} is not a supported local proof or checked conjunction constructor`)
}

function formulaAsGoal(formula,dataNames){
  if(formula.kind==='atom')return dataNames[formula.index]
  if(formula.kind==='true')return 'True'
  if(formula.kind==='false')return 'False'
  return formula.kind==='imp'?`(${formulaAsGoal(formula.left,dataNames)} \\<longrightarrow> ${formulaAsGoal(formula.right,dataNames)})`:
    `(${formulaAsGoal(formula.left,dataNames)} \\<and> ${formulaAsGoal(formula.right,dataNames)})`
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

export function reconstructStrictSourceCertificate({typeRaw,valueRaw,trivialEnvironment=null}){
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
      context.push({kind:'proof',formula:premise})
    }
    type=stripMetadata(type.body)
    value=stripMetadata(value.body)
  }
  if(value?.kind==='lam')fail('source proof has an extra lambda')
  const conclusionFormula=formulaOf(context,type)
  let formula=conclusionFormula
  for(const premise of assumptions.reverse())formula={kind:'imp',left:premise,right:formula}

  const bodyProof=proofOf(context,value,trivialEnvironment)
  if((trivialEnvironment!==null)!==bodyProof.usesTrivial)
    fail('trivial environment evidence is not bound to an exact supported source proof occurrence')
  if(stableJson(bodyProof.formula)!==stableJson(conclusionFormula))
    fail('source proof term does not have the exact declaration conclusion type')
  let proof=bodyProof.proof
  for(const _premise of assumptions)proof={kind:'lam',body:proof}
  const goal=goalFromExpr([],typeRaw,[])
  return {formula:formulaText(formula),proof:proofText(proof),goalText:goal.full,
    bodyGoalText:formulaAsGoal(formula,goal.names),dataNames:goal.names}
}

export function assertStrictSourceCertificate({typeRawJson,valueRawJson,trivialEnvRawJson='null',formula,proof}){
  if(typeof typeRawJson!=='string'||typeof valueRawJson!=='string')
    fail('raw Expr payloads must be encoded as JSON strings')
  if(typeof trivialEnvRawJson!=='string')fail('trivial declaration evidence must be an encoded JSON string')
  const trivialEnvironment=JSON.parse(trivialEnvRawJson)
  const reconstructed=reconstructStrictSourceCertificate({
    typeRaw:JSON.parse(typeRawJson),valueRaw:JSON.parse(valueRawJson),trivialEnvironment})
  if(reconstructed.formula!==formula||reconstructed.proof!==proof)
    throw Error('source certificate AST does not match the exact raw Lean type/value expressions')
  return reconstructed
}

export function assertStrictSourceCertificateBlock({block,name,line,lemma,checker,marker,
  proofTermMarker,typeRawJson,valueRawJson,trivialEnvRawJson='null',formula,proof}){
  const reconstructed=assertStrictSourceCertificate({typeRawJson,valueRawJson,trivialEnvRawJson,formula,proof})
  const validName=`strict_cert_valid_${lemma}`
  const valuation=`(\\<lambda>i. nth [${reconstructed.dataNames.join(', ')}] i)`
  const fixed=reconstructed.dataNames.map(value=>`  fix ${value} :: bool`).join('\n')
  const proofStart=reconstructed.dataNames.length===0?'proof -\n':'proof (rule allI)+\n'
  const proofBody=proofStart+`${fixed}\n`+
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
