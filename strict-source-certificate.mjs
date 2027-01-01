import {parseStrictProofRejectLine} from './strict-proof-markers.mjs'
import {createHash} from 'node:crypto'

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

const natType={kind:'const',name:'Nat',levels:[]}
const natReflLevels=[{kind:'succ',of:{kind:'zero'}}]

function natTermOf(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    if(position<0||context[position]?.kind!=='nat')
      fail('Nat term references an out-of-range or non-Nat data binder')
    const natIndex=context.slice(0,position+1).filter(item=>item.kind==='nat').length-1
    return {kind:'variable',index:natIndex}
  }
  if(expr?.kind==='lit'&&expr.literalKind==='nat'&&typeof expr.value==='string'&&/^(0|[1-9][0-9]*)$/.test(expr.value))
    return {kind:'literal',value:expr.value}
  if(expr?.kind==='const'&&expr.name==='Nat.zero'&&stableJson(expr.levels)===stableJson([]))
    return {kind:'zero'}
  const successor=namedApp(expr,'Nat.succ',1)
  if(successor)return {kind:'successor',term:natTermOf(context,successor[0])}
  const ofNat=namedApp(expr,'OfNat.ofNat',3,[{kind:'zero'}])
  if(ofNat){
    if(stableJson(ofNat[0])!==stableJson(natType))fail('OfNat certificate carrier is not exactly Nat')
    const numeral=stripMetadata(ofNat[1])
    if(numeral?.kind!=='lit'||numeral.literalKind!=='nat'||typeof numeral.value!=='string'||!/^(0|[1-9][0-9]*)$/.test(numeral.value))
      fail('OfNat certificate value is not one canonical natural literal')
    const expectedInstance={kind:'app',function:{kind:'const',name:'instOfNatNat',levels:[]},argument:ofNat[1]}
    if(stableJson(ofNat[2])!==stableJson(expectedInstance))
      fail('OfNat certificate instance is not the exact canonical Nat instance')
    return {kind:'ofNat',value:numeral.value}
  }
  const head=appParts(expr).head
  if(head?.kind==='const'&&['Nat.succ','OfNat.ofNat'].includes(head.name))
    fail('Nat constructor has an unsupported exact application or universe shape')
  fail(`Nat term node ${expr?.kind??'missing'} is outside the exact literal/successor/OfNat fragment`)
}

function natTermText(term){
  if(term.kind==='variable')return `SCNatVariable (${isabelleNat(term.index)})`
  if(term.kind==='zero')return 'SCNatZero'
  if(term.kind==='ofNat')return `SCNatOfNat ${term.value}`
  if(term.kind==='literal')return `SCNatLiteral ${term.value}`
  if(term.kind==='successor')return `SCNatSuccessor (${natTermText(term.term)})`
  fail(`Nat certificate node ${term.kind} is unsupported`)
}

function natTermGoal(term,natNames,typed=false){
  if(term.kind==='variable'){
    if(!natNames[term.index])fail('Nat certificate variable has no source Nat binder')
    return natNames[term.index]
  }
  if(term.kind==='zero')return '(0::nat)'
  if(term.kind==='ofNat')return `(${term.value}::nat)`
  if(term.kind==='literal')return `(${term.value}::nat)`
  if(term.kind==='successor')return `(Suc ${natTermGoal(term.term,natNames,true)})`
  fail(`Nat certificate node ${term.kind} is unsupported`)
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
  const equality=namedApp(expr,'Eq',3,natReflLevels)
  if(equality){
    if(stableJson(equality[0])!==stableJson(natType))fail('certificate equality carrier is not exactly Nat')
    return {kind:'natEq',left:natTermOf(context,equality[1]),right:natTermOf(context,equality[2])}
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='Eq')
    fail('equality formula has an unsupported exact universe or application shape')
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
  fail(`formula node ${expr?.kind??'missing'} is outside the atom/implication/Nat-equality fragment`)
}

function formulaText(formula){
  if(formula.kind==='atom')return `SCAtom ${isabelleNat(formula.index)}`
  if(formula.kind==='true')return 'SCTrue'
  if(formula.kind==='false')return 'SCFalse'
  if(formula.kind==='natEq')return `SCNatEq (${natTermText(formula.left)}) (${natTermText(formula.right)})`
  return formula.kind==='imp'?`SCImp (${formulaText(formula.left)}) (${formulaText(formula.right)})`:
    `SCAnd (${formulaText(formula.left)}) (${formulaText(formula.right)})`
}

function exactConst(expr,name){
  const value=stripMetadata(expr)
  return value!==null&&typeof value==='object'&&Object.keys(value).sort().join(',')==='kind,levels,name'&&
    value.kind==='const'&&value.name===name&&Array.isArray(value.levels)&&value.levels.length===0
}

function appExpr(head,...args){
  return args.reduce((fn,argument)=>({kind:'app',function:fn,argument}),head)
}

const eqUniverse={kind:'param',name:'u'}
const eqUniverseLevels=[eqUniverse]
const eqRecLevels=[{kind:'zero'},eqUniverse]
const rawBvar=index=>({kind:'bvar',index:String(index)})
const rawConst=(name,levels=[])=>({kind:'const',name,levels})
const rawBinder=(kind,name,domain,body,binderInfo='default')=>({kind,name,binderInfo,domain,body})
const rawEq=(carrier,left,right)=>appExpr(rawConst('Eq',eqUniverseLevels),carrier,left,right)

function sameRawDeclarationExpr(actual,expected){
  if(actual===expected)return true
  if(!actual||!expected||typeof actual!=='object'||typeof expected!=='object')return false
  if(Array.isArray(actual)||Array.isArray(expected))
    return Array.isArray(actual)&&Array.isArray(expected)&&actual.length===expected.length&&
      actual.every((item,index)=>sameRawDeclarationExpr(item,expected[index]))
  const ignoredKeys=new Set(['name'])
  const keys=value=>Object.keys(value).filter(key=>!(value.kind==='lam'||value.kind==='forallE')||!ignoredKeys.has(key)).sort()
  const actualKeys=keys(actual),expectedKeys=keys(expected)
  return stableJson(actualKeys)===stableJson(expectedKeys)&&
    actualKeys.every(key=>sameRawDeclarationExpr(actual[key],expected[key]))
}
function exactEqDeclarationShape(entry,name){
  const sortAlpha={kind:'sort',level:eqUniverse}
  const q=(name,domain,body,info='implicit')=>rawBinder('forallE',name,domain,body,info)
  const l=(name,domain,body,info='implicit')=>rawBinder('lam',name,domain,body,info)
  let expectedType,expectedValue
  if(name==='Eq.symm'){
    const result=rawEq(rawBvar(3),rawBvar(1),rawBvar(2))
    const hType=rawEq(rawBvar(2),rawBvar(1),rawBvar(0))
    const h=q('h',hType,result,'default')
    const b=q('b',rawBvar(1),h)
    const a=q('a',rawBvar(0),b)
    expectedType=q('α',sortAlpha,a)

    const motiveBody=rawEq(rawBvar(5),rawBvar(1),rawBvar(4))
    const motiveH=l('h',rawEq(rawBvar(4),rawBvar(3),rawBvar(0)),motiveBody,'default')
    const motive=l('x',rawBvar(3),motiveH,'default')
    const rec=appExpr(rawConst('Eq.rec',eqRecLevels),rawBvar(3),rawBvar(2),motive,
      appExpr(rawConst('rfl',eqUniverseLevels),rawBvar(3),rawBvar(2)),rawBvar(1),rawBvar(0))
    const proof=l('h',hType,rec,'default')
    const bLam=l('b',rawBvar(1),proof)
    const aLam=l('a',rawBvar(0),bLam)
    expectedValue=l('α',sortAlpha,aLam)
  }else{
    const result=rawEq(rawBvar(5),rawBvar(4),rawBvar(2))
    const h2=q('h₂',rawEq(rawBvar(4),rawBvar(2),rawBvar(1)),result,'default')
    const h1=q('h₁',rawEq(rawBvar(3),rawBvar(2),rawBvar(1)),h2,'default')
    const c=q('c',rawBvar(2),h1)
    const b=q('b',rawBvar(1),c)
    const a=q('a',rawBvar(0),b)
    expectedType=q('α',sortAlpha,a)

    const motiveBody=rawEq(rawBvar(7),rawBvar(6),rawBvar(1))
    const motiveH=l('h',rawEq(rawBvar(6),rawBvar(4),rawBvar(0)),motiveBody,'default')
    const motive=l('x',rawBvar(5),motiveH,'default')
    const rec=appExpr(rawConst('Eq.rec',eqRecLevels),rawBvar(5),rawBvar(3),motive,
      rawBvar(1),rawBvar(2),rawBvar(0))
    const proof2=l('h₂',rawEq(rawBvar(4),rawBvar(2),rawBvar(1)),rec,'default')
    const proof1=l('h₁',rawEq(rawBvar(3),rawBvar(2),rawBvar(1)),proof2,'default')
    const cLam=l('c',rawBvar(2),proof1)
    const bLam=l('b',rawBvar(1),cLam)
    const aLam=l('a',rawBvar(0),bLam)
    expectedValue=l('α',sortAlpha,aLam)
  }
  const typeMatches=sameRawDeclarationExpr(entry.type,expectedType)
  const valueMatches=sameRawDeclarationExpr(entry.value,expectedValue)
  return typeMatches&&valueMatches
}

const recoveredDeclarationKeys='kind,levelParams,name,publicKind,publicLevelParams,publicType,sourceAxioms,sourceImportMode,sourceKind,sourceModuleIndex,sourceOrigin,sourceVersion,type,value,visibleModuleIndex,visibleOrigin'
function normalizeRecoveredDeclaration(entry,name){
  if(entry.kind!=='recovered')return entry
  if(Object.keys(entry).sort().join(',')!==recoveredDeclarationKeys)return null
  if(!['Eq.symm','Eq.trans','rfl'].includes(name)||entry.sourceKind!=='theorem'&&entry.sourceKind!=='definition'||
    entry.publicKind!=='axiom'||entry.visibleOrigin!=='Init.Prelude'||entry.sourceOrigin!=='Init.Prelude'||
    entry.sourceImportMode!=='OLeanLevel.private'||
    entry.sourceVersion!=='leanprover/lean4:v4.37.1'||
    !Number.isSafeInteger(entry.visibleModuleIndex)||entry.visibleModuleIndex<0||
    entry.sourceModuleIndex!==entry.visibleModuleIndex||
    stableJson(entry.publicType)!==stableJson(entry.type)||
    stableJson(entry.publicLevelParams)!==stableJson(entry.levelParams))return null
  const expectedSourceAxioms=entry.sourceKind==='definition'?[]:[name]
  if(stableJson(entry.sourceAxioms)!==stableJson(expectedSourceAxioms))return null
  return {name:entry.name,kind:entry.sourceKind,levelParams:entry.levelParams,type:entry.type,value:entry.value}
}

function certifiedSourceDependency(evidence,name){
  if(!Array.isArray(evidence))return false
  const entry=evidence.find(item=>item?.name===name)
  if(!entry)return false
  const sourceEntry=normalizeRecoveredDeclaration(entry,name)
  if(!sourceEntry)return false
  const entryKeys=Object.keys(sourceEntry).sort().join(',')
  if(entryKeys!=='kind,levelParams,name,type,value'&&entryKeys!=='kind,levelParams,name,type')return false
  if(name==='trivial')return sourceEntry.kind==='theorem'&&Array.isArray(sourceEntry.levelParams)&&sourceEntry.levelParams.length===0&&
    exactConst(sourceEntry.type,'True')&&exactConst(sourceEntry.value,'True.intro')
  if(name==='rfl'){
    const level={kind:'param',name:'u'}
    const bvar=index=>({kind:'bvar',index:String(index)})
    const constant=(constName,levels)=>({kind:'const',name:constName,levels})
    const binder=(kind,binderName,domain,body)=>({kind,name:binderName,binderInfo:'implicit',domain,body})
    const alphaSort={kind:'sort',level}
    const eqType=appExpr(constant('Eq',[level]),bvar(1),bvar(0),bvar(0))
    const reflValue=appExpr(constant('Eq.refl',[level]),bvar(1),bvar(0))
    const expectedType=binder('forallE','α',alphaSort,binder('forallE','a',bvar(0),eqType))
    const expectedValue=binder('lam','α',alphaSort,binder('lam','a',bvar(0),reflValue))
    return sourceEntry.kind==='definition'&&Array.isArray(sourceEntry.levelParams)&&sourceEntry.levelParams.length===1&&
      sourceEntry.levelParams[0]==='u'&&stableJson(sourceEntry.type)===stableJson(expectedType)&&
      stableJson(sourceEntry.value)===stableJson(expectedValue)
  }
  // The hashes pin the exact exported entries; the structural matcher below also
  // checks their polymorphic equality-recursor schemas independently.
  const exactHashes={
    'Eq.symm':'515398b751e09782c630a4df798bd34541e8b1e7d1c1b4e2dc52cd50506847fe',
    'Eq.trans':'590a57d99da455c6c8cbec95d4c8640d46e5cbc7b561c9c3f1ebd4178eae124c'
  }
  if(Object.hasOwn(exactHashes,name)){
    if(!Array.isArray(sourceEntry.levelParams)||sourceEntry.levelParams.length!==1||sourceEntry.levelParams[0]!=='u'||
      !exactEqDeclarationShape(sourceEntry,name))return false
    return sourceEntry.kind==='theorem'&&entryKeys==='kind,levelParams,name,type,value'&&
      createHash('sha256').update(stableJson(sourceEntry)).digest('hex')===exactHashes[name]
  }
  return false
}

const primitiveSourceConstants=new Set(['Eq','Eq.rec','Eq.refl','True','True.intro'])
function collectRawConstants(expr,result=new Set()){
  if(!expr||typeof expr!=='object')return result
  if(expr.kind==='const'&&typeof expr.name==='string')result.add(expr.name)
  for(const value of Object.values(expr)){
    if(Array.isArray(value))for(const item of value)collectRawConstants(item,result)
    else if(value&&typeof value==='object')collectRawConstants(value,result)
  }
  return result
}

function expectedSourceDependencyClosure(roots,evidence){
  const byName=new Map()
  for(const item of evidence){
    if(byName.has(item?.name))fail('dependency evidence must exactly match used source constants: duplicate declaration')
    byName.set(item?.name,item)
  }
  const pending=[...new Set(roots)],required=new Set()
  while(pending.length){
    const name=pending.pop()
    if(primitiveSourceConstants.has(name)||required.has(name))continue
    const item=byName.get(name)
    if(!item)fail(`dependency evidence is missing transitive declaration ${name}`)
    if(!certifiedSourceDependency(evidence,name))fail(`dependency declaration ${name} lacks exact exported type/body evidence`)
    required.add(name)
    for(const dependency of collectRawConstants(item.type))pending.push(dependency)
    if(item.value!==undefined)
      for(const dependency of collectRawConstants(item.value))pending.push(dependency)
  }
  return [...required].sort()
}

function proofText(proof){
  if(proof.kind==='hyp')return `SCHyp ${isabelleNat(proof.index)}`
  if(proof.kind==='trueIntro')return 'SCTrueIntro'
  if(proof.kind==='falseElim')return `SCFalseElim (${formulaText(proof.target)}) (${proofText(proof.proof)})`
  if(proof.kind==='id')return `SCId (${proofText(proof.proof)})`
  if(proof.kind==='natRefl')return `SCNatRefl (${natTermText(proof.term)})`
  if(proof.kind==='natSymm')return `SCNatSymm (${natTermText(proof.left)}) (${natTermText(proof.right)}) (${proofText(proof.proof)})`
  if(proof.kind==='natTrans')return `SCNatTrans (${natTermText(proof.left)}) (${natTermText(proof.middle)}) (${natTermText(proof.right)}) (${proofText(proof.leftProof)}) (${proofText(proof.rightProof)})`
  if(proof.kind==='lam')return `SCLam (${proofText(proof.body)})`
  if(proof.kind==='app')return `SCApp (${formulaText(proof.domain)}) (${proofText(proof.function)}) (${proofText(proof.argument)})`
  if(proof.kind==='andIntro')return `SCAndIntro (${proofText(proof.left)}) (${proofText(proof.right)})`
  if(proof.kind==='andLeft')return `SCAndLeft (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.proof)})`
  if(proof.kind==='andRight')return `SCAndRight (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.proof)})`
  fail(`proof constructor ${proof.kind} is unsupported`)
}

function proofOf(context,rawExpr,dependencyEvidence=[]){
  const expr=stripMetadata(rawExpr)
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    if(position<0||context[position]?.kind!=='proof')fail('proof references an out-of-range or non-proof binder')
    const proofIndex=context.slice(position+1).filter(item=>item.kind==='proof').length
    return {proof:{kind:'hyp',index:proofIndex},formula:context[position].formula,dependencies:[]}
  }
  if(exactConst(expr,'trivial')){
    if(!certifiedSourceDependency(dependencyEvidence,'trivial'))
      fail('trivial requires exact exported declaration type/body evidence with no universe parameters')
    return {proof:{kind:'trueIntro'},formula:{kind:'true'},dependencies:['trivial']}
  }
  const expressionHead=appParts(expr).head
  if(expressionHead?.kind==='const'&&expressionHead.name==='False.elim'&&
      stableJson(expressionHead.levels)!==stableJson([{kind:'zero'}]))
    fail('False.elim has an unsupported universe level')
  const trueIntro=namedApp(expr,'True.intro',0)
  if(trueIntro)return {proof:{kind:'trueIntro'},formula:{kind:'true'},dependencies:[]}
  const eqRefl=namedApp(expr,'Eq.refl',2,natReflLevels)
  if(eqRefl){
    if(stableJson(eqRefl[0])!==stableJson(natType))fail('Eq.refl certificate carrier is not exactly Nat')
    const term=natTermOf(context,eqRefl[1])
    return {proof:{kind:'natRefl',term},formula:{kind:'natEq',left:term,right:term},dependencies:[]}
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='Eq.refl')
    fail('Eq.refl has an unsupported exact universe or application shape')
  const rfl=namedApp(expr,'rfl',2,natReflLevels)
  if(rfl){
    if(!certifiedSourceDependency(dependencyEvidence,'rfl'))
      fail('rfl requires exact exported declaration type/body evidence')
    if(stableJson(rfl[0])!==stableJson(natType))fail('rfl certificate carrier is not exactly Nat')
    const term=natTermOf(context,rfl[1])
    return {proof:{kind:'natRefl',term},formula:{kind:'natEq',left:term,right:term},dependencies:['rfl']}
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='rfl')
    fail('rfl has an unsupported exact universe or application shape')
  const eqSymm=namedApp(expr,'Eq.symm',4,natReflLevels)
  if(eqSymm){
    if(!certifiedSourceDependency(dependencyEvidence,'Eq.symm'))
      fail('Eq.symm requires exact exported declaration type/body evidence')
    if(stableJson(eqSymm[0])!==stableJson(natType))fail('Eq.symm certificate carrier is not exactly Nat')
    const left=natTermOf(context,eqSymm[1]),right=natTermOf(context,eqSymm[2])
    const premise=proofOf(context,eqSymm[3],dependencyEvidence)
    if(stableJson(premise.formula)!==stableJson({kind:'natEq',left,right}))
      fail('Eq.symm premise does not match its exact Nat endpoints')
    return {proof:{kind:'natSymm',left,right,proof:premise.proof},
      formula:{kind:'natEq',left:right,right:left},dependencies:['Eq.symm',...premise.dependencies]}
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='Eq.symm')
    fail('Eq.symm has an unsupported exact universe or application shape')
  const eqTrans=namedApp(expr,'Eq.trans',6,natReflLevels)
  if(eqTrans){
    if(!certifiedSourceDependency(dependencyEvidence,'Eq.trans'))
      fail('Eq.trans requires exact exported declaration type/body evidence')
    if(stableJson(eqTrans[0])!==stableJson(natType))fail('Eq.trans certificate carrier is not exactly Nat')
    const left=natTermOf(context,eqTrans[1]),middle=natTermOf(context,eqTrans[2]),right=natTermOf(context,eqTrans[3])
    const leftPremise=proofOf(context,eqTrans[4],dependencyEvidence)
    const rightPremise=proofOf(context,eqTrans[5],dependencyEvidence)
    if(stableJson(leftPremise.formula)!==stableJson({kind:'natEq',left,right:middle}))
      fail('Eq.trans first premise does not match its exact Nat endpoints and middle term')
    if(stableJson(rightPremise.formula)!==stableJson({kind:'natEq',left:middle,right}))
      fail('Eq.trans second premise does not match its exact Nat middle term and endpoint')
    return {proof:{kind:'natTrans',left,middle,right,leftProof:leftPremise.proof,rightProof:rightPremise.proof},
      formula:{kind:'natEq',left,right},
      dependencies:['Eq.trans',...new Set([...leftPremise.dependencies,...rightPremise.dependencies])]}
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='Eq.trans')
    fail('Eq.trans has an unsupported exact universe or application shape')
  const falseElim=namedApp(expr,'False.elim',2,[{kind:'zero'}])
  if(falseElim){
    const target=formulaOf(context,falseElim[0])
    const contradiction=proofOf(context,falseElim[1],dependencyEvidence)
    if(contradiction.formula?.kind!=='false')fail('False.elim argument is not an exact False proof')
    return {proof:{kind:'falseElim',target,proof:contradiction.proof},formula:target,
      dependencies:contradiction.dependencies}
  }
  const idWrapper=namedApp(expr,'id',2,[{kind:'zero'}])
  if(idWrapper){
    if(bvarIndex(stripMetadata(idWrapper[1]))===undefined)
      fail('id wrapper must contain one direct local proof reference')
    const declaredType=formulaOf(context,idWrapper[0])
    const argument=proofOf(context,idWrapper[1],dependencyEvidence)
    if(stableJson(declaredType)!==stableJson(argument.formula))
      fail('id wrapper type argument differs from its exact proof argument')
    return {proof:{kind:'id',proof:argument.proof},formula:argument.formula,dependencies:argument.dependencies}
  }
  const idHead=appParts(expr).head
  if(idHead?.kind==='const'&&idHead.name==='id')
    fail('id wrapper has unsupported universe or application shape')
  const intro=namedApp(expr,'And.intro',4)
  if(intro){
    const left=formulaOf(context,intro[0]),right=formulaOf(context,intro[1])
    const leftProof=proofOf(context,intro[2],dependencyEvidence),rightProof=proofOf(context,intro[3],dependencyEvidence)
    if(stableJson(leftProof.formula)!==stableJson(left)||stableJson(rightProof.formula)!==stableJson(right))
      fail('conjunction introduction proofs do not match their exact component types')
    return {proof:{kind:'andIntro',left:leftProof.proof,right:rightProof.proof},formula:{kind:'and',left,right},
      dependencies:[...new Set([...leftProof.dependencies,...rightProof.dependencies])]}
  }
  const leftProjection=namedApp(expr,'And.left',3)
  const rightProjection=namedApp(expr,'And.right',3)
  if(leftProjection||rightProjection){
    const args=leftProjection||rightProjection
    const left=formulaOf(context,args[0]),right=formulaOf(context,args[1])
    const pair=proofOf(context,args[2],dependencyEvidence)
    if(stableJson(pair.formula)!==stableJson({kind:'and',left,right}))
      fail('conjunction projection argument has a different exact pair type')
    const isLeft=Boolean(leftProjection)
    return {proof:{kind:isLeft?'andLeft':'andRight',left,right,proof:pair.proof},formula:isLeft?left:right,
      dependencies:pair.dependencies}
  }
  if(expr?.kind==='app'){
    const fn=proofOf(context,expr.function,dependencyEvidence),argument=proofOf(context,expr.argument,dependencyEvidence)
    if(fn.formula?.kind!=='imp'||stableJson(fn.formula.left)!==stableJson(argument.formula))
      fail('proof application argument does not match the exact implication premise')
    return {proof:{kind:'app',domain:fn.formula.left,function:fn.proof,argument:argument.proof},
      formula:fn.formula.right,dependencies:[...new Set([...fn.dependencies,...argument.dependencies])]}
  }
  fail(`proof node ${expr?.kind??'missing'} is not a supported local proof or checked conjunction constructor`)
}

function formulaAsGoal(formula,propNames,natNames,typedNat=false){
  if(formula.kind==='atom')return propNames[formula.index]
  if(formula.kind==='true')return 'True'
  if(formula.kind==='false')return 'False'
  if(formula.kind==='natEq')return `(${natTermGoal(formula.left,natNames,typedNat)} = ${natTermGoal(formula.right,natNames,typedNat)})`
  return formula.kind==='imp'?`(${formulaAsGoal(formula.left,propNames,natNames,typedNat)} \\<longrightarrow> ${formulaAsGoal(formula.right,propNames,natNames,typedNat)})`:
    `(${formulaAsGoal(formula.left,propNames,natNames,typedNat)} \\<and> ${formulaAsGoal(formula.right,propNames,natNames,typedNat)})`
}

function goalFromExpr(context,rawExpr,dataNames,propNames=[],natNames=[]){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='forallE'){
    if(sortZero(stripMetadata(expr.domain))){
      const name=`x${dataNames.length}`
      const rest=goalFromExpr([...context,{kind:'atom'}],expr.body,[...dataNames,name],[...propNames,name],natNames)
      return {full:`(\\<forall>${name}::bool. ${rest.full})`,body:rest.body,names:rest.names,
        propNames:rest.propNames,natNames:rest.natNames}
    }
    if(stableJson(stripMetadata(expr.domain))===stableJson(natType)){
      const name=`x${dataNames.length}`
      const rest=goalFromExpr([...context,{kind:'nat'}],expr.body,[...dataNames,name],propNames,[...natNames,name])
      return {full:`(\\<forall>${name}::nat. ${rest.full})`,body:rest.body,names:rest.names,
        propNames:rest.propNames,natNames:rest.natNames}
    }
    const premise=formulaOf(context,expr.domain)
    const left=formulaAsGoal(premise,propNames,natNames,true)
    const rest=goalFromExpr([...context,{kind:'proof',formula:premise}],expr.body,dataNames,propNames,natNames)
    return {full:`(${left} \\<longrightarrow> ${rest.full})`,body:rest.body,names:rest.names,
      propNames:rest.propNames,natNames:rest.natNames}
  }
  const conclusion=formulaOf(context,expr)
  const body=formulaAsGoal(conclusion,propNames,natNames,true)
  return {full:body,body,names:dataNames,propNames,natNames}
}

function stableJson(value){
  if(Array.isArray(value))return `[${value.map(stableJson).join(',')}]`
  if(value&&typeof value==='object')return `{${Object.keys(value).sort().map(key=>`${JSON.stringify(key)}:${stableJson(value[key])}`).join(',')}}`
  return JSON.stringify(value)
}

export function reconstructStrictSourceCertificate({typeRaw,valueRaw,dependencyEvidence=[]}){
  if(!typeRaw||!valueRaw||typeof typeRaw!=='object'||typeof valueRaw!=='object')
    fail('type/value must be raw Expr JSON objects')
  if(!Array.isArray(dependencyEvidence))fail('dependency evidence must be an array')
  const context=[],assumptions=[]
  let type=stripMetadata(typeRaw),value=stripMetadata(valueRaw)
  while(type?.kind==='forallE'){
    if(value?.kind!=='lam')fail('source value does not preserve the declaration binder structure')
    const domain=stripMetadata(type.domain),proofDomain=stripMetadata(value.domain)
    if(stableJson(domain)!==stableJson(proofDomain))fail('source lambda domain differs from its declaration binder')
    if(sortZero(domain)){
      context.push({kind:'atom'})
    }else if(stableJson(domain)===stableJson(natType)){
      context.push({kind:'nat'})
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

  const bodyProof=proofOf(context,value,dependencyEvidence)
  const evidenceNames=dependencyEvidence.map(item=>item?.name)
  const expectedNames=expectedSourceDependencyClosure(bodyProof.dependencies,dependencyEvidence)
  if(new Set(evidenceNames).size!==evidenceNames.length||stableJson(evidenceNames)!==stableJson(expectedNames))
    fail('dependency evidence must exactly match used source constants in canonical order')
  if(stableJson(bodyProof.formula)!==stableJson(conclusionFormula))
    fail('source proof term does not have the exact declaration conclusion type')
  let proof=bodyProof.proof
  for(const _premise of assumptions)proof={kind:'lam',body:proof}
  const goal=goalFromExpr([],typeRaw,[])
  return {formula:formulaText(formula),proof:proofText(proof),goalText:goal.full,
    bodyGoalText:formulaAsGoal(formula,goal.propNames,goal.natNames,true),dataNames:goal.names,
    propNames:goal.propNames,natNames:goal.natNames}
}

export function assertStrictSourceCertificate({typeRawJson,valueRawJson,dependencyEnvRawJson='[]',formula,proof}){
  if(typeof typeRawJson!=='string'||typeof valueRawJson!=='string')
    fail('raw Expr payloads must be encoded as JSON strings')
  if(typeof dependencyEnvRawJson!=='string')fail('dependency evidence must be an encoded JSON string')
  const dependencyEvidence=JSON.parse(dependencyEnvRawJson)
  const reconstructed=reconstructStrictSourceCertificate({
    typeRaw:JSON.parse(typeRawJson),valueRaw:JSON.parse(valueRawJson),dependencyEvidence})
  if(reconstructed.formula!==formula||reconstructed.proof!==proof)
    throw Error('source certificate AST does not match the exact raw Lean type/value expressions')
  return reconstructed
}

export function assertStrictSourceCertificateBlock({block,name,line,lemma,checker,marker,
  proofTermMarker,typeRawJson,valueRawJson,dependencyEnvRawJson='[]',formula,proof}){
  const reconstructed=assertStrictSourceCertificate({typeRawJson,valueRawJson,dependencyEnvRawJson,formula,proof})
  const validName=`strict_cert_valid_${lemma}`
  const valuation=`(\\<lambda>i. nth [${reconstructed.propNames.join(', ')}] i)`
  const natValuation=`[${reconstructed.natNames.join(', ')}]`
  const fixed=reconstructed.dataNames.map(value=>`  fix ${value} :: ${reconstructed.natNames.includes(value)?'nat':'bool'}`).join('\n')
  const proofStart=reconstructed.dataNames.length===0?'proof -\n':'proof (rule allI)+\n'
  const proofBody=proofStart+`${fixed}\n`+
    `  have ${validName}: "strict_cert_holds ${valuation} ${natValuation} (${formula})"\n`+
    `    by (rule strict_cert_sound[OF ${checker}])\n`+
    `  note ${validName} = ${validName}[unfolded strict_cert_holds.simps strict_cert_nat_value.simps nth_Cons_Suc nth_Cons_0]\n`+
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
