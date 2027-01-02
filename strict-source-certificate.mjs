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

function shiftExpr(expr,amount,cutoff=0,memo=new WeakMap()){
  if(!expr||typeof expr!=='object')return expr
  let byDepth=memo.get(expr)
  const key=`${amount}:${cutoff}`
  if(byDepth?.has(key))return byDepth.get(key)
  if(!byDepth){byDepth=new Map();memo.set(expr,byDepth)}
  const remember=result=>{byDepth.set(key,result);return result}
  if(expr.kind==='bvar'){
    const index=bvarIndex(expr)
    if(index===undefined)fail('malformed bound variable in auxiliary substitution')
    return remember(index>=cutoff?{...expr,index:String(index+amount)}:expr)
  }
  if(expr.kind==='app')return remember({...expr,function:shiftExpr(expr.function,amount,cutoff,memo),argument:shiftExpr(expr.argument,amount,cutoff,memo)})
  if(expr.kind==='lam'||expr.kind==='forallE')return remember({...expr,
    domain:shiftExpr(expr.domain,amount,cutoff,memo),body:shiftExpr(expr.body,amount,cutoff+1,memo)})
  if(expr.kind==='letE')return remember({...expr,domain:shiftExpr(expr.domain,amount,cutoff,memo),
    value:shiftExpr(expr.value,amount,cutoff,memo),body:shiftExpr(expr.body,amount,cutoff+1,memo)})
  if(expr.kind==='proj')return remember({...expr,structure:shiftExpr(expr.structure,amount,cutoff,memo)})
  if(expr.kind==='mdata')return remember({...expr,body:shiftExpr(expr.body,amount,cutoff,memo)})
  return remember(expr)
}

function instantiateExpr(expr,replacement,depth=0,memo=new WeakMap(),shiftMemo=new WeakMap()){
  if(!expr||typeof expr!=='object')return expr
  let byDepth=memo.get(expr)
  if(byDepth?.has(depth))return byDepth.get(depth)
  if(!byDepth){byDepth=new Map();memo.set(expr,byDepth)}
  const remember=result=>{byDepth.set(depth,result);return result}
  if(expr.kind==='bvar'){
    const index=bvarIndex(expr)
    if(index===undefined)fail('malformed bound variable in auxiliary instantiation')
    if(index===depth)return remember(shiftExpr(replacement,depth,0,shiftMemo))
    return remember(index>depth?{...expr,index:String(index-1)}:expr)
  }
  if(expr.kind==='app')return remember({...expr,function:instantiateExpr(expr.function,replacement,depth,memo,shiftMemo),
    argument:instantiateExpr(expr.argument,replacement,depth,memo,shiftMemo)})
  if(expr.kind==='lam'||expr.kind==='forallE')return remember({...expr,
    domain:instantiateExpr(expr.domain,replacement,depth,memo,shiftMemo),body:instantiateExpr(expr.body,replacement,depth+1,memo,shiftMemo)})
  if(expr.kind==='letE')return remember({...expr,domain:instantiateExpr(expr.domain,replacement,depth,memo),
    value:instantiateExpr(expr.value,replacement,depth,memo,shiftMemo),body:instantiateExpr(expr.body,replacement,depth+1,memo,shiftMemo)})
  if(expr.kind==='proj')return remember({...expr,structure:instantiateExpr(expr.structure,replacement,depth,memo,shiftMemo)})
  if(expr.kind==='mdata')return remember({...expr,body:instantiateExpr(expr.body,replacement,depth,memo,shiftMemo)})
  return remember(expr)
}

function namedApp(expr,name,arity,levels=[]){
  const {head,args}=appParts(expr)
  if(head?.kind!=='const'||head.name!==name||stableJson(head.levels)!==stableJson(levels)||args.length!==arity)
    return undefined
  return args
}

const natType={kind:'const',name:'Nat',levels:[]}
const propType={kind:'sort',level:{kind:'zero'}}
const boolType={kind:'const',name:'Bool',levels:[]}
const natArrayType={kind:'app',function:{kind:'const',name:'Array',levels:[{kind:'zero'}]},argument:natType}
const natReflLevels=[{kind:'succ',of:{kind:'zero'}}]

const natTermCachesByContext=new WeakMap()
function natTermOf(context,rawExpr){
  let memo=natTermCachesByContext.get(context)
  if(!memo){memo=new WeakMap();natTermCachesByContext.set(context,memo)}
  const expr=stripMetadata(rawExpr)
  const cached=expr&&typeof expr==='object'?memo.get(expr):undefined
  if(cached)return cached
  const recurse=(nextContext,nextExpr)=>natTermOf(nextContext,nextExpr)
  const result=natTermOfUncached(context,expr,recurse)
  if(expr&&typeof expr==='object')memo.set(expr,result)
  return result
}

function natTermOfUncached(context,expr,recurse){
  if(expr?.kind==='letE'){
    if(stableJson(expr.domain)!==stableJson(natType))fail('Nat let binder domain is not exactly Nat')
    const term=recurse(context,expr.value)
    return recurse([...context,{kind:'letNat',term,sourceValue:expr.value}],expr.body)
  }
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    if(position<0||!['nat','letNat'].includes(context[position]?.kind))
      fail('Nat term references an out-of-range or non-Nat data binder')
    if(context[position].kind==='letNat')return context[position].term
    const natIndex=context.slice(0,position+1).filter(item=>item.kind==='nat').length-1
    return {kind:'variable',index:natIndex}
  }
  if(expr?.kind==='lit'&&expr.literalKind==='nat'&&typeof expr.value==='string'&&/^(0|[1-9][0-9]*)$/.test(expr.value))
    return {kind:'literal',value:expr.value}
  if(expr?.kind==='const'&&expr.name==='Nat.zero'&&stableJson(expr.levels)===stableJson([]))
    return {kind:'zero'}
  const successor=namedApp(expr,'Nat.succ',1)
  if(successor)return {kind:'successor',term:recurse(context,successor[0])}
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
  const addition=namedApp(expr,'HAdd.hAdd',6,[{kind:'zero'},{kind:'zero'},{kind:'zero'}])
  if(addition){
    if(stableJson(addition[0])!==stableJson(natType)||stableJson(addition[1])!==stableJson(natType)||
        stableJson(addition[2])!==stableJson(natType))fail('Nat addition has non-Nat carrier parameters')
    const expectedInstance=appExpr(rawConst('instHAdd',[{kind:'zero'}]),natType,rawConst('instAddNat'))
    if(stableJson(addition[3])!==stableJson(expectedInstance))
      fail('Nat addition does not use the exact standard instAddNat instance')
    const left=recurse(context,addition[4]),right=recurse(context,addition[5])
    if(left.kind==='variable'&&right.kind==='ofNat'&&right.value==='1')
      return {kind:'successor',term:left}
    const numeralValue=term=>{
      if(term.kind==='zero')return 0n
      if(term.kind==='literal'||term.kind==='ofNat')return BigInt(term.value)
      if(term.kind==='successor')return numeralValue(term.term)+1n
      fail('Nat addition operands must be closed canonical numerals')
    }
    return {kind:'ofNat',value:String(numeralValue(left)+numeralValue(right))}
  }
  const head=appParts(expr).head
  if(head?.kind==='const'&&['Nat.succ','OfNat.ofNat'].includes(head.name))
    fail('Nat constructor has an unsupported exact application or universe shape')
  fail(`Nat term node ${expr?.kind??'missing'} is outside the exact literal/successor/OfNat fragment`)
}

function isNatListType(rawExpr){
  const expr=stripMetadata(rawExpr)
  return expr?.kind==='app'&&expr.function?.kind==='const'&&expr.function.name==='List'&&
    stableJson(expr.function.levels)===stableJson([{kind:'zero'}])&&stableJson(expr.argument)===stableJson(natType)
}

function listTermOf(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  const index=bvarIndex(expr)
  if(index===undefined)fail('List Nat certificate term is outside the exact variable fragment')
  const position=context.length-1-index
  if(position<0||!['list','letList'].includes(context[position]?.kind))
    fail('List Nat term references an out-of-range or non-List-Nat data binder')
  if(context[position].kind==='letList')return context[position].term
  const listIndex=context.slice(0,position+1).filter(item=>item.kind==='list').length-1
  return {kind:'variable',index:listIndex}
}

function isNatArrayType(rawExpr){
  const expr=stripMetadata(rawExpr)
  return expr?.kind==='app'&&expr.function?.kind==='const'&&expr.function.name==='Array'&&
    stableJson(expr.function.levels)===stableJson([{kind:'zero'}])&&stableJson(expr.argument)===stableJson(natType)
}

function arrayTermOf(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  const index=bvarIndex(expr)
  if(index===undefined)fail('Array Nat certificate term is outside the exact variable fragment')
  const position=context.length-1-index
  if(position<0||!['array','letArray'].includes(context[position]?.kind))
    fail('Array Nat term references an out-of-range or non-Array-Nat data binder')
  if(context[position].kind==='letArray')return context[position].term
  const arrayIndex=context.slice(0,position+1).filter(item=>item.kind==='array').length-1
  return {kind:'variable',index:arrayIndex}
}

function boolTermOf(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='letE'){
    if(stableJson(expr.domain)!==stableJson(boolType))fail('Bool let binder domain is not exactly Bool')
    const term=boolTermOf(context,expr.value)
    return boolTermOf([...context,{kind:'letBool',term}],expr.body)
  }
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    if(position<0||!['bool','letBool'].includes(context[position]?.kind))
      fail('Bool term references an out-of-range or non-Bool data binder')
    if(context[position].kind==='letBool')return context[position].term
    const boolIndex=context.slice(0,position+1).filter(item=>item.kind==='bool').length-1
    return {kind:'variable',index:boolIndex}
  }
  if(expr?.kind==='const'&&expr.name==='Bool.true'&&stableJson(expr.levels)===stableJson([]))
    return {kind:'literal',value:'true'}
  if(expr?.kind==='const'&&expr.name==='Bool.false'&&stableJson(expr.levels)===stableJson([]))
    return {kind:'literal',value:'false'}
  if(expr?.kind==='const'&&['Bool.true','Bool.false'].includes(expr.name))
    fail('Bool literal has an unsupported universe shape')
  fail(`Bool term node ${expr?.kind??'missing'} is outside the exact variable/true/false fragment`)
}

// The certificate language has a dedicated String datatype. The exact raw
// Lean Expr literal is decoded here to Unicode scalar values; it is never
// accepted through the List Nat branch.
function stringLiteralTerm(rawExpr){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind!=='lit'||expr.literalKind!=='string'||typeof expr.value!=='string')
    fail('String certificate term is not an exact raw Lean string literal')
  const scalars=[...expr.value].map(character=>character.codePointAt(0))
  if(scalars.some(value=>value>0x10ffff||(value>=0xd800&&value<=0xdfff)))
    fail('String certificate literal contains a non-scalar Unicode value')
  return {kind:'literal',scalars}
}

function stringTermOf(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  const index=bvarIndex(expr)
  if(index===undefined)return stringLiteralTerm(expr)
  const position=context.length-1-index
  if(position<0||context[position]?.kind!=='letString')
    fail('String certificate term is not an exact raw Lean string literal')
  return context[position].term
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

function listTermGoal(term,listNames){
  if(term.kind!=='variable'||!listNames[term.index])
    fail('List Nat certificate variable has no exact source List Nat binder')
  return listNames[term.index]
}

function arrayTermGoal(term,arrayNames){
  if(term.kind!=='variable'||!arrayNames[term.index])
    fail('Array Nat certificate variable has no exact source Array Nat binder')
  return arrayNames[term.index]
}

function boolTermText(term){
  if(term.kind==='variable')return `SCBoolVariable (${isabelleNat(term.index)})`
  if(term.kind==='literal')return `SCBoolLiteral ${term.value==='true'?'True':'False'}`
  fail(`Bool certificate node ${term.kind} is unsupported`)
}

function boolTermGoal(term,boolNames){
  if(term.kind==='variable'){
    if(!boolNames[term.index])fail('Bool certificate variable has no source Bool binder')
    return boolNames[term.index]
  }
  if(term.kind==='literal')return term.value==='true'?'True':'False'
  fail(`Bool certificate node ${term.kind} is unsupported`)
}

function stringTermText(term){
  if(term.kind!=='literal'||!Array.isArray(term.scalars)||term.scalars.some(value=>
    !Number.isSafeInteger(value)||value<0||value>0x10ffff||(value>=0xd800&&value<=0xdfff)))
    fail('String certificate literal has invalid Unicode scalar data')
  return `SCStringLiteral [${term.scalars.join(', ')}]`
}

function stringTermGoal(term){return stringTermText(term)}

function validateLetValue(context,domain,value){
  if(sortZero(domain))formulaOf(context,value)
  else if(stableJson(domain)===stableJson(natType))natTermOf(context,value)
  else if(stableJson(domain)===stableJson(boolType))boolTermOf(context,value)
  else if(isNatListType(domain))listTermOf(context,value)
  else if(isNatArrayType(domain))arrayTermOf(context,value)
  else if(exactConst(domain,'String'))stringLiteralTerm(value)
  else fail('let certificate binder domain is outside the exact supported carrier fragment')
}

function letBindingOf(context,domain,value){
  if(sortZero(domain))return {kind:'letProp',formula:formulaOf(context,value)}
  if(stableJson(domain)===stableJson(natType))return {kind:'letNat',term:natTermOf(context,value),sourceValue:value}
  if(stableJson(domain)===stableJson(boolType))return {kind:'letBool',term:boolTermOf(context,value)}
  if(isNatListType(domain))return {kind:'letList',term:listTermOf(context,value)}
  if(isNatArrayType(domain))return {kind:'letArray',term:arrayTermOf(context,value)}
  if(exactConst(domain,'String'))return {kind:'letString',term:stringLiteralTerm(value)}
  fail('let certificate binder domain is outside the exact supported carrier fragment')
}

function exactZetaNormalize(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='letE'){
    // Validate each local definition at its exact supported carrier before zeta
    // substitution; this is syntactic normalization, not an unchecked defeq.
    letBindingOf(context,expr.domain,expr.value)
    return exactZetaNormalize(context,instantiateExpr(expr.body,expr.value))
  }
  if(expr?.kind==='app')return {...expr,
    function:exactZetaNormalize(context,expr.function),argument:exactZetaNormalize(context,expr.argument)}
  if(expr?.kind==='forallE'||expr?.kind==='lam'){
    const domain=exactZetaNormalize(context,expr.domain)
    const binder=sortZero(domain)?{kind:'atom'}:
      stableJson(domain)===stableJson(natType)?{kind:'nat'}:
      stableJson(domain)===stableJson(boolType)?{kind:'bool'}:
      isNatListType(domain)?{kind:'list'}:
      isNatArrayType(domain)?{kind:'array'}:{kind:'proof',formula:formulaOf(context,domain)}
    return {...expr,domain,body:exactZetaNormalize([...context,binder],expr.body)}
  }
  if(expr?.kind==='mdata')return {...expr,body:exactZetaNormalize(context,expr.body)}
  if(expr?.kind==='proj')return {...expr,structure:exactZetaNormalize(context,expr.structure)}
  return expr
}

function sameNatTerm(left,right){
  if(stableJson(left)===stableJson(right))return true
  const leftValue=closedNatValue(left),rightValue=closedNatValue(right)
  return leftValue!==undefined&&rightValue!==undefined&&leftValue===rightValue
}

function sameCertificateFormula(left,right){
  if(left?.kind!==right?.kind)return false
  if(left.kind==='natEq')return sameNatTerm(left.left,right.left)&&sameNatTerm(left.right,right.right)
  if(left.kind==='imp'||left.kind==='and')
    return sameCertificateFormula(left.left,right.left)&&sameCertificateFormula(left.right,right.right)
  if(left.kind==='propEq')return sameCertificateFormula(left.left,right.left)&&sameCertificateFormula(left.right,right.right)
  if(left.kind==='propEqTrue')return sameCertificateFormula(left.proposition,right.proposition)
  return stableJson(left)===stableJson(right)
}

function formulaOf(context,rawExpr){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='letE'){
    return formulaOf([...context,letBindingOf(context,expr.domain,expr.value)],expr.body)
  }
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    if(position<0)fail('formula uses an out-of-range bound variable')
    const binder=context[position]
    if(binder.kind==='letProp')return binder.formula
    if(binder.kind!=='atom')fail('formula uses a proof binder as an atom')
    const atomIndex=context.slice(0,position+1).filter(item=>item.kind==='atom').length-1
    return {kind:'atom',index:atomIndex}
  }
  const equality=namedApp(expr,'Eq',3,natReflLevels)
  if(equality){
    if(stableJson(equality[0])===stableJson(natType))
      return {kind:'natEq',left:natTermOf(context,equality[1]),right:natTermOf(context,equality[2])}
    if(stableJson(equality[0])===stableJson(boolType))
      return {kind:'boolEq',left:boolTermOf(context,equality[1]),right:boolTermOf(context,equality[2])}
    if(isNatListType(equality[0]))
      return {kind:'listEq',left:listTermOf(context,equality[1]),right:listTermOf(context,equality[2])}
    if(isNatArrayType(equality[0]))
      return {kind:'arrayEq',left:arrayTermOf(context,equality[1]),right:arrayTermOf(context,equality[2])}
    if(exactConst(equality[0],'String'))
      return {kind:'stringEq',left:stringTermOf(context,equality[1]),right:stringTermOf(context,equality[2])}
    if(stableJson(equality[0])===stableJson(propType))
      return {kind:'propEq',left:formulaOf(context,equality[1]),right:formulaOf(context,equality[2])}
    fail('certificate equality carrier is not exactly Nat, Bool, List Nat, Array Nat, or String')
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
  const disjunction=namedApp(expr,'Or',2)
  if(disjunction)return {kind:'or',left:formulaOf(context,disjunction[0]),right:formulaOf(context,disjunction[1])}
  const iff=namedApp(expr,'Iff',2)
  if(iff)return {kind:'iff',left:formulaOf(context,iff[0]),right:formulaOf(context,iff[1])}
  fail(`formula node ${expr?.kind??'missing'} is outside the atom/implication/Nat/Bool/List-equality fragment`)
}

function formulaText(formula){
  if(formula.kind==='atom')return `SCAtom ${isabelleNat(formula.index)}`
  if(formula.kind==='true')return 'SCTrue'
  if(formula.kind==='false')return 'SCFalse'
  if(formula.kind==='natEq')return `SCNatEq (${natTermText(formula.left)}) (${natTermText(formula.right)})`
  if(formula.kind==='boolEq')return `SCBoolEq (${boolTermText(formula.left)}) (${boolTermText(formula.right)})`
  if(formula.kind==='listEq')return `SCListEq (SCListVariable (${isabelleNat(formula.left.index)})) (SCListVariable (${isabelleNat(formula.right.index)}))`
  if(formula.kind==='arrayEq')return `SCArrayEq (SCArrayVariable (${isabelleNat(formula.left.index)})) (SCArrayVariable (${isabelleNat(formula.right.index)}))`
  if(formula.kind==='stringEq')return `SCStringEq (${stringTermText(formula.left)}) (${stringTermText(formula.right)})`
  if(formula.kind==='propEq')return `SCPropEq (${formulaText(formula.left)}) (${formulaText(formula.right)})`
  if(formula.kind==='propEqTrue')return `SCPropEqTrue (${formulaText(formula.proposition)})`
  if(formula.kind==='or')return 'SCOr ('+formulaText(formula.left)+') ('+formulaText(formula.right)+')'
  if(formula.kind==='iff')return 'SCAnd (SCImp ('+formulaText(formula.left)+') ('+formulaText(formula.right)+')) (SCImp ('+formulaText(formula.right)+') ('+formulaText(formula.left)+'))'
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
  actual=stripMetadata(actual)
  expected=stripMetadata(expected)
  if(actual===expected)return true
  if(!actual||!expected||typeof actual!=='object'||typeof expected!=='object')return false
  if(Array.isArray(actual)||Array.isArray(expected))
    return Array.isArray(actual)&&Array.isArray(expected)&&actual.length===expected.length&&
      actual.every((item,index)=>sameRawDeclarationExpr(item,expected[index]))
  const keys=value=>Object.keys(value).filter(key=>!(value.kind==='lam'||value.kind==='forallE')||key!=='name').sort()
  const actualKeys=keys(actual),expectedKeys=keys(expected)
  return stableJson(actualKeys)===stableJson(expectedKeys)&&
    actualKeys.every(key=>sameRawDeclarationExpr(actual[key],expected[key]))
}

function exactEqDeclarationShape(entry,name){
  const sortAlpha={kind:'sort',level:eqUniverse}
  const q=(binderName,domain,body,info='implicit')=>rawBinder('forallE',binderName,domain,body,info)
  const l=(binderName,domain,body,info='implicit')=>rawBinder('lam',binderName,domain,body,info)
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
  if(!sameRawDeclarationExpr(entry.type,expectedType))return false
  if(!sameRawDeclarationExpr(entry.value,expectedValue))return false
  return true
}

function exactEqMprDeclarationShape(entry){
  return entry?.name==='Eq.mpr'&&entry.kind==='definition'&&
    Array.isArray(entry.levelParams)&&entry.levelParams.length===1&&entry.levelParams[0]==='u'&&
    createHash('sha256').update(stableJson(entry)).digest('hex')===
      'b32fa1464a030093d046f96deeda2b1e98f95cd4b090a5c807c93c7c4b739e48'
}

function exactEqMpDeclarationShape(entry){
  return entry?.name==='Eq.mp'&&entry.kind==='definition'&&
    Array.isArray(entry.levelParams)&&entry.levelParams.length===1&&entry.levelParams[0]==='u'&&
    createHash('sha256').update(stableJson(entry)).digest('hex')===
      '45985967e03f35127c9e8f8af10f2943deb980aef507f6d7ecf54a00af759602'
}

const recoveredDeclarationKeys='kind,levelParams,name,publicKind,publicLevelParams,publicType,sourceDeclarationGroup,sourceImportMode,sourceKind,sourceModuleIndex,sourceOrigin,sourceVersion,type,value,visibleModuleIndex,visibleOrigin'
function normalizeRecoveredDeclaration(entry,name){
  if(entry.kind!=='recovered')return entry
  if(Object.keys(entry).sort().join(',')!==recoveredDeclarationKeys)return null
  if(!['Eq.symm','Eq.trans','rfl'].includes(name)||
    (entry.sourceKind!=='theorem'&&entry.sourceKind!=='definition')||
    entry.publicKind!=='axiom'||entry.visibleOrigin!=='Init.Prelude'||entry.sourceOrigin!=='Init.Prelude'||
    entry.sourceImportMode!=='OLeanLevel.private'||entry.sourceVersion!=='leanprover/lean4:v4.37.1'||
    !Number.isSafeInteger(entry.visibleModuleIndex)||entry.visibleModuleIndex<0||
    entry.sourceModuleIndex!==entry.visibleModuleIndex||
    stableJson(entry.publicType)!==stableJson(entry.type)||
    stableJson(entry.publicLevelParams)!==stableJson(entry.levelParams))return null
  // This is Lean's mutual declaration group, not proof of absent dependencies.
  // Dependency evidence is derived recursively from serialized type/value Exprs.
  // This is Lean's mutual declaration group, not proof of absent dependencies.
  // Dependency evidence is derived recursively from serialized type/value Exprs.
  const group=entry.sourceDeclarationGroup
  if(!Array.isArray(group)||group.some(item=>typeof item!=='string')||new Set(group).size!==group.length||
    (entry.sourceKind==='definition'&&group.length!==0)||
    (entry.sourceKind==='theorem'&&(!group.includes(name)||group.length===0)))return null
  return {name:entry.name,kind:entry.sourceKind,levelParams:entry.levelParams,type:entry.type,value:entry.value}
}

function certifiedSourceDependency(evidence,name){
  if(!Array.isArray(evidence))return false
  const entry=evidence.find(item=>item?.name===name)
  if(!entry)return false
  const sourceEntry=normalizeRecoveredDeclaration(entry,name)
  if(!sourceEntry)return false
  const keys=Object.keys(sourceEntry).sort().join(',')
  const zero={kind:'zero'},succZero={kind:'succ',of:zero}
  const sortZero={kind:'sort',level:zero}
  const bvar=index=>({kind:'bvar',index:String(index)})
  const constant=(constName,levels=[])=>({kind:'const',name:constName,levels})
  const binder=(kind,binderName,binderInfo,domain,body)=>({kind,name:binderName,binderInfo,domain,body})
  if(name==='instAddNat'||name==='Nat.add')return exactNatAdditionDefinition(sourceEntry,name)
  if(name==='Nat.add._f'||name==='Nat.add.match_1')
    return exactNatAdditionHelperDefinition(sourceEntry,name)
  if(name==='propext'){
    const iff=appExpr(constant('Iff'),bvar(1),bvar(0))
    const result=appExpr(constant('Eq',[{kind:'succ',of:zero}]),sortZero,bvar(2),bvar(1))
    const expectedType=binder('forallE','a','implicit',sortZero,
      binder('forallE','b','implicit',sortZero,binder('forallE','h','default',iff,result)))
    return keys==='kind,levelParams,name,type'&&sourceEntry.kind==='axiom'&&
      Array.isArray(sourceEntry.levelParams)&&sourceEntry.levelParams.length===0&&sameRawDeclarationExpr(sourceEntry.type,expectedType)
  }
  if(keys!=='kind,levelParams,name,type,value'||!Array.isArray(sourceEntry.levelParams)||
      !sourceEntry.value||typeof sourceEntry.value!=='object')return false
  if(name==='trivial')return sourceEntry.kind==='theorem'&&sourceEntry.levelParams.length===0&&
    exactConst(sourceEntry.type,'True')&&exactConst(sourceEntry.value,'True.intro')
  if(name==='rfl'){
    const level={kind:'param',name:'u'}
    const alphaSort={kind:'sort',level}
    const eqType=appExpr(constant('Eq',[level]),bvar(1),bvar(0),bvar(0))
    const reflValue=appExpr(constant('Eq.refl',[level]),bvar(1),bvar(0))
    const expectedType=binder('forallE','α','implicit',alphaSort,binder('forallE','a','implicit',bvar(0),eqType))
    const expectedValue=binder('lam','α','implicit',alphaSort,binder('lam','a','implicit',bvar(0),reflValue))
    return sourceEntry.kind==='definition'&&Array.isArray(sourceEntry.levelParams)&&sourceEntry.levelParams.length===1&&
      sourceEntry.levelParams[0]==='u'&&stableJson(sourceEntry.type)===stableJson(expectedType)&&
      stableJson(sourceEntry.value)===stableJson(expectedValue)
  }
  if(name==='Eq.mpr')return sourceEntry.kind==='definition'&&Array.isArray(sourceEntry.levelParams)&&
    sourceEntry.levelParams.length===1&&sourceEntry.levelParams[0]==='u'&&exactEqMprDeclarationShape(sourceEntry)
  if(name==='Eq.mp')return sourceEntry.kind==='definition'&&Array.isArray(sourceEntry.levelParams)&&
    sourceEntry.levelParams.length===1&&sourceEntry.levelParams[0]==='u'&&exactEqMpDeclarationShape(sourceEntry)
  if(name==='eq_true'){
    const p=bvar(1),truth=constant('True')
    const iff=appExpr(constant('Iff.intro'),p,truth,
      binder('lam','x','default',p,constant('trivial')),
      binder('lam','x','default',truth,bvar(1)))
    const expectedType=binder('forallE','p','implicit',sortZero,
      binder('forallE','h','default',bvar(0),
        appExpr(constant('Eq',[succZero]),sortZero,bvar(1),truth)))
    const expectedValue=binder('lam','p','implicit',sortZero,
      binder('lam','h','default',bvar(0),appExpr(constant('propext'),p,truth,iff)))
    return sourceEntry.kind==='theorem'&&sourceEntry.levelParams.length===0&&
      sameRawDeclarationExpr(sourceEntry.type,expectedType)&&sameRawDeclarationExpr(sourceEntry.value,expectedValue)
  }
  if(name==='eq_self'){
    if(sourceEntry.kind!=='theorem'||sourceEntry.levelParams.length!==1||typeof sourceEntry.levelParams[0]!=='string')return false
    const level={kind:'param',name:sourceEntry.levelParams[0]},alphaSort={kind:'sort',level}
    const inner=appExpr(constant('Eq',[level]),bvar(1),bvar(0),bvar(0))
    const type=binder('forallE','α','implicit',alphaSort,
      binder('forallE','a','default',bvar(0),appExpr(constant('Eq',[succZero]),sortZero,inner,constant('True'))))
    const value=binder('lam','α','implicit',alphaSort,
      binder('lam','a','default',bvar(0),appExpr(constant('eq_true'),inner,
        appExpr(constant('rfl',[level]),bvar(1),bvar(0)))))
    return sameRawDeclarationExpr(sourceEntry.type,type)&&sameRawDeclarationExpr(sourceEntry.value,value)
  }
  if(name==='of_eq_true'){
    const equality=appExpr(constant('Eq',[succZero]),sortZero,bvar(0),constant('True'))
    const type=binder('forallE','p','implicit',sortZero,
      binder('forallE','h','default',equality,bvar(1)))
    const expectedHash='9fd8896e6589cf37c7cc7039e00a986754b662b18c0c1794ca9facc7d338c039'
    return sourceEntry.kind==='theorem'&&sourceEntry.levelParams.length===0&&
      sameRawDeclarationExpr(sourceEntry.type,type)&&
      createHash('sha256').update(stableJson(sourceEntry)).digest('hex')===expectedHash
  }
  if(name==='id'){
    if(sourceEntry.kind!=='definition'||!Array.isArray(sourceEntry.levelParams)||
        sourceEntry.levelParams.length!==1||typeof sourceEntry.levelParams[0]!=='string')return false
    const level={kind:'param',name:sourceEntry.levelParams[0]},sort={kind:'sort',level}
    const type=binder('forallE','α','implicit',sort,binder('forallE','a','default',bvar(0),bvar(1)))
    const value=binder('lam','α','implicit',sort,binder('lam','a','default',bvar(0),bvar(0)))
    return sameRawDeclarationExpr(sourceEntry.type,type)&&sameRawDeclarationExpr(sourceEntry.value,value)
  }
  if(name==='congrArg'){
    const expectedHash='18277f693e9537ec42f2832763584cfc00cca91922beb266d8c105ba9adc52ba'
    return sourceEntry.kind==='theorem'&&Array.isArray(sourceEntry.levelParams)&&
      sourceEntry.levelParams.length===2&&sourceEntry.levelParams[0]==='u'&&sourceEntry.levelParams[1]==='v'&&
      createHash('sha256').update(stableJson(sourceEntry)).digest('hex')===expectedHash
  }
  const exactHashes={
    'Eq.symm':'515398b751e09782c630a4df798bd34541e8b1e7d1c1b4e2dc52cd50506847fe',
    'Eq.trans':'590a57d99da455c6c8cbec95d4c8640d46e5cbc7b561c9c3f1ebd4178eae124c'
  }
  if(Object.hasOwn(exactHashes,name))
    return sourceEntry.kind==='theorem'&&Array.isArray(sourceEntry.levelParams)&&sourceEntry.levelParams.length===1&&
      sourceEntry.levelParams[0]==='u'&&exactEqDeclarationShape(sourceEntry,name)&&
      createHash('sha256').update(stableJson(sourceEntry)).digest('hex')===exactHashes[name]
  if(isGeneratedProofAuxName(name))return sourceEntry.kind==='theorem'&&Array.isArray(sourceEntry.levelParams)&&
    sourceEntry.levelParams.length===0&&sourceEntry.type!==undefined&&sourceEntry.value!==undefined
  return false
}

// These constants are validated by exact cases in formulaOf, natTermOf, or proofOf.
// Their source payloads are not accepted as arbitrary declaration evidence.
const primitiveSourceConstants=new Set([
  'And','And.intro','Eq','Eq.rec','Eq.refl','HAdd.hAdd','Iff','Iff.intro','Nat','True','True.intro','instHAdd'
])
function collectRawConstants(expr,result=new Set()){
  if(!expr||typeof expr!=='object')return result
  if(expr.kind==='const'&&typeof expr.name==='string')result.add(expr.name)
  for(const value of Object.values(expr)){
    if(Array.isArray(value))for(const item of value)collectRawConstants(item,result)
    else if(value&&typeof value==='object')collectRawConstants(value,result)
  }
  return result
}

function containsRawLet(expr){
  if(!expr||typeof expr!=='object')return false
  if(expr.kind==='letE')return true
  return Object.values(expr).some(value=>Array.isArray(value)?value.some(containsRawLet):containsRawLet(value))
}

function leadingDataBinderCount(rawExpr){
  let expr=stripMetadata(rawExpr),count=0
  while(expr&&typeof expr==='object'){
    if(expr.kind==='letE'){expr=stripMetadata(expr.body);continue}
    if(expr.kind!=='forallE')break
    const domain=exactZetaNormalize([],expr.domain)
    if(!sortZero(domain)&&stableJson(domain)!==stableJson(natType)&&
        !isNatListType(domain)&&!isNatArrayType(domain)&&stableJson(domain)!==stableJson(boolType))break
    count++
    expr=stripMetadata(expr.body)
  }
  return count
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
    if(!['instAddNat','Nat.add','Nat.add._f','Nat.add.match_1'].includes(name)){
      for(const dependency of collectRawConstants(item.type))pending.push(dependency)
      for(const dependency of collectRawConstants(item.value))pending.push(dependency)
    }
  }
  return [...required].sort()
}

function exactNatAdditionDefinition(entry,name){
  if(!entry||entry.name!==name||entry.kind!=='definition'||!Array.isArray(entry.levelParams)||
      !entry.type||!entry.value)return false
  const nat=natType,zero={kind:'zero'},succZero={kind:'succ',of:zero}
  const addEntry=entry
  if(name==='instAddNat'){
    const {head,args}=appParts(addEntry.value)
    return addEntry.levelParams.length===0&&head?.name==='Add.mk'&&
      stableJson(head.levels)===stableJson([zero])&&args.length===2&&exactConst(args[0],'Nat')&&
      exactConst(args[1],'Nat.add')&&stableJson(addEntry.type)===stableJson(appExpr(rawConst('Add',[zero]),nat))
  }
  if(name==='Nat.add'){
    const expectedType=rawBinder('forallE','x',nat,
      rawBinder('forallE','x_1',nat,nat))
    const value=stripMetadata(addEntry.value)
    if(addEntry.levelParams.length!==0||!sameRawDeclarationExpr(addEntry.type,expectedType)||
        value?.kind!=='lam'||value.domain?.name!=='Nat'||value.body?.kind!=='lam'||value.body.domain?.name!=='Nat')return false
    const brec=appParts(value.body.body)
    const motive=rawBinder('lam','x',nat,rawBinder('forallE','y',nat,nat))
    return brec.head?.name==='Nat.brecOn'&&stableJson(brec.head.levels)===stableJson([succZero])&&
      brec.args.length===4&&sameRawDeclarationExpr(brec.args[0],motive)&&
      brec.args[1]?.kind==='bvar'&&brec.args[1].index==='0'&&
      exactConst(brec.args[2],'Nat.add._f')&&brec.args[3]?.kind==='bvar'&&brec.args[3].index==='1'
  }
  return false
}

function exactNatAdditionHelperDefinition(entry,name){
  const expectedHashes={
    'Nat.add._f':'43b56241ddea8be8d1816d14cf9e53c55113d4b7a6a77c7571fb61b337e9b7c2',
    'Nat.add.match_1':'2fb479bed39b323e6c806ac207bc77fb33973d3e3025b066fcaceb0f4a983b30'
  }
  return entry?.name===name&&entry.kind==='definition'&&Array.isArray(entry.levelParams)&&
    entry.type&&entry.value&&createHash('sha256').update(stableJson(entry)).digest('hex')===expectedHashes[name]
}

function requireExactNatAdditionEvidence(evidence){
  if(!Array.isArray(evidence)||!exactNatAdditionDefinition(evidence.find(x=>x?.name==='instAddNat'),'instAddNat'))
    fail('Nat addition requires exact exported instAddNat definition evidence')
  if(!exactNatAdditionDefinition(evidence.find(x=>x?.name==='Nat.add'),'Nat.add'))
    fail('Nat addition requires exact exported Nat.add definition evidence')
  for(const name of ['Nat.add._f','Nat.add.match_1']){
    const entry=evidence.find(x=>x?.name===name)
    if(!entry||entry.kind!=='definition'||!Array.isArray(entry.levelParams)||entry.type===undefined||
        entry.value===undefined||collectRawConstants(entry.value).has('Classical.choice'))
      fail(`Nat addition requires exact exported ${name} source definition evidence`)
  }
}

function isGeneratedProofAuxName(name){
  return typeof name==='string'&&/(?:^|\.)_proof_[0-9]+(?:_[0-9]+)*$/.test(name)
}

function proofText(proof){
  if(proof.kind==='hyp')return `SCHyp ${isabelleNat(proof.index)}`
  if(proof.kind==='trueIntro')return 'SCTrueIntro'
  if(proof.kind==='falseElim')return `SCFalseElim (${formulaText(proof.target)}) (${proofText(proof.proof)})`
  if(proof.kind==='id')return `SCId (${proofText(proof.proof)})`
  if(proof.kind==='natRefl')return `SCNatRefl (${natTermText(proof.term)})`
  if(proof.kind==='natSuccCongr')return `SCNatSuccCongr (${proofText(proof.proof)})`
  if(proof.kind==='boolRefl')return `SCBoolRefl (${boolTermText(proof.term)})`
  if(proof.kind==='listRefl')return `SCListRefl (SCListVariable (${isabelleNat(proof.term.index)}))`
  if(proof.kind==='arrayRefl')return `SCArrayRefl (SCArrayVariable (${isabelleNat(proof.term.index)}))`
  if(proof.kind==='stringRefl'||proof.kind==='stringRfl')return `SCStringRefl (${stringTermText(proof.term)})`
  if(proof.kind==='natSymm')return `SCNatSymm (${natTermText(proof.left)}) (${natTermText(proof.right)}) (${proofText(proof.proof)})`
  if(proof.kind==='natTrans')return `SCNatTrans (${natTermText(proof.left)}) (${natTermText(proof.middle)}) (${natTermText(proof.right)}) (${proofText(proof.leftProof)}) (${proofText(proof.rightProof)})`
  if(proof.kind==='propMpr')return `SCPropMpr (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.equalityProof)}) (${proofText(proof.argumentProof)})`
  if(proof.kind==='propMp')return `SCPropMp (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.equalityProof)}) (${proofText(proof.argumentProof)})`
  if(proof.kind==='eqSelf')return `SCEqSelf (${proofText(proof.proof)})`
  if(proof.kind==='ofEqTrue')return `SCOfEqTrue (${proofText(proof.proof)})`
  if(proof.kind==='lam')return `SCLam (${proofText(proof.body)})`
  if(proof.kind==='app')return `SCApp (${formulaText(proof.domain)}) (${proofText(proof.function)}) (${proofText(proof.argument)})`
  if(proof.kind==='andIntro')return `SCAndIntro (${proofText(proof.left)}) (${proofText(proof.right)})`
  if(proof.kind==='andLeft')return `SCAndLeft (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.proof)})`
  if(proof.kind==='andRight')return `SCAndRight (${formulaText(proof.left)}) (${formulaText(proof.right)}) (${proofText(proof.proof)})`
  if(proof.kind==='orLeft')return 'SCOrLeft ('+formulaText(proof.left)+') ('+formulaText(proof.right)+') ('+proofText(proof.proof)+')'
  if(proof.kind==='orRight')return 'SCOrRight ('+formulaText(proof.left)+') ('+formulaText(proof.right)+') ('+proofText(proof.proof)+')'
  if(proof.kind==='iffIntro')return 'SCAndIntro ('+proofText(proof.forward)+') ('+proofText(proof.backward)+')'
  if(proof.kind==='dependency')return proofText(proof.proof)
  fail(`proof constructor ${proof.kind} is unsupported`)
}

function proofOf(context,rawExpr,dependencyEvidence=[],dependencyStack=[]){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='letE'){
    if(stableJson(stripMetadata(expr.domain))!==stableJson(natType))
      fail('source proof let binder domain is not exactly Nat')
    const binder=letBindingOf(context,expr.domain,expr.value)
    return proofOf([...context,binder],expr.body,dependencyEvidence,dependencyStack)
  }
  if(expr?.kind==='lam'){
    if(expr.binderInfo!=='default')fail('source proof lambda has unsupported binder info')
    const domain=formulaOf(context,expr.domain)
    const body=proofOf([...context,{kind:'proof',formula:domain}],expr.body,dependencyEvidence,dependencyStack)
    return {proof:{kind:'lam',body:body.proof},formula:{kind:'imp',left:domain,right:body.formula},
      dependencies:body.dependencies}
  }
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
  const ofEqTrue=namedApp(expr,'of_eq_true',2)
  if(ofEqTrue){
    for(const name of ['of_eq_true','eq_self','eq_true','rfl','trivial','propext','Eq.symm'])
      if(!certifiedSourceDependency(dependencyEvidence,name)) {
        fail(`${name} requires exact exported transitive declaration evidence`)
      }
    const target=formulaOf(context,ofEqTrue[0])
    const eqSelf=namedApp(ofEqTrue[1],'eq_self',2,[{kind:'succ',of:{kind:'zero'}}])
    if(!eqSelf)fail('of_eq_true premise must be exact eq_self at the pinned universe')
    let reflexiveProof
    if(stableJson(eqSelf[0])===stableJson(natType)){
      if(target.kind!=='natEq')fail('of_eq_true source target must be exact Nat reflexivity')
      const term=natTermOf(context,eqSelf[1])
      if(stableJson(target.left)!==stableJson(term)||stableJson(target.right)!==stableJson(term)){
        const witness=closedNatValue(term),left=closedNatValue(target.left),right=closedNatValue(target.right)
        if(witness===undefined||left===undefined||right===undefined||witness!==left||witness!==right)
          fail('eq_self value differs from the exact Nat target endpoints')
      }
      reflexiveProof={kind:'natRefl',term}
    }else if(exactConst(eqSelf[0],'String')){
      if(target.kind!=='stringEq'||stableJson(target.left)!==stableJson(target.right))
        fail('of_eq_true source target must be exact String reflexivity')
      const term=stringTermOf(context,eqSelf[1])
      if(stableJson(target.left)!==stableJson(term)||stableJson(target.right)!==stableJson(term))
        fail('eq_self value differs from the exact String target endpoints')
      reflexiveProof={kind:'stringRefl',term}
    }else fail('of_eq_true premise carrier is not exactly Nat or String')
    return {proof:{kind:'ofEqTrue',proof:{kind:'eqSelf',proof:reflexiveProof}},
      formula:target,dependencies:['rfl','trivial','propext','eq_true','eq_self','of_eq_true','Eq.symm']}
  }
  const {head:auxHead,args:auxArgs}=appParts(expr)
  if(auxHead?.kind==='const'&&isGeneratedProofAuxName(auxHead.name)){
    if(!Array.isArray(auxHead.levels)||auxHead.levels.length!==0)
      fail('generated proof auxiliary has unsupported universe arguments')
    if(dependencyStack.includes(auxHead.name))fail('generated proof auxiliary dependency cycle')
    if(!certifiedSourceDependency(dependencyEvidence,auxHead.name))
      fail('generated proof auxiliary requires an exact theorem declaration body/type entry')
    const entry=dependencyEvidence.find(item=>item.name===auxHead.name)
    const nestedStack=[...dependencyStack,auxHead.name]
    let helperType=stripMetadata(entry.type),helperValue=stripMetadata(entry.value),argumentIndex=0
    const argumentProofs=[],argumentDependencies=[]
    while(helperType?.kind==='forallE'){
      if(helperValue?.kind!=='lam')fail('generated proof auxiliary value does not preserve its declaration binders')
      if(argumentIndex>=auxArgs.length)fail('generated proof auxiliary application is under-applied')
      const argument=stripMetadata(auxArgs[argumentIndex])
      const domain=stripMetadata(helperType.domain),valueDomain=stripMetadata(helperValue.domain)
      if(stableJson(domain)!==stableJson(valueDomain)||helperType.binderInfo!==helperValue.binderInfo)
        fail('generated proof auxiliary lambda domain differs from its exact declaration binder')
      if(sortZero(domain)){
        formulaOf(context,argument)
      }else if(stableJson(domain)===stableJson(natType)){
        natTermOf(context,argument)
      }else if(stableJson(domain)===stableJson(boolType)){
        boolTermOf(context,argument)
      }else{
        const expected=formulaOf(context,domain)
        const argumentProof=proofOf(context,argument,dependencyEvidence,nestedStack)
        if(stableJson(argumentProof.formula)!==stableJson(expected))
          fail('generated proof auxiliary proof argument has a different exact binder formula')
        argumentProofs.push(argumentProof.proof)
        argumentDependencies.push(...argumentProof.dependencies)
      }
      helperType=instantiateExpr(helperType.body,argument)
      helperValue=instantiateExpr(helperValue.body,argument)
      argumentIndex++
    }
    if(argumentIndex!==auxArgs.length)fail('generated proof auxiliary application has extra arguments')
    if(helperValue?.kind==='lam')fail('generated proof auxiliary value has unmatched lambda binders')
    const formula=formulaOf(context,helperType)
    const body=proofOf(context,helperValue,dependencyEvidence,nestedStack)
    if(stableJson(body.formula)!==stableJson(formula))
      fail('generated proof auxiliary body does not prove its exact declaration type')
    return {proof:{kind:'dependency',name:auxHead.name,arguments:argumentProofs,proof:body.proof},formula,
      dependencies:[auxHead.name,...argumentDependencies,...body.dependencies]}
  }
  const expressionHead=appParts(expr).head
  if(expressionHead?.kind==='const'&&expressionHead.name==='False.elim'&&
      stableJson(expressionHead.levels)!==stableJson([{kind:'zero'}]))
    fail('False.elim has an unsupported universe level')
  const trueIntro=namedApp(expr,'True.intro',0)
  if(trueIntro)return {proof:{kind:'trueIntro'},formula:{kind:'true'},dependencies:[]}
  const eqRefl=namedApp(expr,'Eq.refl',2,natReflLevels)
  if(eqRefl){
    if(stableJson(eqRefl[0])===stableJson(natType)){
      const term=natTermOf(context,eqRefl[1])
      return {proof:{kind:'natRefl',term},formula:{kind:'natEq',left:term,right:term},dependencies:[]}
    }
    if(stableJson(eqRefl[0])===stableJson(boolType)){
      const term=boolTermOf(context,eqRefl[1])
      return {proof:{kind:'boolRefl',term},formula:{kind:'boolEq',left:term,right:term},dependencies:[]}
    }
    if(isNatListType(eqRefl[0])){
      const term=listTermOf(context,eqRefl[1])
      return {proof:{kind:'listRefl',term},formula:{kind:'listEq',left:term,right:term},dependencies:[]}
    }
    if(isNatArrayType(eqRefl[0])){
      const term=arrayTermOf(context,eqRefl[1])
      return {proof:{kind:'arrayRefl',term},formula:{kind:'arrayEq',left:term,right:term},dependencies:[]}
    }
    if(exactConst(eqRefl[0],'String')){
      const term=stringTermOf(context,eqRefl[1])
      return {proof:{kind:'stringRefl',term},formula:{kind:'stringEq',left:term,right:term},dependencies:[]}
    }
    fail('Eq.refl certificate carrier is not exactly Nat, Bool, List Nat, Array Nat, or String')
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='Eq.refl')
    fail('Eq.refl has an unsupported exact universe or application shape')
  const eqMpr=namedApp(expr,'Eq.mpr',4,[{kind:'zero'}])
  if(eqMpr){
    const [left,right,equality,argument]=eqMpr
    const leftFormula=formulaOf(context,left)
    const rightFormula=formulaOf(context,right)
    const equalityProof=proofOf(context,equality,dependencyEvidence,dependencyStack)
    if(stableJson(equalityProof.formula)!==stableJson({kind:'propEq',left:leftFormula,right:rightFormula}))
      fail('Eq.mpr equality premise differs from its exact proposition endpoints')
    const argumentProof=proofOf(context,argument,dependencyEvidence,dependencyStack)
    if(stableJson(argumentProof.formula)!==stableJson(rightFormula))
      fail('Eq.mpr argument differs from its exact right proposition endpoint')
    return {proof:{kind:'propMpr',left:leftFormula,right:rightFormula,
      equalityProof:equalityProof.proof,argumentProof:argumentProof.proof},formula:leftFormula,
      dependencies:['Eq.mpr',...equalityProof.dependencies,...argumentProof.dependencies]}
  }
  if(expressionHead?.kind==='const'&&expressionHead.name==='Eq.mpr')
    fail('Eq.mpr has an unsupported exact universe or application shape')
  const eqMp=namedApp(expr,'Eq.mp',4,[{kind:'zero'}])
  if(eqMp){
    if(!certifiedSourceDependency(dependencyEvidence,'Eq.mp'))
      fail('Eq.mp requires exact exported declaration type/body evidence')
    const [left,right,equality,argument]=eqMp
    const leftFormula=formulaOf(context,left)
    const rightFormula=formulaOf(context,right)
    const equalityProof=proofOf(context,equality,dependencyEvidence,dependencyStack)
    if(stableJson(equalityProof.formula)!==stableJson({kind:'propEq',left:leftFormula,right:rightFormula}))
      fail('Eq.mp equality premise differs from its exact proposition endpoints')
    const argumentProof=proofOf(context,argument,dependencyEvidence,dependencyStack)
    if(stableJson(argumentProof.formula)!==stableJson(leftFormula))
      fail('Eq.mp argument differs from its exact left proposition endpoint')
    return {proof:{kind:'propMp',left:leftFormula,right:rightFormula,
      equalityProof:equalityProof.proof,argumentProof:argumentProof.proof},formula:rightFormula,
      dependencies:['Eq.mp',...equalityProof.dependencies,...argumentProof.dependencies]}
  }
  if(expressionHead?.kind==='const'&&expressionHead.name==='Eq.mp')
    fail('Eq.mp has an unsupported exact universe or application shape')
  const rfl=namedApp(expr,'rfl',2,natReflLevels)
  if(rfl){
    if(!certifiedSourceDependency(dependencyEvidence,'rfl'))
      fail('rfl requires exact exported declaration type/body evidence')
    if(stableJson(rfl[0])===stableJson(natType)){
      const term=natTermOf(context,rfl[1])
      return {proof:{kind:'natRefl',term},formula:{kind:'natEq',left:term,right:term},dependencies:['rfl']}
    }
    if(stableJson(rfl[0])===stableJson(boolType)){
      const term=boolTermOf(context,rfl[1])
      return {proof:{kind:'boolRefl',term},formula:{kind:'boolEq',left:term,right:term},dependencies:['rfl']}
    }
    if(isNatListType(rfl[0])){
      const term=listTermOf(context,rfl[1])
      return {proof:{kind:'listRefl',term},formula:{kind:'listEq',left:term,right:term},dependencies:['rfl']}
    }
    if(isNatArrayType(rfl[0])){
      const term=arrayTermOf(context,rfl[1])
      return {proof:{kind:'arrayRefl',term},formula:{kind:'arrayEq',left:term,right:term},dependencies:['rfl']}
    }
    if(exactConst(rfl[0],'String')){
      const term=stringTermOf(context,rfl[1])
      return {proof:{kind:'stringRfl',term},formula:{kind:'stringEq',left:term,right:term},dependencies:['rfl']}
    }
    fail('rfl certificate carrier is not exactly Nat, Bool, List Nat, Array Nat, or String')
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='rfl')
    fail('rfl has an unsupported exact universe or application shape')
  const congrArg=namedApp(expr,'congrArg',6,[
    {kind:'succ',of:{kind:'zero'}},{kind:'succ',of:{kind:'zero'}}])
  if(congrArg){
    if(!certifiedSourceDependency(dependencyEvidence,'congrArg'))
      fail('congrArg requires exact exported declaration type/body evidence')
    if(stableJson(congrArg[0])!==stableJson(natType)||stableJson(congrArg[1])!==stableJson(natType)||
        !exactConst(congrArg[4],'Nat.succ'))
      fail('congrArg certificate supports only the exact Nat.succ function')
    const left=natTermOf(context,congrArg[2]),right=natTermOf(context,congrArg[3])
    const premise=proofOf(context,congrArg[5],dependencyEvidence,dependencyStack)
    if(stableJson(premise.formula)!==stableJson({kind:'natEq',left,right}))
      fail('congrArg premise does not match its exact Nat endpoints')
    return {proof:{kind:'natSuccCongr',proof:premise.proof},
      formula:{kind:'natEq',left:{kind:'successor',term:left},right:{kind:'successor',term:right}},
      dependencies:['congrArg',...premise.dependencies]}
  }
  if(appParts(expr).head?.kind==='const'&&appParts(expr).head.name==='congrArg')
    fail('congrArg has an unsupported exact universe or application shape')
  const eqSymm=namedApp(expr,'Eq.symm',4,natReflLevels)
  if(eqSymm){
    if(!certifiedSourceDependency(dependencyEvidence,'Eq.symm'))
      fail('Eq.symm requires exact exported declaration type/body evidence')
    if(stableJson(eqSymm[0])!==stableJson(natType))fail('Eq.symm certificate carrier is not exactly Nat')
    const left=natTermOf(context,eqSymm[1]),right=natTermOf(context,eqSymm[2])
    const premise=proofOf(context,eqSymm[3],dependencyEvidence,dependencyStack)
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
    const leftPremise=proofOf(context,eqTrans[4],dependencyEvidence,dependencyStack)
    const rightPremise=proofOf(context,eqTrans[5],dependencyEvidence,dependencyStack)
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
    const contradiction=proofOf(context,falseElim[1],dependencyEvidence,dependencyStack)
    if(contradiction.formula?.kind!=='false')fail('False.elim argument is not an exact False proof')
    return {proof:{kind:'falseElim',target,proof:contradiction.proof},formula:target,
      dependencies:contradiction.dependencies}
  }
  const idWrapper=namedApp(expr,'id',2,[{kind:'zero'}])
  if(idWrapper){
    if(!certifiedSourceDependency(dependencyEvidence,'id'))
      fail('id wrapper requires exact exported identity declaration type/body evidence')
    const declaredType=formulaOf(context,idWrapper[0])
    const argument=proofOf(context,idWrapper[1],dependencyEvidence,dependencyStack)
    if(stableJson(declaredType)!==stableJson(argument.formula))
      fail('id wrapper type argument differs from its exact proof argument')
    return {proof:{kind:'id',proof:argument.proof},formula:argument.formula,
      dependencies:['id',...argument.dependencies]}
  }
  const idHead=appParts(expr).head
  if(idHead?.kind==='const'&&idHead.name==='id')
    fail('id wrapper has unsupported universe or application shape')
  const intro=namedApp(expr,'And.intro',4)
  if(intro){
    const left=formulaOf(context,intro[0]),right=formulaOf(context,intro[1])
    const leftProof=proofOf(context,intro[2],dependencyEvidence,dependencyStack),rightProof=proofOf(context,intro[3],dependencyEvidence,dependencyStack)
    if(stableJson(leftProof.formula)!==stableJson(left)||stableJson(rightProof.formula)!==stableJson(right))
      fail('conjunction introduction proofs do not match their exact component types')
    return {proof:{kind:'andIntro',left:leftProof.proof,right:rightProof.proof},formula:{kind:'and',left,right},
      dependencies:[...new Set([...leftProof.dependencies,...rightProof.dependencies])]}
  }
  const orLeft=namedApp(expr,'Or.inl',3)
  const orRight=namedApp(expr,'Or.inr',3)
  if(orLeft||orRight){
    const args=orLeft||orRight,left=formulaOf(context,args[0]),right=formulaOf(context,args[1])
    const isLeft=Boolean(orLeft),selected=isLeft?left:right
    const child=proofOf(context,args[2],dependencyEvidence,dependencyStack)
    if(stableJson(child.formula)!==stableJson(selected))
      fail('disjunction introduction proof differs from its exact selected side')
    return {proof:{kind:isLeft?'orLeft':'orRight',left,right,proof:child.proof},
      formula:{kind:'or',left,right},dependencies:child.dependencies}
  }
  const iffIntro=namedApp(expr,'Iff.intro',4)
  if(iffIntro){
    const left=formulaOf(context,iffIntro[0]),right=formulaOf(context,iffIntro[1])
    const forward=proofOf(context,iffIntro[2],dependencyEvidence,dependencyStack)
    const backward=proofOf(context,iffIntro[3],dependencyEvidence,dependencyStack)
    if(stableJson(forward.formula)!==stableJson({kind:'imp',left,right})||
       stableJson(backward.formula)!==stableJson({kind:'imp',left:right,right:left}))
      fail('Iff.intro directions differ from its exact proposition endpoints')
    return {proof:{kind:'iffIntro',left,right,forward:forward.proof,backward:backward.proof},
      formula:{kind:'iff',left,right},dependencies:[...new Set([...forward.dependencies,...backward.dependencies])]}
  }
  const leftProjection=namedApp(expr,'And.left',3)
  const rightProjection=namedApp(expr,'And.right',3)
  if(leftProjection||rightProjection){
    const args=leftProjection||rightProjection
    const left=formulaOf(context,args[0]),right=formulaOf(context,args[1])
    const pair=proofOf(context,args[2],dependencyEvidence,dependencyStack)
    if(stableJson(pair.formula)!==stableJson({kind:'and',left,right}))
      fail('conjunction projection argument has a different exact pair type')
    const isLeft=Boolean(leftProjection)
    return {proof:{kind:isLeft?'andLeft':'andRight',left,right,proof:pair.proof},formula:isLeft?left:right,
      dependencies:pair.dependencies}
  }
  if(expr?.kind==='app'){
    const fn=proofOf(context,expr.function,dependencyEvidence,dependencyStack),argument=proofOf(context,expr.argument,dependencyEvidence,dependencyStack)
    if(fn.formula?.kind!=='imp'||stableJson(fn.formula.left)!==stableJson(argument.formula))
      fail('proof application argument does not match the exact implication premise')
    return {proof:{kind:'app',domain:fn.formula.left,function:fn.proof,argument:argument.proof},
      formula:fn.formula.right,dependencies:[...new Set([...fn.dependencies,...argument.dependencies])]}
  }
  fail(`proof node ${expr?.kind??'missing'} is not a supported local proof or checked conjunction constructor`)
}

function formulaAsGoal(formula,propNames,natNames,listNames,arrayNames,boolNames,typedNat=false){
  if(formula.kind==='iff')return '('+formulaAsGoal(formula.left,propNames,natNames,listNames,arrayNames,boolNames,typedNat)+' \\<longleftrightarrow> '+formulaAsGoal(formula.right,propNames,natNames,listNames,arrayNames,boolNames,typedNat)+')'
  if(formula.kind==='or')return '('+formulaAsGoal(formula.left,propNames,natNames,listNames,arrayNames,boolNames,typedNat)+' '+String.fromCharCode(92)+'<or> '+formulaAsGoal(formula.right,propNames,natNames,listNames,arrayNames,boolNames,typedNat)+')'
  if(formula.kind==='atom')return propNames[formula.index]
  if(formula.kind==='true')return 'True'
  if(formula.kind==='false')return 'False'
  if(formula.kind==='natEq')return `(${natTermGoal(formula.left,natNames,typedNat)} = ${natTermGoal(formula.right,natNames,typedNat)})`
  if(formula.kind==='boolEq')return `(${boolTermGoal(formula.left,boolNames)} = ${boolTermGoal(formula.right,boolNames)})`
  if(formula.kind==='listEq')return `(${listTermGoal(formula.left,listNames)} = ${listTermGoal(formula.right,listNames)})`
  if(formula.kind==='arrayEq')return `(${arrayTermGoal(formula.left,arrayNames)} = ${arrayTermGoal(formula.right,arrayNames)})`
  if(formula.kind==='stringEq')return `(${stringTermGoal(formula.left)} = ${stringTermGoal(formula.right)})`
  if(formula.kind==='propEq')return `(${formulaAsGoal(formula.left,propNames,natNames,listNames,arrayNames,boolNames,typedNat)} = ${formulaAsGoal(formula.right,propNames,natNames,listNames,arrayNames,boolNames,typedNat)})`
  if(formula.kind==='propEqTrue')return `(${formulaAsGoal(formula.proposition,propNames,natNames,listNames,arrayNames,boolNames,typedNat)} = True)`
  return formula.kind==='imp'?`(${formulaAsGoal(formula.left,propNames,natNames,listNames,arrayNames,boolNames,typedNat)} \\<longrightarrow> ${formulaAsGoal(formula.right,propNames,natNames,listNames,arrayNames,boolNames,typedNat)})`:
    `(${formulaAsGoal(formula.left,propNames,natNames,listNames,arrayNames,boolNames,typedNat)} \\<and> ${formulaAsGoal(formula.right,propNames,natNames,listNames,arrayNames,boolNames,typedNat)})`
}

function natTermSourceGoal(context,rawExpr,natNames){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='letE'){
    const binding=letBindingOf(context,expr.domain,expr.value)
    if(binding.kind==='letNat'){
      const name=`x${context.length}`
      const value=natTermSourceGoal(context,expr.value,natNames)
      const body=natTermSourceGoal([...context,{...binding,sourceName:name}],expr.body,natNames)
      return `(let ${name} = (${value} :: nat) in ${body})`
    }
    return natTermSourceGoal([...context,binding],expr.body,natNames)
  }
  const index=bvarIndex(expr)
  if(index!==undefined){
    const position=context.length-1-index
    const binder=context[position]
    if(binder?.kind==='letNat'&&binder.sourceName!==undefined)return binder.sourceName
    if(binder?.kind==='letNat'&&binder.sourceValue!==undefined)
      return natTermSourceGoal(context.slice(0,position),binder.sourceValue,natNames)
    if(binder?.kind==='nat'){
      const dataKinds=new Set(['atom','nat','list','array','bool'])
      const dataIndex=context.slice(0,position+1).filter(item=>dataKinds.has(item.kind)).length-1
      return `x${dataIndex}`
    }
  }
  const addition=namedApp(expr,'HAdd.hAdd',6,[{kind:'zero'},{kind:'zero'},{kind:'zero'}])
  if(addition){
    const expected=appExpr(rawConst('instHAdd',[{kind:'zero'}]),natType,rawConst('instAddNat'))
    if(stableJson(addition[3])!==stableJson(expected))fail('source goal uses a nonstandard Nat addition instance')
    return `(${natTermSourceGoal(context,addition[4],natNames)} + ${natTermSourceGoal(context,addition[5],natNames)})`
  }
  return natTermGoal(natTermOf(context,expr),natNames,true)
}

function formulaSourceGoal(context,rawExpr,propNames,natNames,listNames,arrayNames,boolNames){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='letE'){
    const binding=letBindingOf(context,expr.domain,expr.value)
    if(binding.kind==='letNat'){
      const name=`x${context.filter(binder=>binder.kind!=='proof').length}`
      const value=natTermSourceGoal(context,expr.value,natNames)
      const body=formulaSourceGoal([...context,{...binding,sourceName:name}],expr.body,
        propNames,natNames,listNames,arrayNames,boolNames)
      return `(let ${name} = (${value} :: nat) in ${body})`
    }
    return formulaSourceGoal([...context,binding],expr.body,propNames,natNames,listNames,arrayNames,boolNames)
  }
  const equality=namedApp(expr,'Eq',3,natReflLevels)??namedApp(expr,'Eq',3,[{kind:'zero'}])
  if(equality&&stableJson(equality[0])===stableJson(natType))
    return `(${natTermSourceGoal(context,equality[1],natNames)} = ${natTermSourceGoal(context,equality[2],natNames)})`
  if(equality&&stableJson(equality[0])===stableJson(propType))
    return `(${formulaSourceGoal(context,equality[1],propNames,natNames,listNames,arrayNames,boolNames)} = ${formulaSourceGoal(context,equality[2],propNames,natNames,listNames,arrayNames,boolNames)})`
  if(expr?.kind==='forallE'){
    const left=formulaSourceGoal(context,expr.domain,propNames,natNames,listNames,arrayNames,boolNames)
    const domain=stripMetadata(expr.domain)
    const binderKind=sortZero(domain)?{kind:'atom'}:
      stableJson(domain)===stableJson(natType)?{kind:'nat'}:
      isNatListType(domain)?{kind:'list'}:
      isNatArrayType(domain)?{kind:'array'}:
      stableJson(domain)===stableJson(boolType)?{kind:'bool'}:{kind:'proof',formula:formulaOf(context,domain)}
    const right=formulaSourceGoal([...context,binderKind],expr.body,propNames,natNames,listNames,arrayNames,boolNames)
    return `(${left} \\<longrightarrow> ${right})`
  }
  return formulaAsGoal(formulaOf(context,expr),propNames,natNames,listNames,arrayNames,boolNames,true)
}

function rawNatLetCount(expr){
  if(!expr||typeof expr!=='object')return 0
  const own=expr.kind==='letE'&&stableJson(stripMetadata(expr.domain))===stableJson(natType)?1:0
  let nested=0
  for(const value of Object.values(expr)){
    if(Array.isArray(value))for(const item of value)nested+=rawNatLetCount(item)
    else if(value&&typeof value==='object')nested+=rawNatLetCount(value)
  }
  return own+nested
}

function goalFromExpr(context,rawExpr,dataNames,propNames=[],natNames=[],listNames=[],arrayNames=[],boolNames=[],sourceOffset=0){
  const expr=stripMetadata(rawExpr)
  if(expr?.kind==='letE'){
    const binding=letBindingOf(context,expr.domain,expr.value)
    const sourceName=binding.kind==='letNat'?`x${context.length}`:undefined
    const scopedBinding=sourceName===undefined?binding:{...binding,sourceName}
    const rest=goalFromExpr([...context,scopedBinding],expr.body,dataNames,propNames,natNames,listNames,arrayNames,boolNames,sourceOffset)
    if(binding.kind==='letNat'){
      const value=natTermSourceGoal(context,expr.value,natNames)
      rest.full=`(let ${sourceName} = (${value} :: nat) in ${rest.full})`
    }
    return rest
  }
  if(expr?.kind==='forallE'){
    const domain=exactZetaNormalize(context,expr.domain)
    const goalBinderName=`x${dataNames.length+sourceOffset+context.filter(binder=>binder.kind==='letNat').length}`
    const certificateBinderName=`x${dataNames.length}`
    if(sortZero(domain)){
      const name=goalBinderName
      const rest=goalFromExpr([...context,{kind:'atom'}],expr.body,[...dataNames,certificateBinderName],[...propNames,certificateBinderName],natNames,listNames,arrayNames,boolNames,sourceOffset)
      return {full:`(\\<forall>${name}::bool. ${rest.full})`,body:rest.body,names:rest.names,
        propNames:rest.propNames,natNames:rest.natNames,listNames:rest.listNames,arrayNames:rest.arrayNames,boolNames:rest.boolNames}
    }
    if(stableJson(domain)===stableJson(natType)){
      const name=goalBinderName
      const rest=goalFromExpr([...context,{kind:'nat'}],expr.body,[...dataNames,certificateBinderName],propNames,[...natNames,certificateBinderName],listNames,arrayNames,boolNames,sourceOffset)
      return {full:`(\\<forall>${name}::nat. ${rest.full})`,body:rest.body,names:rest.names,
        propNames:rest.propNames,natNames:rest.natNames,listNames:rest.listNames,arrayNames:rest.arrayNames,boolNames:rest.boolNames}
    }
    if(isNatListType(domain)){
      const name=goalBinderName
      const rest=goalFromExpr([...context,{kind:'list'}],expr.body,[...dataNames,certificateBinderName],propNames,natNames,[...listNames,certificateBinderName],arrayNames,boolNames,sourceOffset)
      return {full:`(\\<forall>${name}::(nat list). ${rest.full})`,body:rest.body,names:rest.names,
        propNames:rest.propNames,natNames:rest.natNames,listNames:rest.listNames,arrayNames:rest.arrayNames,boolNames:rest.boolNames}
    }
    if(isNatArrayType(domain)){
      const name=goalBinderName
      const rest=goalFromExpr([...context,{kind:'array'}],expr.body,[...dataNames,certificateBinderName],propNames,natNames,listNames,[...arrayNames,certificateBinderName],boolNames,sourceOffset)
      return {full:`(\\<forall>${name}::strict_cert_array. ${rest.full})`,body:rest.body,names:rest.names,
        propNames:rest.propNames,natNames:rest.natNames,listNames:rest.listNames,arrayNames:rest.arrayNames,boolNames:rest.boolNames}
    }
    if(stableJson(domain)===stableJson(boolType)){
      const name=goalBinderName
      const rest=goalFromExpr([...context,{kind:'bool'}],expr.body,[...dataNames,certificateBinderName],propNames,natNames,listNames,arrayNames,[...boolNames,certificateBinderName],sourceOffset)
      return {full:`(\\<forall>${name}::bool. ${rest.full})`,body:rest.body,names:rest.names,
        propNames:rest.propNames,natNames:rest.natNames,listNames:rest.listNames,arrayNames:rest.arrayNames,boolNames:rest.boolNames}
    }
    const premise=formulaOf(context,domain)
    const left=formulaSourceGoal(context,expr.domain,propNames,natNames,listNames,arrayNames,boolNames)
    const rest=goalFromExpr([...context,{kind:'proof',formula:premise}],expr.body,dataNames,propNames,natNames,listNames,arrayNames,boolNames,
      sourceOffset+Math.max(0,rawNatLetCount(expr.domain)-1))
    return {full:`(${left} \\<longrightarrow> ${rest.full})`,body:rest.body,names:rest.names,
      propNames:rest.propNames,natNames:rest.natNames,listNames:rest.listNames,arrayNames:rest.arrayNames,boolNames:rest.boolNames}
  }
  const conclusion=formulaOf(context,expr)
  const body=formulaAsGoal(conclusion,propNames,natNames,listNames,arrayNames,boolNames,true)
  const sourceBody=collectRawConstants(expr).has('HAdd.hAdd')||containsRawLet(expr)||context.some(binder=>binder.kind==='letNat')?
    formulaSourceGoal(context,expr,propNames,natNames,listNames,arrayNames,boolNames):body
  return {full:sourceBody,body:sourceBody,names:dataNames,propNames,natNames,listNames,arrayNames,boolNames}
}

function goalBodyAfterDataBinders(goal){
  let body=goal.full
  for(const name of goal.names){
    const sort=goal.listNames.includes(name)?'(nat list)':goal.arrayNames.includes(name)?'strict_cert_array':
      goal.natNames.includes(name)?'nat':'bool'
    const quantifier=`(\\<forall>${name}::${sort}. `
    if(!body.startsWith(quantifier))break
    body=body.slice(quantifier.length,-1)
  }
  return body
}

function stableJson(value){
  if(Array.isArray(value))return `[${value.map(stableJson).join(',')}]`
  if(value&&typeof value==='object')return `{${Object.keys(value).sort().map(key=>`${JSON.stringify(key)}:${stableJson(value[key])}`).join(',')}}`
  return JSON.stringify(value)
}

function closedNatValue(term){
  if(term.kind==='zero')return 0n
  if(term.kind==='literal'||term.kind==='ofNat')return BigInt(term.value)
  if(term.kind==='successor'){
    const value=closedNatValue(term.term)
    return value===undefined?undefined:value+1n
  }
  return undefined
}

function closedNatAddNormalizationFacts(rawExpr){
  const found=new Map()
  function visit(expr,context=[]){
    if(!expr||typeof expr!=='object')return
    expr=stripMetadata(expr)
    const addition=namedApp(expr,'HAdd.hAdd',6,[{kind:'zero'},{kind:'zero'},{kind:'zero'}])
    if(addition&&stableJson(addition[0])===stableJson(natType)&&
        stableJson(addition[1])===stableJson(natType)&&stableJson(addition[2])===stableJson(natType)){
      const leftTerm=natTermOf(context,addition[4]),rightTerm=natTermOf(context,addition[5])
      if(leftTerm.kind==='variable'&&rightTerm.kind==='ofNat'&&rightTerm.value==='1'){
        const leftText=natTermSourceGoal(context,addition[4],[])
        const rightText=natTermSourceGoal(context,addition[5],[])
        const source=`((${leftText} + ${rightText}) = (Suc ${leftText}))`
        found.set(source,{source,rules:'One_nat_def add_Suc_right add_0_right'})
        if(expr.kind==='letE'){
          const binding=letBindingOf(context,expr.domain,expr.value)
          visit(expr.value,context)
          visit(expr.body,[...context,binding])
          return
        }
        for(const value of Object.values(expr)){
          if(Array.isArray(value))for(const item of value)visit(item,context)
          else if(value&&typeof value==='object')visit(value,context)
        }
        return
      }
      const left=closedNatValue(leftTerm),right=closedNatValue(rightTerm)
      if(left!==undefined&&right!==undefined){
        const leftText=natTermSourceGoal(context,addition[4],[]),rightText=natTermSourceGoal(context,addition[5],[])
        const resultText=`(${left+right}::nat)`
        const source=`((${leftText} + ${rightText}) = ${resultText})`
        const hasSmallLiteral=left<=1n||right<=1n
        const rules=hasSmallLiteral?
          'One_nat_def numeral_2_eq_2 numeral_3_eq_3 add_Suc_right add_0_right add_0':
          'numeral_plus_numeral add_num_simps'
        found.set(source,{source,rules})
      }
    }
    if(expr.kind==='letE'){
      const binding=letBindingOf(context,expr.domain,expr.value)
      visit(expr.value,context)
      visit(expr.body,[...context,binding])
      return
    }
    if(expr.kind==='forallE'||expr.kind==='lam'){
      visit(expr.domain,context)
      const domain=exactZetaNormalize(context,expr.domain)
      const binder=sortZero(domain)?{kind:'atom'}:
        stableJson(domain)===stableJson(natType)?{kind:'nat'}:
        stableJson(domain)===stableJson(boolType)?{kind:'bool'}:
        isNatListType(domain)?{kind:'list'}:
        isNatArrayType(domain)?{kind:'array'}:{kind:'proof',formula:formulaOf(context,domain)}
      visit(expr.body,[...context,binder])
      return
    }
    for(const value of Object.values(expr)){
      if(Array.isArray(value))for(const item of value)visit(item,context)
      else if(value&&typeof value==='object')visit(value,context)
    }
  }
  visit(rawExpr,[])
  return [...found.values()].sort((left,right)=>left.source<right.source?-1:left.source>right.source?1:0)
}

function exactWrappedNatReflexivity(proof,conclusion){
  if(proof?.kind!=='ofEqTrue'||proof.proof?.kind!=='eqSelf'||
      proof.proof.proof?.kind!=='natRefl'||conclusion?.kind!=='natEq')return false
  const witness=closedNatValue(proof.proof.proof.term)
  const left=closedNatValue(conclusion.left),right=closedNatValue(conclusion.right)
  return witness!==undefined&&left!==undefined&&right!==undefined&&witness===left&&witness===right
}

export function reconstructStrictSourceCertificate({typeRaw,valueRaw,dependencyEvidence=[]}){
  if(!typeRaw||!valueRaw||typeof typeRaw!=='object'||typeof valueRaw!=='object')
    fail('type/value must be raw Expr JSON objects')
  if(!Array.isArray(dependencyEvidence))fail('dependency evidence must be an array')
  const context=[],assumptions=[]
  let type=stripMetadata(typeRaw),value=stripMetadata(valueRaw)
  while(type?.kind==='letE'||type?.kind==='forallE'){
    if(type.kind==='letE'){
      const domain=stripMetadata(type.domain),typeValue=stripMetadata(type.value)
      if(value?.kind==='letE'){
        const proofDomain=stripMetadata(value.domain),proofValue=stripMetadata(value.value)
        if(stableJson(domain)!==stableJson(proofDomain))
          fail('source proof let differs from its exact source type let')
        const typeBinding=letBindingOf(context,domain,typeValue)
        const proofBinding=letBindingOf(context,proofDomain,proofValue)
        const equivalent=typeBinding.kind==='letNat'&&proofBinding.kind==='letNat'?
          sameNatTerm(typeBinding.term,proofBinding.term):stableJson(typeBinding)===stableJson(proofBinding)
        if(!equivalent)fail('source proof let value differs from its exact source type let value')
        context.push(typeBinding)
        type=stripMetadata(type.body)
        value=stripMetadata(value.body)
      }else{
        validateLetValue(context,domain,typeValue)
        type=stripMetadata(instantiateExpr(type.body,typeValue))
      }
      continue
    }
    if(value?.kind!=='lam')fail('source value does not preserve the declaration binder structure')
    const domain=exactZetaNormalize(context,type.domain),proofDomain=exactZetaNormalize(context,value.domain)
    if(stableJson(domain)!==stableJson(proofDomain))fail('source lambda domain differs from its declaration binder')
    if(sortZero(domain)){
      context.push({kind:'atom'})
    }else if(stableJson(domain)===stableJson(natType)){
      context.push({kind:'nat'})
    }else if(isNatListType(domain)){
      context.push({kind:'list'})
    }else if(isNatArrayType(domain)){
      context.push({kind:'array'})
    }else if(stableJson(domain)===stableJson(boolType)){
      context.push({kind:'bool'})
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
  const usesNatAddition=collectRawConstants(typeRaw).has('HAdd.hAdd')
  if(usesNatAddition)requireExactNatAdditionEvidence(dependencyEvidence)
  const sourceDependencies=usesNatAddition?['instAddNat','Nat.add','Nat.add._f','Nat.add.match_1']:[]
  const expectedNames=expectedSourceDependencyClosure([...bodyProof.dependencies,...sourceDependencies],dependencyEvidence)
  if(new Set(evidenceNames).size!==evidenceNames.length||stableJson(evidenceNames)!==stableJson(expectedNames))
    fail(`dependency evidence must exactly match used source constants in canonical order (expected ${expectedNames.join(',')}; got ${evidenceNames.join(',')})`)
  const formulaMatches=context.some(binder=>binder.kind==='letNat')?
    sameCertificateFormula(bodyProof.formula,conclusionFormula):
    stableJson(bodyProof.formula)===stableJson(conclusionFormula)
  if(!formulaMatches&&
      !exactWrappedNatReflexivity(bodyProof.proof,conclusionFormula))
    fail('source proof term does not have the exact declaration conclusion type')
  let proof=bodyProof.proof
  for(const _premise of assumptions)proof={kind:'lam',body:proof}
  const goal=goalFromExpr([],typeRaw,[])
  const bodyGoalText=formulaAsGoal(formula,goal.propNames,goal.natNames,goal.listNames,goal.arrayNames,goal.boolNames,true)
  const sourceBodyGoalText=goalBodyAfterDataBinders(goal)
  const normalization=collectRawConstants(typeRaw).has('HAdd.hAdd')&&sourceBodyGoalText!==bodyGoalText
  const normalizationFacts=normalization?closedNatAddNormalizationFacts(typeRaw):[]
  if(normalization&&!normalizationFacts.length)fail('closed Nat addition normalization has no exact arithmetic witness')
  const normalizationName='strict_cert_normalization'
  const normalizationSteps=normalizationFacts.map((_,index)=>`simp only: ${normalizationName}_add_${index}`).join('; ')
  const hasSourceLet=sourceBodyGoalText.includes('let ')
  const normalizationFinish=hasSourceLet?
    `\n    unfolding Let_def\n    by (${normalizationSteps}; simp only: HOL.simp_thms; rule refl)\n`:
    ` by (${normalizationSteps}; rule refl)\n`
  const normalizationProof=normalizationFacts.map((fact,index)=>
    `  have ${normalizationName}_add_${index}: "${fact.source}" by (simp only: ${fact.rules})\n`).join('')+
    `  have ${normalizationName}: "(${sourceBodyGoalText}) = (${bodyGoalText})"${normalizationFinish}`
  const goalText=containsRawLet(typeRaw)&&!collectRawConstants(typeRaw).has('HAdd.hAdd')?
    goal.names.slice().reverse().reduce((body,name)=>{
      const sort=goal.listNames.includes(name)?'(nat list)':goal.arrayNames.includes(name)?'strict_cert_array':
        goal.natNames.includes(name)?'nat':'bool'
      return `(\\<forall>${name}::${sort}. ${body})`
    },bodyGoalText):goal.full
  return {formula:formulaText(formula),proof:proofText(proof),goalText,
    bodyGoalText,dataNames:goal.names,propNames:goal.propNames,natNames:goal.natNames,
    listNames:goal.listNames,arrayNames:goal.arrayNames,
    ...(goal.boolNames.length?{boolNames:goal.boolNames}:{}),
    ...(normalization?{normalization:true,normalizationFacts,normalizationProof,sourceBodyGoalText}:{})}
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
  const rawType=JSON.parse(typeRawJson)
  const hasRawLetNatAdd=containsRawLet(rawType)&&collectRawConstants(rawType).has('HAdd.hAdd')
  const sourceHasIff=collectRawConstants(rawType).has('Iff')
  const leadingDataNames=reconstructed.dataNames.slice(0,hasRawLetNatAdd?
    leadingDataBinderCount(rawType):reconstructed.dataNames.length)
  const validName=`strict_cert_valid_${lemma}`
  const boolNames=reconstructed.boolNames??[]
  const emittedDataNames=hasRawLetNatAdd?leadingDataNames:reconstructed.dataNames
  const valuation=`(\\<lambda>i. nth [${reconstructed.propNames.map(value=>emittedDataNames.includes(value)?value:'True').join(', ')}] i)`
  const natValuation=`[${reconstructed.natNames.map(value=>emittedDataNames.includes(value)?value:'(0::nat)').join(', ')}]`
  const listValuation=`[${reconstructed.listNames.map(value=>emittedDataNames.includes(value)?value:'([]::nat list)').join(', ')}]`
  const arrayValuation=`[${reconstructed.arrayNames.map(value=>emittedDataNames.includes(value)?value:'[]').join(', ')}]`
  const boolValuation=`[${boolNames.map(value=>emittedDataNames.includes(value)?value:'False').join(', ')}]`
  const fixed=emittedDataNames.map(value=>`  fix ${value} :: ${reconstructed.listNames.includes(value)?'"(nat list)"':reconstructed.arrayNames.includes(value)?'"strict_cert_array"':reconstructed.natNames.includes(value)?'nat':'bool'}`).join('\n')
  const listValueUnfolding=reconstructed.listNames.length?' strict_cert_list_value.simps':''
  const arrayValueUnfolding=reconstructed.arrayNames.length?' strict_cert_array_value.simps':''
  const boolValueUnfolding=' strict_cert_bool_value.simps'
  const proofStart=emittedDataNames.length===0?'proof -\n':'proof (rule allI)+\n'
  const normalizationName=`strict_cert_normalization_${lemma}`
  const normalization=reconstructed.normalization?
    reconstructed.normalizationProof.replaceAll('strict_cert_normalization',normalizationName):''
  const showProof=reconstructed.normalization?
    (hasRawLetNatAdd?
      `  show "${reconstructed.sourceBodyGoalText}" by (rule iffD2[OF ${normalizationName} ${validName}])\nqed`:
      `  show "${reconstructed.sourceBodyGoalText}" using ${validName} unfolding ${normalizationName} .\nqed`):
    (sourceHasIff?
      `  show "${reconstructed.bodyGoalText}" using ${validName} unfolding iff_conv_conj_imp .\nqed`:
      `  show "${reconstructed.bodyGoalText}" using ${validName} .\nqed`)
  const proofBody=proofStart+`${fixed}\n`+
    normalization+
    `  have ${validName}: "strict_cert_holds ${valuation} ${natValuation} ${listValuation} ${arrayValuation} ${boolValuation} (${formula})"\n`+
    `    by (rule strict_cert_sound[OF ${checker}])\n`+
    `  note ${validName} = ${validName}[unfolded strict_cert_holds.simps strict_cert_nat_value.simps${listValueUnfolding}${arrayValueUnfolding}${boolValueUnfolding} nth_Cons_Suc nth_Cons_0]\n`+
    showProof
  const oracleGuard=`ML \\<open>if null (Thm_Deps.all_oracles @{thms ${lemma} ${checker}}) then () else error "oracle dependency: ${lemma}"\\<close>`
  const expected=`lemma ${lemma}: "${reconstructed.goalText}"\n${proofTermMarker}\n${marker}\n${proofBody}\n${oracleGuard}`
  const normalized=block.replace(/\r\n/g,'\n').trimEnd()
  const rows=normalized.split('\n')
  while(parseStrictProofRejectLine(rows.at(-1)))rows.pop()
  const expectedRows=expected.split('\n')
  const mismatch=rows.findIndex((row,index)=>row!==expectedRows[index])
  if(mismatch>=0||rows.length!==expectedRows.length)
    throw Error(`source certificate source theorem block differs for ${name}:${line} at line ${mismatch+1}: got ${JSON.stringify(rows[mismatch])}, expected ${JSON.stringify(expectedRows[mismatch])}`)
  return reconstructed
}
