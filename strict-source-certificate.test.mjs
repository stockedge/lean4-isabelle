import test from 'node:test'
import assert from 'node:assert/strict'
import {assertStrictSourceCertificate,reconstructStrictSourceCertificate} from './strict-source-certificate.mjs'

const sortProp={kind:'sort',level:{kind:'zero'}}
const bvar=index=>({kind:'bvar',index:String(index)})
const constExpr=name=>({kind:'const',name,levels:[]})
const app=(fn,arg)=>({kind:'app',function:fn,argument:arg})
const apps=(fn,...args)=>args.reduce(app,fn)
const forall=(name,domain,body,binderInfo='default')=>({kind:'forallE',name,binderInfo,domain,body})
const lam=(name,domain,body,binderInfo='default')=>({kind:'lam',name,binderInfo,domain,body})
const and=(left,right)=>apps(constExpr('And'),left,right)
const natType=constExpr('Nat')
const natLit=value=>({kind:'lit',literalKind:'nat',value:String(value)})
const natEq=(left,right,levels=[{kind:'succ',of:{kind:'zero'}}])=>
  apps({kind:'const',name:'Eq',levels},natType,left,right)
const eqRefl=value=>apps({kind:'const',name:'Eq.refl',levels:[{kind:'succ',of:{kind:'zero'}}]},natType,value)
const natSucc=value=>apps(constExpr('Nat.succ'),value)
const canonicalOfNat=value=>{
  const numeral=natLit(value)
  return apps({kind:'const',name:'OfNat.ofNat',levels:[{kind:'zero'}]},natType,numeral,
    app(constExpr('instOfNatNat'),numeral))
}
function sameTypeCase(selected){
  const type=forall('P',sortProp,
    forall('h0',bvar(0),forall('h1',bvar(1),bvar(2))))
  const proof=lam('P',sortProp,
    lam('h0',bvar(0),lam('h1',bvar(1),bvar(selected))))
  return {typeRawJson:JSON.stringify(type),valueRawJson:JSON.stringify(proof),
    formula:'SCImp (SCAtom 0) (SCImp (SCAtom 0) (SCAtom 0))',
    proof:`SCLam (SCLam (SCHyp ${selected===0?'0':'(Suc 0)'}))`}
}

test('reconstructs exact first and second references among same-typed assumptions',()=>{
  const first=sameTypeCase(1),second=sameTypeCase(0)
  assert.deepEqual(reconstructStrictSourceCertificate({typeRaw:JSON.parse(first.typeRawJson),valueRaw:JSON.parse(first.valueRawJson)}),
    {formula:first.formula,proof:first.proof,goalText:'(\\<forall>x0::bool. (x0 \\<longrightarrow> (x0 \\<longrightarrow> x0)))',
      bodyGoalText:'(x0 \\<longrightarrow> (x0 \\<longrightarrow> x0))',dataNames:['x0'],propNames:['x0'],natNames:[]})
  assert.deepEqual(reconstructStrictSourceCertificate({typeRaw:JSON.parse(second.typeRawJson),valueRaw:JSON.parse(second.valueRawJson)}),
    {formula:second.formula,proof:second.proof,goalText:'(\\<forall>x0::bool. (x0 \\<longrightarrow> (x0 \\<longrightarrow> x0)))',
      bodyGoalText:'(x0 \\<longrightarrow> (x0 \\<longrightarrow> x0))',dataNames:['x0'],propNames:['x0'],natNames:[]})
  assertStrictSourceCertificate(first)
  assertStrictSourceCertificate(second)
})

test('rejects changed raw expression payloads and coordinated checker-slot mutations',()=>{
  const valid=sameTypeCase(1)
  assert.throws(()=>assertStrictSourceCertificate({...valid,typeRawJson:'"bad"'}),/raw Expr JSON objects/)
  assert.throws(()=>assertStrictSourceCertificate({...valid,valueRawJson:JSON.stringify(JSON.parse(valid.valueRawJson).body)}),
    /source lambda domain differs/)
  assert.throws(()=>assertStrictSourceCertificate({...valid,proof:'SCLam (SCLam (SCHyp 0))'}),
    /does not match/)
  assert.throws(()=>assertStrictSourceCertificate({...valid,formula:'SCAtom 0'}),/does not match/)
})

test('rejects nonzero universes, out-of-range variables, and non-reference proof bodies',()=>{
  const valid=sameTypeCase(1)
  const changedType=JSON.parse(valid.typeRawJson)
  const changedValue=JSON.parse(valid.valueRawJson)
  changedType.domain.level={kind:'succ',of:{kind:'zero'}}
  changedValue.domain.level={kind:'succ',of:{kind:'zero'}}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:changedType,valueRaw:changedValue}),
    /formula node sort is outside/)
  const outOfRange=JSON.parse(valid.typeRawJson)
  outOfRange.body.body.body=bvar(7)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:outOfRange,valueRaw:JSON.parse(valid.valueRawJson)}),
    /out-of-range/)
  const computed=JSON.parse(valid.valueRawJson)
  computed.body.body.body={kind:'app',function:bvar(1),argument:bvar(0)}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:JSON.parse(valid.typeRawJson),valueRaw:computed}),
    /proof application argument/)
})

function conjunctionIntroCase(){
  const type=forall('P',sortProp,
    forall('Q',sortProp,
      forall('hP',bvar(1),forall('hQ',bvar(1),and(bvar(3),bvar(2))))))
  const value=lam('P',sortProp,
    lam('Q',sortProp,
      lam('hP',bvar(1),lam('hQ',bvar(1),
        apps(constExpr('And.intro'),bvar(3),bvar(2),bvar(1),bvar(0))))))
  return {type,value}
}

function conjunctionProjectionCase(which){
  const type=forall('P',sortProp,forall('Q',sortProp,
    forall('h',and(bvar(1),bvar(0)),which==='left'?bvar(2):bvar(1))))
  const value=lam('P',sortProp,lam('Q',sortProp,
    lam('h',and(bvar(1),bvar(0)),apps(constExpr(which==='left'?'And.left':'And.right'),
      bvar(2),bvar(1),bvar(0)))))
  return {type,value}
}

test('reconstructs exact conjunction introduction and projection certificates',()=>{
  const intro=conjunctionIntroCase()
  assert.deepEqual(reconstructStrictSourceCertificate({typeRaw:intro.type,valueRaw:intro.value}),{
    formula:'SCImp (SCAtom 0) (SCImp (SCAtom (Suc 0)) (SCAnd (SCAtom 0) (SCAtom (Suc 0))))',
    proof:'SCLam (SCLam (SCAndIntro (SCHyp (Suc 0)) (SCHyp 0)))',
    goalText:'(\\<forall>x0::bool. (\\<forall>x1::bool. (x0 \\<longrightarrow> (x1 \\<longrightarrow> (x0 \\<and> x1)))))',
    bodyGoalText:'(x0 \\<longrightarrow> (x1 \\<longrightarrow> (x0 \\<and> x1)))',dataNames:['x0','x1'],
    propNames:['x0','x1'],natNames:[]})
  for(const [which,expectedFormula,expectedProof] of [
    ['left','SCImp (SCAnd (SCAtom 0) (SCAtom (Suc 0))) (SCAtom 0)',
      'SCLam (SCAndLeft (SCAtom 0) (SCAtom (Suc 0)) (SCHyp 0))'],
    ['right','SCImp (SCAnd (SCAtom 0) (SCAtom (Suc 0))) (SCAtom (Suc 0))',
      'SCLam (SCAndRight (SCAtom 0) (SCAtom (Suc 0)) (SCHyp 0))'],
  ]){
    const projection=conjunctionProjectionCase(which)
    const reconstructed=reconstructStrictSourceCertificate({typeRaw:projection.type,valueRaw:projection.value})
    assert.equal(reconstructed.formula,expectedFormula)
    assert.equal(reconstructed.proof,expectedProof)
  }
})

test('renders every positive atom and proof slot as an explicit Suc numeral',()=>{
  const type=forall('P',sortProp,forall('Q',sortProp,forall('R',sortProp,
    forall('hP',bvar(2),forall('hQ',bvar(2),forall('hR',bvar(2),bvar(3)))))))
  const value=lam('P',sortProp,lam('Q',sortProp,lam('R',sortProp,
    lam('hP',bvar(2),lam('hQ',bvar(2),lam('hR',bvar(2),bvar(0)))))))
  const result=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value})
  assert.match(result.formula,/SCAtom \(Suc \(Suc 0\)\)/)
  assert.match(result.proof,/SCHyp 0/)
  assert.equal(result.dataNames.length,3)
})

test('rejects changed conjunction slots and projection endpoints in raw certificates',()=>{
  const intro=conjunctionIntroCase()
  const swapped=structuredClone(intro.value)
  const pairIntro=swapped.body.body.body.body
  pairIntro.argument=bvar(1)
  pairIntro.function.argument=bvar(0)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:intro.type,valueRaw:swapped}),
    /conjunction introduction proofs do not match/)

  const projection=conjunctionProjectionCase('left')
  const wrongPair=structuredClone(projection.value)
  const body=wrongPair.body.body.body
  body.function.argument=bvar(2)
  body.function.function.argument=bvar(1)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:projection.type,valueRaw:wrongPair}),
    /projection argument has a different exact pair type/)

  const wrongEndpoint=conjunctionProjectionCase('right')
  wrongEndpoint.type.body.body.body=bvar(2)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongEndpoint.type,valueRaw:wrongEndpoint.value}),
    /exact declaration conclusion type/)
})

test('reconstructs exact True introduction and False elimination certificates',()=>{
  const trueType=constExpr('True')
  const trueValue=constExpr('True.intro')
  const truth=reconstructStrictSourceCertificate({typeRaw:trueType,valueRaw:trueValue})
  assert.deepEqual(truth,{formula:'SCTrue',proof:'SCTrueIntro',goalText:'True',
    bodyGoalText:'True',dataNames:[],propNames:[],natNames:[]})
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(trueType),valueRawJson:JSON.stringify(trueValue),
    formula:'SCTrue',proof:'SCTrueIntro'})

  const falseElimType=forall('P',sortProp,forall('h',constExpr('False'),bvar(1)))
  const falseElimValue=lam('P',sortProp,lam('h',constExpr('False'),
    apps({kind:'const',name:'False.elim',levels:[{kind:'zero'}]},bvar(1),bvar(0))))
  const eliminated=reconstructStrictSourceCertificate({typeRaw:falseElimType,valueRaw:falseElimValue})
  assert.deepEqual(eliminated,{formula:'SCImp (SCFalse) (SCAtom 0)',
    proof:'SCLam (SCFalseElim (SCAtom 0) (SCHyp 0))',
    goalText:'(\\<forall>x0::bool. (False \\<longrightarrow> x0))',
    bodyGoalText:'(False \\<longrightarrow> x0)',dataNames:['x0'],propNames:['x0'],natNames:[]})
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(falseElimType),
    valueRawJson:JSON.stringify(falseElimValue),formula:eliminated.formula,proof:eliminated.proof})
})

test('rejects False elimination with wrong universes, premise, or target',()=>{
  const falseElimType=forall('P',sortProp,forall('h',constExpr('False'),bvar(1)))
  const falseElim=(levels,target,premise)=>lam('P',sortProp,lam('h',constExpr('False'),
    apps({kind:'const',name:'False.elim',levels},target,premise)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:falseElimType,
    valueRaw:falseElim([],bvar(1),bvar(0))}),/False\.elim has an unsupported universe level/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:falseElimType,
    valueRaw:falseElim([{kind:'succ',of:{kind:'zero'}}],bvar(1),bvar(0))}),/False\.elim/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:falseElimType,
    valueRaw:falseElim([{kind:'zero'}],bvar(0),bvar(0))}),/proof binder as an atom/)
  const wrongPremiseType=forall('P',sortProp,forall('h',bvar(0),bvar(1)))
  const wrongPremiseValue=lam('P',sortProp,lam('h',bvar(0),
    falseElim([{kind:'zero'}],bvar(1),bvar(0)).body.body))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongPremiseType,
    valueRaw:wrongPremiseValue}),/False\.elim argument is not an exact False proof/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),
    valueRaw:{kind:'const',name:'True.intro',levels:[{kind:'zero'}]}}),/not a supported local proof/)
})

test('reconstructs exact direct id and True.intro, and validates trivial body evidence',()=>{
  const identityType=forall('P',sortProp,forall('h',bvar(0),bvar(1)))
  const identityValue=lam('P',sortProp,lam('h',bvar(0),
    apps({kind:'const',name:'id',levels:[{kind:'zero'}]},bvar(1),bvar(0))))
  const identity=reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:identityValue})
  assert.deepEqual(identity,{formula:'SCImp (SCAtom 0) (SCAtom 0)',
    proof:'SCLam (SCId (SCHyp 0))',
    goalText:'(\\<forall>x0::bool. (x0 \\<longrightarrow> x0))',
    bodyGoalText:'(x0 \\<longrightarrow> x0)',dataNames:['x0'],propNames:['x0'],natNames:[]})
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(identityType),valueRawJson:JSON.stringify(identityValue),
    formula:identity.formula,proof:identity.proof})

  const trueIntro=reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:constExpr('True.intro')})
  assert.equal(trueIntro.proof,'SCTrueIntro')
  const trivialType=constExpr('True')
  const trivialValue=constExpr('trivial')
  const trivialEnvironment={name:'trivial',kind:'theorem',levelParams:[],type:constExpr('True'),value:constExpr('True.intro')}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:trivialType,valueRaw:trivialValue}),
    /exact exported declaration type\/body evidence/,
    'a raw trivial reference without exact exported environment evidence must not be certified')
  const trivial=reconstructStrictSourceCertificate({typeRaw:trivialType,valueRaw:trivialValue,
    dependencyEvidence:[trivialEnvironment]})
  assert.equal(trivial.proof,'SCTrueIntro')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(trivialType),valueRawJson:JSON.stringify(trivialValue),
    dependencyEnvRawJson:JSON.stringify([trivialEnvironment]),formula:trivial.formula,proof:trivial.proof})
  for(const invalidEnvironment of [
    {...trivialEnvironment,value:constExpr('False')},
    {...trivialEnvironment,type:constExpr('False')},
    {...trivialEnvironment,levelParams:['u']},
    {...trivialEnvironment,name:'trivial_alias'},
    {...trivialEnvironment,value:{kind:'const',name:'True.intro',levels:[{kind:'zero'}]}},
    {...trivialEnvironment,value:{...constExpr('True.intro'),proof:'hidden dependency'}},
    {...trivialEnvironment,type:{...constExpr('True'),proof:'hidden dependency'}}
  ]){
    assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:trivialType,valueRaw:trivialValue,
      dependencyEvidence:[invalidEnvironment]}),/exact exported declaration type\/body evidence/)
  }
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('False'),valueRaw:trivialValue,
    dependencyEvidence:[trivialEnvironment]}),/exact declaration conclusion type/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:trivialType,valueRaw:constExpr('True.intro'),
    dependencyEvidence:[trivialEnvironment]}),/dependency evidence must exactly match/,
    'environment evidence cannot be attached to an unrelated source expression')
  const lambdaType=forall('P',sortProp,constExpr('True'))
  const lambdaValue=lam('P',sortProp,constExpr('trivial'))
  const lambdaTrivial=reconstructStrictSourceCertificate({typeRaw:lambdaType,valueRaw:lambdaValue,
    dependencyEvidence:[trivialEnvironment]})
  assert.equal(lambdaTrivial.proof,'SCTrueIntro',
    'the exported environment evidence must remain bound after peeling a theorem lambda')

  const andType=apps(constExpr('And'),constExpr('True'),constExpr('True'))
  const andValue=apps({kind:'const',name:'And.intro',levels:[]},constExpr('True'),constExpr('True'),
    constExpr('trivial'),constExpr('True.intro'))
  const nestedAnd=reconstructStrictSourceCertificate({typeRaw:andType,valueRaw:andValue,
    dependencyEvidence:[trivialEnvironment]})
  assert.equal(nestedAnd.proof,'SCAndIntro (SCTrueIntro) (SCTrueIntro)',
    'the exported environment evidence must be gathered from conjunction proof children')
  const unusedMetadataType={kind:'mdata',metadataRepr:'mentions trivial only in metadata',body:trivialType}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:unusedMetadataType,valueRaw:constExpr('True.intro'),
    dependencyEvidence:[trivialEnvironment]}),/dependency evidence must exactly match/,
    'type metadata must not count as a proof dependency')
  const nested=structuredClone(identityValue)
  nested.body.body.argument=apps({kind:'const',name:'id',levels:[{kind:'zero'}]},bvar(1),bvar(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:nested}),
    /id wrapper must contain one direct local proof reference/)

  const wrongTypeArgument=structuredClone(identityValue)
  wrongTypeArgument.body.body.function.argument=bvar(0)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:wrongTypeArgument}),
    /proof binder as an atom/)
  const wrongUniverse=structuredClone(identityValue)
  wrongUniverse.body.body.function.function.levels=[{kind:'succ',of:{kind:'zero'}}]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:wrongUniverse}),
    /id wrapper has unsupported universe or application shape/)
})

test('reconstructs exact Nat Eq.refl terms for literals, successors, canonical OfNat, and Nat variables',()=>{
  const zero=natLit(0)
  const zeroProof=reconstructStrictSourceCertificate({typeRaw:natEq(zero,zero),valueRaw:eqRefl(zero)})
  assert.equal(zeroProof.formula,'SCNatEq (SCNatLiteral 0) (SCNatLiteral 0)')
  assert.equal(zeroProof.proof,'SCNatRefl (SCNatLiteral 0)')
  assert.equal(zeroProof.bodyGoalText,'((0::nat) = (0::nat))')
  assert.equal(zeroProof.goalText,'((0::nat) = (0::nat))')
  const zeroConstructor=constExpr('Nat.zero')
  const zeroConstructorProof=reconstructStrictSourceCertificate({
    typeRaw:natEq(zeroConstructor,zeroConstructor),valueRaw:eqRefl(zeroConstructor)})
  assert.equal(zeroConstructorProof.formula,'SCNatEq (SCNatZero) (SCNatZero)')
  assert.equal(zeroConstructorProof.proof,'SCNatRefl (SCNatZero)')
  assert.equal(zeroConstructorProof.goalText,'((0::nat) = (0::nat))')

  const successor=natSucc(natLit(1))
  const succProof=reconstructStrictSourceCertificate({typeRaw:natEq(successor,successor),valueRaw:eqRefl(successor)})
  assert.equal(succProof.formula,'SCNatEq (SCNatSuccessor (SCNatLiteral 1)) (SCNatSuccessor (SCNatLiteral 1))')
  assert.equal(succProof.proof,'SCNatRefl (SCNatSuccessor (SCNatLiteral 1))')
  assert.equal(succProof.goalText,'((Suc (1::nat)) = (Suc (1::nat)))')
  assert.equal(succProof.bodyGoalText,'((Suc (1::nat)) = (Suc (1::nat)))')

  const ofNat=canonicalOfNat(7)
  const ofNatProof=reconstructStrictSourceCertificate({typeRaw:natEq(ofNat,ofNat),valueRaw:eqRefl(ofNat)})
  assert.equal(ofNatProof.formula,'SCNatEq (SCNatOfNat 7) (SCNatOfNat 7)')
  assert.equal(ofNatProof.proof,'SCNatRefl (SCNatOfNat 7)')
  assert.equal(ofNatProof.goalText,'((7::nat) = (7::nat))')
  assert.equal(ofNatProof.bodyGoalText,'((7::nat) = (7::nat))')

  const zeroOfNat=canonicalOfNat(0)
  const natEqPremise=natEq(zeroOfNat,zeroOfNat)
  const natEqImplication=reconstructStrictSourceCertificate({
    typeRaw:forall('h',natEqPremise,constExpr('True')),
    valueRaw:lam('h',natEqPremise,constExpr('True.intro'))})
  assert.deepEqual(natEqImplication,{formula:'SCImp (SCNatEq (SCNatOfNat 0) (SCNatOfNat 0)) (SCTrue)',
    proof:'SCLam (SCTrueIntro)',
    goalText:'(((0::nat) = (0::nat)) \\<longrightarrow> True)',
    bodyGoalText:'(((0::nat) = (0::nat)) \\<longrightarrow> True)',dataNames:[],propNames:[],natNames:[]})

  const variableType=forall('n',natType,natEq(bvar(0),bvar(0)))
  const variableValue=lam('n',natType,eqRefl(bvar(0)))
  const variableProof=reconstructStrictSourceCertificate({typeRaw:variableType,valueRaw:variableValue})
  assert.deepEqual(variableProof,{formula:'SCNatEq (SCNatVariable (0)) (SCNatVariable (0))',
    proof:'SCNatRefl (SCNatVariable (0))',
    goalText:'(\\<forall>x0::nat. (x0 = x0))',bodyGoalText:'(x0 = x0)',
    dataNames:['x0'],propNames:[],natNames:['x0']})
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(variableType),valueRawJson:JSON.stringify(variableValue),
    formula:variableProof.formula,proof:variableProof.proof})
  assert.throws(()=>assertStrictSourceCertificate({typeRawJson:JSON.stringify(variableType),
    valueRawJson:JSON.stringify(lam('n',natType,eqRefl(natSucc(bvar(0))))),
    formula:variableProof.formula,proof:variableProof.proof}),/exact declaration conclusion type/)

  const mixedType=forall('P',sortProp,forall('n',natType,natEq(bvar(0),bvar(0))))
  const mixedValue=lam('P',sortProp,lam('n',natType,eqRefl(bvar(0))))
  const mixed=reconstructStrictSourceCertificate({typeRaw:mixedType,valueRaw:mixedValue})
  assert.equal(mixed.goalText,'(\\<forall>x0::bool. (\\<forall>x1::nat. (x1 = x1)))')
  assert.equal(mixed.formula,'SCNatEq (SCNatVariable (0)) (SCNatVariable (0))')
})

test('certifies the rfl alias only with its exact exported definition and signature',()=>{
  const param={kind:'param',name:'u'}
  const implicitForall=(name,domain,body)=>({kind:'forallE',name,binderInfo:'implicit',domain,body})
  const implicitLam=(name,domain,body)=>({kind:'lam',name,binderInfo:'implicit',domain,body})
  const universeConst=name=>({kind:'const',name,levels:[param]})
  const rflEnvironment={name:'rfl',kind:'definition',levelParams:['u'],
    type:implicitForall('α',{kind:'sort',level:param},implicitForall('a',bvar(0),
      apps(universeConst('Eq'),bvar(1),bvar(0),bvar(0)))),
    value:implicitLam('α',{kind:'sort',level:param},implicitLam('a',bvar(0),
      apps(universeConst('Eq.refl'),bvar(1),bvar(0))))}
  const type=natEq(natLit(5),natLit(5))
  const value=apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},natType,natLit(5))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value}),
    /rfl requires exact exported declaration type\/body evidence/)
  const result=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,
    dependencyEvidence:[rflEnvironment]})
  assert.equal(result.proof,'SCNatRefl (SCNatLiteral 5)')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(type),valueRawJson:JSON.stringify(value),
    dependencyEnvRawJson:JSON.stringify([rflEnvironment]),formula:result.formula,proof:result.proof})
  for(const malformed of [
    {...rflEnvironment,kind:'theorem'},
    {...rflEnvironment,levelParams:['v']},
    {...rflEnvironment,name:'rfl_alias'},
    {...rflEnvironment,type:{...rflEnvironment.type,body:{...rflEnvironment.type.body,body:constExpr('True')}}},
    {...rflEnvironment,value:{...rflEnvironment.value,body:{...rflEnvironment.value.body,body:constExpr('True.intro')}}}
  ]){
    assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,
      dependencyEvidence:[malformed]}),/exact exported declaration type\/body evidence/)
  }
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,
    dependencyEvidence:[rflEnvironment,rflEnvironment]}),/exactly match used source constants/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:constExpr('True.intro'),
    dependencyEvidence:[rflEnvironment]}),/exactly match used source constants/)
  const wrongCarrier=apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},constExpr('Bool'),natLit(5))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:wrongCarrier,
    dependencyEvidence:[rflEnvironment]}),/rfl certificate carrier is not exactly Nat/)
})

test('recursively checks exact generated private proof auxiliaries and rejects cycles, axioms, and forged evidence',()=>{
  const outerName='StrictProofTermEquality._proof_1'
  const innerName='StrictProofTermEquality._proof_2'
  const outer={name:outerName,kind:'theorem',levelParams:[],type:constExpr('True'),
    value:constExpr(innerName)}
  const inner={name:innerName,kind:'theorem',levelParams:[],type:constExpr('True'),
    value:constExpr('True.intro')}
  const sourceValue=constExpr(outerName)
  const result=reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:sourceValue,
    dependencyEvidence:[outer,inner]})
  assert.equal(result.formula,'SCTrue')
  assert.equal(result.proof,'SCTrueIntro')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(constExpr('True')),
    valueRawJson:JSON.stringify(sourceValue),dependencyEnvRawJson:JSON.stringify([outer,inner]),
    formula:result.formula,proof:result.proof})

  const cycleOuter={...outer,value:constExpr(innerName)}
  const cycleInner={...inner,value:constExpr(outerName)}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:sourceValue,
    dependencyEvidence:[cycleOuter,cycleInner]}),/dependency cycle/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:sourceValue,
    dependencyEvidence:[{...outer,kind:'axiom'},inner]}),/exact theorem declaration body\/type entry/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:sourceValue,
    dependencyEvidence:[{...outer,value:constExpr('False')},inner]}),/not a supported local proof/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),
    valueRaw:{...sourceValue,levels:[{kind:'zero'}]},dependencyEvidence:[outer,inner]}),
    /unsupported universe arguments/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),
    valueRaw:apps(sourceValue,constExpr('True')),dependencyEvidence:[outer,inner]}),
    /application has extra arguments/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:sourceValue,
    dependencyEvidence:[outer,inner,{...inner,name:'Other._proof_3'}]}),/exactly match used source constants/)
})

test('checks applied auxiliary binders, dependent argument types, and unused proof arguments',()=>{
  const propHelperName='StrictProofTermEquality._proof_7'
  const propHelperType=forall('P',sortProp,forall('h',bvar(0),bvar(1)))
  const propHelperValue=lam('P',sortProp,lam('h',bvar(0),bvar(0)))
  const propSourceType=forall('P',sortProp,forall('h',bvar(0),bvar(1)))
  const propSourceValue=lam('P',sortProp,lam('h',bvar(0),
    apps(constExpr(propHelperName),bvar(1),bvar(0))))
  const propEntry={name:propHelperName,kind:'theorem',levelParams:[],type:propHelperType,value:propHelperValue}
  const propResult=reconstructStrictSourceCertificate({typeRaw:propSourceType,valueRaw:propSourceValue,
    dependencyEvidence:[propEntry]})
  assert.equal(propResult.formula,'SCImp (SCAtom 0) (SCAtom 0)')
  assert.equal(propResult.proof,'SCLam (SCHyp 0)')

  const argumentInnerName='StrictProofTermEquality._proof_10'
  const argumentOuterName='StrictProofTermEquality._proof_11'
  const argumentInner={name:argumentInnerName,kind:'theorem',levelParams:[],type:constExpr('True'),
    value:constExpr('True.intro')}
  const argumentOuter={name:argumentOuterName,kind:'theorem',levelParams:[],
    type:forall('unused',constExpr('True'),constExpr('True')),
    value:lam('unused',constExpr('True'),constExpr('True.intro'))}
  const nestedArgumentValue=apps(constExpr(argumentOuterName),constExpr(argumentInnerName))
  const nestedArgument=reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:nestedArgumentValue,
    dependencyEvidence:[argumentOuter,argumentInner]})
  assert.equal(nestedArgument.proof,'SCTrueIntro')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:constExpr('True'),valueRaw:nestedArgumentValue,
    dependencyEvidence:[argumentOuter]}),/generated proof auxiliary requires an exact theorem declaration/)

  const natHelperName='StrictProofTermEquality._proof_8'
  const natHelperType=forall('n',natType,forall('h',natEq(bvar(0),bvar(0)),natEq(bvar(1),bvar(1))))
  const natHelperValue=lam('n',natType,lam('h',natEq(bvar(0),bvar(0)),bvar(0)))
  const natSourceType=forall('n',natType,forall('h',natEq(bvar(0),bvar(0)),natEq(bvar(1),bvar(1))))
  const natSourceValue=lam('n',natType,lam('h',natEq(bvar(0),bvar(0)),
    apps(constExpr(natHelperName),bvar(1),bvar(0))))
  const natEntry={name:natHelperName,kind:'theorem',levelParams:[],type:natHelperType,value:natHelperValue}
  const natResult=reconstructStrictSourceCertificate({typeRaw:natSourceType,valueRaw:natSourceValue,
    dependencyEvidence:[natEntry]})
  assert.equal(natResult.formula,
    'SCImp (SCNatEq (SCNatVariable (0)) (SCNatVariable (0))) (SCNatEq (SCNatVariable (0)) (SCNatVariable (0)))')
  assert.equal(natResult.proof,'SCLam (SCHyp 0)')

  const unusedHelperName='StrictProofTermEquality._proof_9'
  const unusedType=forall('P',sortProp,forall('h',bvar(0),forall('unused',constExpr('True'),bvar(2))))
  const unusedValue=lam('P',sortProp,lam('h',bvar(0),lam('unused',constExpr('True'),bvar(0))))
  const forbidden={kind:'const',name:'Forbidden.sourceAxiom',levels:[]}
  const unusedSourceValue=lam('P',sortProp,lam('h',bvar(0),
    apps(constExpr(unusedHelperName),bvar(1),bvar(0),forbidden)))
  const unusedEntry={name:unusedHelperName,kind:'theorem',levelParams:[],type:unusedType,value:unusedValue}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:propSourceType,valueRaw:unusedSourceValue,
    dependencyEvidence:[unusedEntry]}),/not a supported local proof/)

  const wrongProofArgument=lam('P',sortProp,lam('h',bvar(0),
    apps(constExpr(propHelperName),bvar(1),constExpr('True.intro'))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:propSourceType,valueRaw:wrongProofArgument,
    dependencyEvidence:[propEntry]}),/different exact binder formula|different exact declaration conclusion/)
  const wrongHelperLambda={...propEntry,value:lam('P',sortProp,lam('h',constExpr('False'),bvar(0)))}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:propSourceType,valueRaw:propSourceValue,
    dependencyEvidence:[wrongHelperLambda]}),/lambda domain differs/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:propSourceType,
    valueRaw:lam('P',sortProp,lam('h',bvar(0),app(constExpr(propHelperName),bvar(1)))),
    dependencyEvidence:[propEntry]}),/under-applied/)
})

test('rejects altered Eq.refl endpoints, universes, carriers, and computed or malformed Nat terms',()=>{
  const n=bvar(0)
  const type=forall('n',natType,natEq(n,n))
  const wrongEndpoint=lam('n',natType,eqRefl(natLit(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:wrongEndpoint}),
    /exact declaration conclusion type/)
  const zeroType=natEq(constExpr('Nat.zero'),natLit(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:zeroType,valueRaw:eqRefl(constExpr('Nat.zero'))}),
    /exact declaration conclusion type/,
    'Nat.zero and a numeral stay distinct raw constructors even when Lean can reduce them to the same value')
  const succVsLiteralType=natEq(natSucc(natLit(0)),natLit(1))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:succVsLiteralType,valueRaw:eqRefl(natSucc(natLit(0)))}),
    /exact declaration conclusion type/,
    'a successor term must not collapse into a closed literal in the source certificate')
  const ofNatVsLiteralType=natEq(canonicalOfNat(7),natLit(7))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:ofNatVsLiteralType,valueRaw:eqRefl(canonicalOfNat(7))}),
    /exact declaration conclusion type/,
    'canonical OfNat and literal constructors must remain distinct raw inputs')

  assert.throws(()=>reconstructStrictSourceCertificate({
    typeRaw:natEq(natLit(0),natLit(0),[{kind:'zero'}]),valueRaw:eqRefl(natLit(0))}),/unsupported exact universe/)
  const wrongReflUniverse=structuredClone(eqRefl(natLit(0)))
  wrongReflUniverse.function.function.levels=[{kind:'zero'}]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEq(natLit(0),natLit(0)),valueRaw:wrongReflUniverse}),
    /Eq\.refl has an unsupported exact universe/)

  const boolEq=apps({kind:'const',name:'Eq',levels:[{kind:'succ',of:{kind:'zero'}}]},
    constExpr('Bool'),natLit(0),natLit(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:boolEq,valueRaw:eqRefl(natLit(0))}),
    /equality carrier is not exactly Nat/)

  const computed=apps(constExpr('Nat.add'),natLit(1),natLit(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEq(computed,computed),valueRaw:eqRefl(computed)}),
    /outside the exact literal\/successor\/OfNat fragment/)

  const badOfNat=structuredClone(canonicalOfNat(7))
  badOfNat.argument.argument=natLit(8)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEq(badOfNat,badOfNat),valueRaw:eqRefl(badOfNat)}),
    /exact canonical Nat instance/)
  const badOfNatInstance=structuredClone(canonicalOfNat(7))
  badOfNatInstance.argument.function.name='instOfNatNatAlias'
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEq(badOfNatInstance,badOfNatInstance),
    valueRaw:eqRefl(badOfNatInstance)}),/exact canonical Nat instance/)
  const badOfNatUniverse=structuredClone(canonicalOfNat(7))
  badOfNatUniverse.function.function.function.levels=[{kind:'succ',of:{kind:'zero'}}]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEq(badOfNatUniverse,badOfNatUniverse),
    valueRaw:eqRefl(badOfNatUniverse)}),/unsupported exact application or universe shape/)
  const badOfNatCarrier=structuredClone(canonicalOfNat(7))
  badOfNatCarrier.function.function.argument=constExpr('Bool')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEq(badOfNatCarrier,badOfNatCarrier),
    valueRaw:eqRefl(badOfNatCarrier)}),/carrier is not exactly Nat/)
  const badOfNatNumeral=structuredClone(canonicalOfNat(7))
  badOfNatNumeral.argument.argument.value='07'
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEq(badOfNatNumeral,badOfNatNumeral),
    valueRaw:eqRefl(badOfNatNumeral)}),/canonical natural literal/)
  const badNatSlot=forall('n',natType,natEq(bvar(1),bvar(1)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:badNatSlot,valueRaw:lam('n',natType,eqRefl(bvar(0)))}),
    /out-of-range or non-Nat data binder/)
})
