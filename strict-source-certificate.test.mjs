import test from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {assertStrictSourceCertificate,assertStrictSourceCertificateBlock,reconstructStrictSourceCertificate} from './strict-source-certificate.mjs'

const equalityDeclarationEvidence=JSON.parse(readFileSync(new URL('./strict-source-dependency-fixture.json',import.meta.url),'utf8'))
const eqMprDeclarationEvidence=JSON.parse(readFileSync(new URL('./strict-eq-mpr-declaration.fixture.json',import.meta.url),'utf8'))
const eqMpDeclarationEvidence=JSON.parse(readFileSync(new URL('./strict-eq-mp-declaration.fixture.json',import.meta.url),'utf8'))
const ofEqTrueDeclarationEvidence=JSON.parse(readFileSync(new URL('./strict-of-eq-true-dependency-fixture.json',import.meta.url),'utf8'))
const ofEqTrueShardCertificate=JSON.parse(readFileSync(new URL('./strict-of-eq-true-shard-fixture.json',import.meta.url),'utf8'))
const natAddDependencyEvidence=JSON.parse(readFileSync(new URL('./strict-nat-add-dependency-fixture.json',import.meta.url),'utf8'))
const openTermSuccCongrArgEvidence=JSON.parse(readFileSync(new URL('./strict-open-term-succ-congrarg-dependency-fixture.json',import.meta.url),'utf8'))

const sortProp={kind:'sort',level:{kind:'zero'}}
const bvar=index=>({kind:'bvar',index:String(index)})
const constExpr=name=>({kind:'const',name,levels:[]})
const app=(fn,arg)=>({kind:'app',function:fn,argument:arg})
const apps=(fn,...args)=>args.reduce(app,fn)
const forall=(name,domain,body,binderInfo='default')=>({kind:'forallE',name,binderInfo,domain,body})
const lam=(name,domain,body,binderInfo='default')=>({kind:'lam',name,binderInfo,domain,body})
const letE=(name,domain,value,body,nondep=false)=>({kind:'letE',name,domain,value,body,nondep})
const and=(left,right)=>apps(constExpr('And'),left,right)
const or=(left,right)=>apps(constExpr('Or'),left,right)
const natType=constExpr('Nat')
const boolType=constExpr('Bool')
const stringType=constExpr('String')
const natListType=app({kind:'const',name:'List',levels:[{kind:'zero'}]},natType)
const natLit=value=>({kind:'lit',literalKind:'nat',value:String(value)})
const natEq=(left,right,levels=[{kind:'succ',of:{kind:'zero'}}])=>
  apps({kind:'const',name:'Eq',levels},natType,left,right)
const stringLit=value=>({kind:'lit',literalKind:'string',value})
const stringEq=(left,right,levels=[{kind:'succ',of:{kind:'zero'}}])=>
  apps({kind:'const',name:'Eq',levels},stringType,left,right)
const eqRefl=value=>apps({kind:'const',name:'Eq.refl',levels:[{kind:'succ',of:{kind:'zero'}}]},natType,value)
const eqAt=(carrier,left,right,levels=[{kind:'succ',of:{kind:'zero'}}])=>
  apps({kind:'const',name:'Eq',levels},carrier,left,right)
const eqMpr=(left,right,equality,argument)=>apps(
  {kind:'const',name:'Eq.mpr',levels:[{kind:'zero'}]},left,right,equality,argument)
const eqMp=(left,right,equality,argument)=>apps(
  {kind:'const',name:'Eq.mp',levels:[{kind:'zero'}]},left,right,equality,argument)
const eqReflAt=(carrier,value,levels=[{kind:'succ',of:{kind:'zero'}}])=>
  apps({kind:'const',name:'Eq.refl',levels},carrier,value)
const boolTrue=constExpr('Bool.true')
const boolFalse=constExpr('Bool.false')
const eqSymm=(left,right,proof)=>apps(
  {kind:'const',name:'Eq.symm',levels:[{kind:'succ',of:{kind:'zero'}}]},natType,left,right,proof)
const eqTrans=(left,middle,right,leftProof,rightProof)=>apps(
  {kind:'const',name:'Eq.trans',levels:[{kind:'succ',of:{kind:'zero'}}]},
  natType,left,middle,right,leftProof,rightProof)
const natSucc=value=>apps(constExpr('Nat.succ'),value)
const canonicalOfNat=value=>{
  const numeral=natLit(value)
  return apps({kind:'const',name:'OfNat.ofNat',levels:[{kind:'zero'}]},natType,numeral,
    app(constExpr('instOfNatNat'),numeral))
}
function exactRflEnvironment(){
  const level={kind:'param',name:'u'}
  const implicitForall=(name,domain,body)=>({kind:'forallE',name,binderInfo:'implicit',domain,body})
  const implicitLam=(name,domain,body)=>({kind:'lam',name,binderInfo:'implicit',domain,body})
  const universeConst=name=>({kind:'const',name,levels:[level]})
  return {name:'rfl',kind:'definition',levelParams:['u'],
    type:implicitForall('α',{kind:'sort',level},implicitForall('a',bvar(0),
      apps(universeConst('Eq'),bvar(1),bvar(0),bvar(0)))),
    value:implicitLam('α',{kind:'sort',level},implicitLam('a',bvar(0),
      apps(universeConst('Eq.refl'),bvar(1),bvar(0))))}
}
function syntheticEqMprEnvironment(){
  const level={kind:'param',name:'u'},sort={kind:'sort',level}
  const eqLevels=[{kind:'succ',of:level}],recLevels=[level,{kind:'succ',of:level}]
  const universeConst=(name,levels)=>({kind:'const',name,levels})
  const implicitForall=(name,domain,body)=>forall(name,domain,body,'implicit')
  const implicitLam=(name,domain,body)=>lam(name,domain,body,'implicit')
  const motive=lam('x',sort,lam('h',apps(universeConst('Eq',eqLevels),sort,bvar(4),bvar(0)),bvar(1)))
  const symm=apps(universeConst('Eq.symm',eqLevels),sort,bvar(3),bvar(2),bvar(1))
  const rec=apps(universeConst('Eq.rec',recLevels),sort,bvar(1),motive,bvar(0),bvar(3),symm)
  return {name:'Eq.mpr',kind:'definition',levelParams:['u'],
    type:implicitForall('α',sort,implicitForall('β',sort,
      forall('h',apps(universeConst('Eq',eqLevels),sort,bvar(1),bvar(0)),
        forall('b',bvar(0),bvar(3))))),
    value:implicitLam('α',sort,implicitLam('β',sort,
      lam('h',apps(universeConst('Eq',eqLevels),sort,bvar(1),bvar(0)),
        lam('b',bvar(0),rec))))}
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
      bodyGoalText:'(x0 \\<longrightarrow> (x0 \\<longrightarrow> x0))',dataNames:['x0'],propNames:['x0'],natNames:[],listNames:[],arrayNames:[]})
  assert.deepEqual(reconstructStrictSourceCertificate({typeRaw:JSON.parse(second.typeRawJson),valueRaw:JSON.parse(second.valueRawJson)}),
    {formula:second.formula,proof:second.proof,goalText:'(\\<forall>x0::bool. (x0 \\<longrightarrow> (x0 \\<longrightarrow> x0)))',
      bodyGoalText:'(x0 \\<longrightarrow> (x0 \\<longrightarrow> x0))',dataNames:['x0'],propNames:['x0'],natNames:[],listNames:[],arrayNames:[]})
  assertStrictSourceCertificate(first)
  assertStrictSourceCertificate(second)
})

test('reconstructs exact Eq.mpr over proposition equality with recursive premises',()=>{
  const type=forall('P',sortProp,forall('Q',sortProp,
    forall('h',eqAt(sortProp,bvar(1),bvar(0)),forall('hQ',bvar(1),bvar(3)))))
  const proof=lam('P',sortProp,lam('Q',sortProp,
    lam('h',eqAt(sortProp,bvar(1),bvar(0)),
      lam('hQ',bvar(1),eqMpr(bvar(3),bvar(2),bvar(1),bvar(0))))))
  const mprEvidence=[...equalityDeclarationEvidence.filter(item=>item.name==='Eq.symm'||item.name==='rfl'),
    eqMprDeclarationEvidence].sort((left,right)=>left.name.localeCompare(right.name))
  const certificate=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:proof,dependencyEvidence:mprEvidence})
  assert.equal(certificate.formula,
    'SCImp (SCPropEq (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom (Suc 0)) (SCAtom 0))')
  assert.equal(certificate.proof,
    'SCLam (SCLam (SCPropMpr (SCAtom 0) (SCAtom (Suc 0)) (SCHyp (Suc 0)) (SCHyp 0)))')
  assert.equal(certificate.bodyGoalText,'((x0 = x1) \\<longrightarrow> (x1 \\<longrightarrow> x0))')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(type),valueRawJson:JSON.stringify(proof),
    dependencyEnvRawJson:JSON.stringify(mprEvidence),
    formula:certificate.formula,proof:certificate.proof})
  const forgedMprEvidence=structuredClone(mprEvidence)
  const mpr=forgedMprEvidence.find(item=>item.name==='Eq.mpr')
  const corruptRec=expr=>{
    if(!expr||typeof expr!=='object')return false
    if(expr.kind==='const'&&expr.name==='Eq.rec'){expr.levels=[{kind:'zero'}];return true}
    for(const value of Object.values(expr)){
      if(Array.isArray(value)){for(const item of value)if(corruptRec(item))return true}
      else if(corruptRec(value))return true
    }
    return false
  }
  assert.ok(corruptRec(mpr.value))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:proof,
    dependencyEvidence:forgedMprEvidence}),/Eq\.mpr lacks exact exported type\/body evidence/)
  const syntheticEvidence=[...equalityDeclarationEvidence.filter(item=>item.name==='Eq.symm'||item.name==='rfl'),
    syntheticEqMprEnvironment()].sort((left,right)=>left.name.localeCompare(right.name))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:proof,
    dependencyEvidence:syntheticEvidence}),/Eq\.mpr lacks exact exported type\/body evidence/,
    'the synthetic Eq.mpr declaration must not substitute for the pinned Lean export')

  const typeWithProps=forall('P',sortProp,forall('Q',sortProp,
    forall('h',eqAt(sortProp,bvar(1),bvar(0)),forall('hQ',bvar(1),bvar(3)))))
  const dataEquality=eqMpr(natType,natType,eqReflAt(natType,natLit(1)),eqReflAt(natType,natLit(1)))
  assert.throws(()=>reconstructStrictSourceCertificate({
    typeRaw:forall('h',eqAt(natType,natLit(1),natLit(1)),
      eqAt(natType,natLit(1),natLit(1))),valueRaw:lam('h',
        eqAt(natType,natLit(1),natLit(1)),dataEquality)}),/formula node|proposition atom|Eq\.mpr/)
  const badEndpoints=lam('P',sortProp,lam('Q',sortProp,
    lam('h',eqAt(sortProp,bvar(1),bvar(0)),lam('hQ',bvar(1),
      eqMpr(bvar(3),bvar(3),bvar(1),bvar(0))))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:typeWithProps,valueRaw:badEndpoints}),
    /equality premise differs|argument differs/)
  const wrongUniverseProof=lam('P',sortProp,lam('Q',sortProp,
    lam('h',eqAt(sortProp,bvar(1),bvar(0)),lam('hQ',bvar(1),
      apps({kind:'const',name:'Eq.mpr',levels:[{kind:'succ',of:{kind:'zero'}}]},
        bvar(3),bvar(2),bvar(1),bvar(0))))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:typeWithProps,valueRaw:wrongUniverseProof}),
    /unsupported exact universe/)
})

test('reconstructs exact Eq.mp over proposition equality with recursive premises',()=>{
  const type=forall('P',sortProp,forall('Q',sortProp,
    forall('h',eqAt(sortProp,bvar(1),bvar(0)),forall('hP',bvar(2),bvar(2)))))
  const proof=lam('P',sortProp,lam('Q',sortProp,
    lam('h',eqAt(sortProp,bvar(1),bvar(0)),
      lam('hP',bvar(2),eqMp(bvar(3),bvar(2),bvar(1),bvar(0))))))
  const mpEvidence=[eqMpDeclarationEvidence]
  const certificate=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:proof,dependencyEvidence:mpEvidence})
  assert.equal(certificate.formula,
    'SCImp (SCPropEq (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom 0) (SCAtom (Suc 0)))')
  assert.equal(certificate.proof,
    'SCLam (SCLam (SCPropMp (SCAtom 0) (SCAtom (Suc 0)) (SCHyp (Suc 0)) (SCHyp 0)))')
  assert.equal(certificate.bodyGoalText,'((x0 = x1) \\<longrightarrow> (x0 \\<longrightarrow> x1))')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(type),valueRawJson:JSON.stringify(proof),
    dependencyEnvRawJson:JSON.stringify(mpEvidence),formula:certificate.formula,proof:certificate.proof})

  const withoutEvidence=mpEvidence.filter(item=>item.name!=='Eq.mp')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:proof,
    dependencyEvidence:withoutEvidence}),/Eq\.mp requires exact exported declaration type\/body evidence/)
  const forged=structuredClone(mpEvidence)
  forged.find(item=>item.name==='Eq.mp').value.body.body.body.body={kind:'const',name:'True.intro',levels:[]}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:proof,dependencyEvidence:forged}),
    /Eq\.mp requires exact exported declaration type\/body evidence/)
  const badEndpoints=lam('P',sortProp,lam('Q',sortProp,
    lam('h',eqAt(sortProp,bvar(1),bvar(0)),lam('hP',bvar(2),
      eqMp(bvar(3),bvar(3),bvar(1),bvar(0))))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:badEndpoints,
    dependencyEvidence:mpEvidence}),/equality premise differs|argument differs/)
  const wrongUniverse=lam('P',sortProp,lam('Q',sortProp,
    lam('h',eqAt(sortProp,bvar(1),bvar(0)),lam('hP',bvar(2),
      apps({kind:'const',name:'Eq.mp',levels:[{kind:'succ',of:{kind:'zero'}}]},
        bvar(3),bvar(2),bvar(1),bvar(0))))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:wrongUniverse,
    dependencyEvidence:mpEvidence}),/unsupported exact universe/)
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

test('Or and Iff introduction certificates reject side, direction, and universe mutations',()=>{
  const orType=forall('P',sortProp,forall('Q',sortProp,forall('h',bvar(1),or(bvar(2),bvar(1)))))
  const orValue=lam('P',sortProp,lam('Q',sortProp,lam('h',bvar(1),
    apps(constExpr('Or.inl'),bvar(2),bvar(1),bvar(0)))))
  const acceptedOr=reconstructStrictSourceCertificate({typeRaw:orType,valueRaw:orValue})
  assert.equal(acceptedOr.proof,'SCLam (SCOrLeft (SCAtom 0) (SCAtom (Suc 0)) (SCHyp 0))')
  const wrongOrSide=structuredClone(orValue)
  wrongOrSide.body.body.body=apps(constExpr('Or.inr'),bvar(2),bvar(1),bvar(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:orType,valueRaw:wrongOrSide}),
    /disjunction introduction proof differs/)
  const wrongOrUniverse=structuredClone(orValue)
  wrongOrUniverse.body.body.body=apps({kind:'const',name:'Or.inl',levels:[{kind:'zero'}]},
    bvar(2),bvar(1),bvar(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:orType,valueRaw:wrongOrUniverse}),
    /unsupported|proof node|application/)

  const pair=and(constExpr('True'),constExpr('True'))
  const forwardType=forall('h',constExpr('True'),pair)
  const backwardType=forall('h',pair,constExpr('True'))
  const iffType=forall('forward',forwardType,forall('backward',backwardType,
    apps(constExpr('Iff'),constExpr('True'),pair)))
  const iffValue=lam('forward',forwardType,lam('backward',backwardType,
    apps(constExpr('Iff.intro'),constExpr('True'),pair,bvar(1),bvar(0))))
  const acceptedIff=reconstructStrictSourceCertificate({typeRaw:iffType,valueRaw:iffValue})
  assert.match(acceptedIff.proof,/SCHyp/)
  const wrongIffDirection=lam('forward',forwardType,lam('backward',backwardType,
    apps(constExpr('Iff.intro'),constExpr('True'),pair,bvar(0),bvar(1))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:iffType,valueRaw:wrongIffDirection}),
    /directions differ/)
  const wrongIffUniverse=lam('forward',forwardType,lam('backward',backwardType,
    apps({kind:'const',name:'Iff.intro',levels:[{kind:'zero'}]},
      constExpr('True'),pair,bvar(1),bvar(0))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:iffType,valueRaw:wrongIffUniverse}),
    /unsupported|proof node|application/)
})

test('reconstructs Iff.intro with exact nested implication lambdas and captured hypotheses',()=>{
  const iffType=forall('a',sortProp,forall('b',sortProp,
    forall('ha',bvar(1),forall('hb',bvar(1),apps(constExpr('Iff'),bvar(3),bvar(2))))))
  const iffValue=lam('a',sortProp,lam('b',sortProp,
    lam('ha',bvar(1),lam('hb',bvar(1),apps(constExpr('Iff.intro'),bvar(3),bvar(2),
      lam('forward',bvar(3),bvar(1)),lam('backward',bvar(2),bvar(2)))))))
  const certificate=reconstructStrictSourceCertificate({typeRaw:iffType,valueRaw:iffValue})
  assert.equal(certificate.formula,
    'SCImp (SCAtom 0) (SCImp (SCAtom (Suc 0)) (SCAnd (SCImp (SCAtom 0) (SCAtom (Suc 0))) (SCImp (SCAtom (Suc 0)) (SCAtom 0))))')
  assert.equal(certificate.proof,
    'SCLam (SCLam (SCAndIntro (SCLam (SCHyp (Suc 0))) (SCLam (SCHyp (Suc (Suc 0))))))')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(iffType),valueRawJson:JSON.stringify(iffValue),
    formula:certificate.formula,proof:certificate.proof})

  const wrongBinderInfo=structuredClone(iffValue)
  wrongBinderInfo.body.body.body.body.function.argument.binderInfo='implicit'
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:iffType,valueRaw:wrongBinderInfo}),
    /unsupported binder info/)
  const wrongDirection=structuredClone(iffValue)
  wrongDirection.body.body.body.body.function.argument.body=bvar(2)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:iffType,valueRaw:wrongDirection}),
    /Iff\.intro directions/)

  const trivialEnvironment={name:'trivial',kind:'theorem',levelParams:[],type:constExpr('True'),value:constExpr('True.intro')}
  const trueIffType=apps(constExpr('Iff'),constExpr('True'),constExpr('True'))
  const trueIffValue=apps(constExpr('Iff.intro'),constExpr('True'),constExpr('True'),
    lam('forward',constExpr('True'),constExpr('trivial')),
    lam('backward',constExpr('True'),constExpr('trivial')))
  const trueIff=reconstructStrictSourceCertificate({typeRaw:trueIffType,valueRaw:trueIffValue,
    dependencyEvidence:[trivialEnvironment]})
  assert.equal(trueIff.proof,'SCAndIntro (SCLam (SCTrueIntro)) (SCLam (SCTrueIntro))')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(trueIffType),valueRawJson:JSON.stringify(trueIffValue),
    dependencyEnvRawJson:JSON.stringify([trivialEnvironment]),formula:trueIff.formula,proof:trueIff.proof})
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
    propNames:['x0','x1'],natNames:[],listNames:[],arrayNames:[]})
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

test('certifies List Nat reflexivity with exact universe, binder order, and rfl evidence',()=>{
  const listEq=(left,right,carrier=natListType,levels=[{kind:'succ',of:{kind:'zero'}}])=>
    apps({kind:'const',name:'Eq',levels},carrier,left,right)
  const listRefl=(value,carrier=natListType,levels=[{kind:'succ',of:{kind:'zero'}}])=>
    apps({kind:'const',name:'Eq.refl',levels},carrier,value)
  const rfl=exactRflEnvironment()
  const names=['l','lPrime','lSub1','lSub2','lSub5','xs','ps']
  for(const sourceName of names){
    const type=forall(sourceName,natListType,listEq(bvar(0),bvar(0)))
    const value=lam(sourceName,natListType,
      apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},natListType,bvar(0)))
    const result=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,dependencyEvidence:[rfl]})
    assert.deepEqual(result,{formula:'SCListEq (SCListVariable (0)) (SCListVariable (0))',
      proof:'SCListRefl (SCListVariable (0))',
      goalText:'(\\<forall>x0::(nat list). (x0 = x0))',bodyGoalText:'(x0 = x0)',
      dataNames:['x0'],propNames:[],natNames:[],listNames:['x0'],arrayNames:[]})
  }
  const explicitType=forall('xs',natListType,listEq(bvar(0),bvar(0)))
  const explicitValue=lam('xs',natListType,listRefl(bvar(0)))
  assert.equal(reconstructStrictSourceCertificate({typeRaw:explicitType,valueRaw:explicitValue}).proof,
    'SCListRefl (SCListVariable (0))')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:explicitType,valueRaw:explicitValue,
    dependencyEvidence:[rfl]}),/dependency evidence must exactly match used source constants in canonical order/)
  const mixedType=forall('xs',natListType,forall('n',natType,
    forall('ys',natListType,listEq(bvar(2),bvar(2)))))
  const mixedValue=lam('xs',natListType,lam('n',natType,lam('ys',natListType,
    listRefl(bvar(2)))))
  const mixed=reconstructStrictSourceCertificate({typeRaw:mixedType,valueRaw:mixedValue})
  assert.equal(mixed.proof,'SCListRefl (SCListVariable (0))')
  assert.deepEqual(mixed.listNames,['x0','x2'])
  assert.equal(mixed.bodyGoalText,'(x0 = x0)')
  const secondListType=forall('xs',natListType,forall('n',natType,
    forall('ys',natListType,listEq(bvar(0),bvar(0)))))
  const secondListValue=lam('xs',natListType,lam('n',natType,lam('ys',natListType,
    listRefl(bvar(0)))))
  const secondList=reconstructStrictSourceCertificate({typeRaw:secondListType,valueRaw:secondListValue})
  assert.equal(secondList.formula,'SCListEq (SCListVariable ((Suc 0))) (SCListVariable ((Suc 0)))')
  assert.equal(secondList.proof,'SCListRefl (SCListVariable ((Suc 0)))')
  assert.equal(secondList.bodyGoalText,'(x2 = x2)')
})

test('certifies Array Nat reflexivity in a distinct HOL type and keeps mixed binder slots exact',()=>{
  const arrayType=app({kind:'const',name:'Array',levels:[{kind:'zero'}]},natType)
  const arrayEq=(left,right,carrier=arrayType,levels=[{kind:'succ',of:{kind:'zero'}}])=>
    apps({kind:'const',name:'Eq',levels},carrier,left,right)
  const arrayRefl=(value,carrier=arrayType,levels=[{kind:'succ',of:{kind:'zero'}}])=>
    apps({kind:'const',name:'Eq.refl',levels},carrier,value)
  const rfl=exactRflEnvironment()
  const type=forall('arr',arrayType,arrayEq(bvar(0),bvar(0)))
  const alias=lam('arr',arrayType,apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},arrayType,bvar(0)))
  const certified=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:alias,dependencyEvidence:[rfl]})
  assert.deepEqual(certified,{formula:'SCArrayEq (SCArrayVariable (0)) (SCArrayVariable (0))',
    proof:'SCArrayRefl (SCArrayVariable (0))',
    goalText:'(\\<forall>x0::strict_cert_array. (x0 = x0))',bodyGoalText:'(x0 = x0)',
    dataNames:['x0'],propNames:[],natNames:[],listNames:[],arrayNames:['x0']})
  assert.doesNotMatch(certified.goalText,/nat list/)
  const explicit=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:lam('arr',arrayType,arrayRefl(bvar(0)))})
  assert.equal(explicit.proof,'SCArrayRefl (SCArrayVariable (0))')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,
    valueRaw:lam('arr',arrayType,arrayRefl(bvar(0))),dependencyEvidence:[rfl]}),
  /dependency evidence must exactly match used source constants in canonical order/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,
    valueRaw:lam('arr',arrayType,apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},arrayType,bvar(0)))}),
  /rfl requires exact exported declaration type\/body evidence/)
  const mixedType=forall('xs',natListType,forall('arr',arrayType,arrayEq(bvar(0),bvar(0))))
  const mixedValue=lam('xs',natListType,lam('arr',arrayType,arrayRefl(bvar(0))))
  const mixed=reconstructStrictSourceCertificate({typeRaw:mixedType,valueRaw:mixedValue})
  assert.equal(mixed.goalText,'(\\<forall>x0::(nat list). (\\<forall>x1::strict_cert_array. (x1 = x1)))')
  assert.deepEqual(mixed.listNames,['x0'])
  assert.deepEqual(mixed.arrayNames,['x1'])
  assert.equal(mixed.formula,'SCArrayEq (SCArrayVariable (0)) (SCArrayVariable (0))')
})

test('rejects Array, wrong List element/universe, and malformed List equality/refl terms',()=>{
  const rfl=exactRflEnvironment()
  const arrayNat=app({kind:'const',name:'Array',levels:[{kind:'zero'}]},natType)
  const arrayInt=app({kind:'const',name:'Array',levels:[{kind:'zero'}]},constExpr('Int'))
  const listInt=app({kind:'const',name:'List',levels:[{kind:'zero'}]},constExpr('Int'))
  const listEq=(carrier,left,right,levels=[{kind:'succ',of:{kind:'zero'}}])=>
    apps({kind:'const',name:'Eq',levels},carrier,left,right)
  const listRefl=(carrier,value,levels=[{kind:'succ',of:{kind:'zero'}}])=>
    apps({kind:'const',name:'Eq.refl',levels},carrier,value)
  for(const carrier of [arrayInt,listInt,app({kind:'const',name:'List',levels:[{kind:'succ',of:{kind:'zero'}}]},natType),
    app({kind:'const',name:'Array',levels:[{kind:'succ',of:{kind:'zero'}}]},natType)]){
    const type=forall('xs',carrier,listEq(carrier,bvar(0),bvar(0)))
    const value=lam('xs',carrier,listRefl(carrier,bvar(0)))
    assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,dependencyEvidence:[rfl]}),
      /exactly Nat or Bool or List Nat|outside the atom\/implication\/Nat\/Bool\/List-equality fragment/)
  }
  const wrongEndpointType=forall('xs',natListType,listEq(natListType,bvar(0),bvar(1)))
  const wrongEndpointValue=lam('xs',natListType,
    apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},natListType,bvar(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongEndpointType,
    valueRaw:wrongEndpointValue,dependencyEvidence:[rfl]}),/out-of-range/)
  const wrongUniverse=forall('xs',natListType,
    listEq(natListType,bvar(0),bvar(0),[{kind:'zero'}]))
  const validRefl=lam('xs',natListType,
    apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},natListType,bvar(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongUniverse,
    valueRaw:validRefl,dependencyEvidence:[rfl]}),/unsupported exact universe or application shape/)
  const wrongReflCarrier=forall('xs',natListType,listEq(natListType,bvar(0),bvar(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongReflCarrier,
    valueRaw:lam('xs',natListType,listRefl(natType,bvar(0))),dependencyEvidence:[rfl]}),
    /not exactly Nat or List Nat|out-of-range or non-Nat data binder/)
  const wrongReflUniverse=forall('xs',natListType,listEq(natListType,bvar(0),bvar(0)))
  const badUniverseValue=lam('xs',natListType,
    listRefl(natListType,bvar(0),[{kind:'zero'}]))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongReflUniverse,valueRaw:badUniverseValue}),
    /unsupported exact universe or application shape/)
  const distinctListType=forall('xs',natListType,forall('ys',natListType,
    listEq(natListType,bvar(1),bvar(1))))
  const distinctListWrongProof=lam('xs',natListType,lam('ys',natListType,
    listRefl(natListType,bvar(0))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:distinctListType,valueRaw:distinctListWrongProof}),
    /exact declaration conclusion type/)
  const listBinderArrayGoal=forall('xs',natListType,
    apps({kind:'const',name:'Eq',levels:[{kind:'succ',of:{kind:'zero'}}]},arrayNat,bvar(0),bvar(0)))
  const listBinderArrayProof=lam('xs',natListType,
    apps({kind:'const',name:'Eq.refl',levels:[{kind:'succ',of:{kind:'zero'}}]},arrayNat,bvar(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:listBinderArrayGoal,valueRaw:listBinderArrayProof}),
    /Array Nat term references an out-of-range or non-Array-Nat data binder/)
  const arrayBinderListGoal=forall('xs',arrayNat,listEq(natListType,bvar(0),bvar(0)))
  const arrayBinderListProof=lam('xs',arrayNat,
    apps({kind:'const',name:'Eq.refl',levels:[{kind:'succ',of:{kind:'zero'}}]},natListType,bvar(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:arrayBinderListGoal,valueRaw:arrayBinderListProof}),
    /List Nat term references an out-of-range or non-List-Nat data binder/)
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
    bodyGoalText:'True',dataNames:[],propNames:[],natNames:[],listNames:[],arrayNames:[]})
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(trueType),valueRawJson:JSON.stringify(trueValue),
    formula:'SCTrue',proof:'SCTrueIntro'})

  const falseElimType=forall('P',sortProp,forall('h',constExpr('False'),bvar(1)))
  const falseElimValue=lam('P',sortProp,lam('h',constExpr('False'),
    apps({kind:'const',name:'False.elim',levels:[{kind:'zero'}]},bvar(1),bvar(0))))
  const eliminated=reconstructStrictSourceCertificate({typeRaw:falseElimType,valueRaw:falseElimValue})
  assert.deepEqual(eliminated,{formula:'SCImp (SCFalse) (SCAtom 0)',
    proof:'SCLam (SCFalseElim (SCAtom 0) (SCHyp 0))',
    goalText:'(\\<forall>x0::bool. (False \\<longrightarrow> x0))',
    bodyGoalText:'(False \\<longrightarrow> x0)',dataNames:['x0'],propNames:['x0'],natNames:[],listNames:[],arrayNames:[]})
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
  const idLevel={kind:'param',name:'u'}
  const idDeclaration={name:'id',kind:'definition',levelParams:['u'],
    type:forall('α',{kind:'sort',level:idLevel},forall('a',bvar(0),bvar(1),'default'),'implicit'),
    value:lam('α',{kind:'sort',level:idLevel},lam('a',bvar(0),bvar(0),'default'),'implicit')}
  const identityType=forall('P',sortProp,forall('h',bvar(0),bvar(1)))
  const identityValue=lam('P',sortProp,lam('h',bvar(0),
    apps({kind:'const',name:'id',levels:[{kind:'zero'}]},bvar(1),bvar(0))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:identityValue}),
    /exact exported identity declaration/)
  const identity=reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:identityValue,
    dependencyEvidence:[idDeclaration]})
  assert.deepEqual(identity,{formula:'SCImp (SCAtom 0) (SCAtom 0)',
    proof:'SCLam (SCId (SCHyp 0))',
    goalText:'(\\<forall>x0::bool. (x0 \\<longrightarrow> x0))',
    bodyGoalText:'(x0 \\<longrightarrow> x0)',dataNames:['x0'],propNames:['x0'],natNames:[],listNames:[],arrayNames:[]})
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(identityType),valueRawJson:JSON.stringify(identityValue),
    dependencyEnvRawJson:JSON.stringify([idDeclaration]),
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
  const nestedIdentity=reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:nested,
    dependencyEvidence:[idDeclaration]})
  assert.equal(nestedIdentity.proof,'SCLam (SCId (SCId (SCHyp 0)))')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:nested,
    dependencyEvidence:[{...idDeclaration,value:lam('α',{kind:'sort',level:idLevel},
      lam('a',bvar(0),bvar(1),'default'),'implicit')}] }),
    /exact exported identity declaration/)

  const definitionalMismatchType=forall('n',natType,
    forall('h',natEq(constExpr('Nat.zero'),bvar(0)),natEq(natLit(0),bvar(1))))
  const definitionalMismatchValue=lam('n',natType,lam('h',natEq(constExpr('Nat.zero'),bvar(0)),
    apps({kind:'const',name:'id',levels:[{kind:'zero'}]},natEq(constExpr('Nat.zero'),bvar(1)),bvar(0))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:definitionalMismatchType,
    valueRaw:definitionalMismatchValue,dependencyEvidence:[idDeclaration]}),
    /exact declaration conclusion type/,
    'id must not bridge even simple definitional equality unless the exact certificate conversion recognizes it')

  const malformedNatAdd=apps({kind:'const',name:'HAdd.hAdd',levels:[
    {kind:'succ',of:{kind:'zero'}},{kind:'zero'},{kind:'zero'}]},natType,natType,natType,
    apps({kind:'const',name:'instHAdd',levels:[{kind:'zero'}]},natType,constExpr('instAddNat')),
    canonicalOfNat(2),canonicalOfNat(3))
  const malformedIdType=forall('n',natType,
    forall('h',natEq(canonicalOfNat(5),bvar(0)),natEq(malformedNatAdd,bvar(1))))
  const malformedIdValue=lam('n',natType,lam('h',natEq(canonicalOfNat(5),bvar(0)),
    apps({kind:'const',name:'id',levels:[{kind:'zero'}]},natEq(malformedNatAdd,bvar(1)),bvar(0))))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:malformedIdType,
    valueRaw:malformedIdValue,dependencyEvidence:[idDeclaration,...natAddDependencyEvidence]
      .sort((a,b)=>a.name<b.name?-1:a.name>b.name?1:0)}),
    /unsupported strict raw certificate expression|unsupported universe|exact standard Nat addition/,
    'id cannot use an ill-typed HAdd application to smuggle a mismatched certificate type')

  const wrongTypeArgument=structuredClone(identityValue)
  wrongTypeArgument.body.body.function.argument=bvar(0)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:wrongTypeArgument,
    dependencyEvidence:[idDeclaration]}),
    /proof binder as an atom/)
  const wrongUniverse=structuredClone(identityValue)
  wrongUniverse.body.body.function.function.levels=[{kind:'succ',of:{kind:'zero'}}]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:identityType,valueRaw:wrongUniverse,
    dependencyEvidence:[idDeclaration]}),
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
    bodyGoalText:'(((0::nat) = (0::nat)) \\<longrightarrow> True)',dataNames:[],propNames:[],natNames:[],listNames:[],arrayNames:[]})

  const variableType=forall('n',natType,natEq(bvar(0),bvar(0)))
  const variableValue=lam('n',natType,eqRefl(bvar(0)))
  const variableProof=reconstructStrictSourceCertificate({typeRaw:variableType,valueRaw:variableValue})
  assert.deepEqual(variableProof,{formula:'SCNatEq (SCNatVariable (0)) (SCNatVariable (0))',
    proof:'SCNatRefl (SCNatVariable (0))',
    goalText:'(\\<forall>x0::nat. (x0 = x0))',bodyGoalText:'(x0 = x0)',
    dataNames:['x0'],propNames:[],natNames:['x0'],listNames:[],arrayNames:[]})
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

test('certifies Bool equality reflexivity with separate Bool-value semantics',()=>{
  const trueType=eqAt(boolType,boolTrue,boolTrue)
  const trueValue=eqReflAt(boolType,boolTrue)
  const trueResult=reconstructStrictSourceCertificate({typeRaw:trueType,valueRaw:trueValue})
  assert.equal(trueResult.formula,'SCBoolEq (SCBoolLiteral True) (SCBoolLiteral True)')
  assert.equal(trueResult.proof,'SCBoolRefl (SCBoolLiteral True)')
  assert.equal(trueResult.goalText,'(True = True)')
  assert.doesNotMatch(trueResult.formula,/SCPropEqTrue|SCTrue/)

  const falseType=eqAt(boolType,boolFalse,boolFalse)
  const falseValue=eqReflAt(boolType,boolFalse)
  const falseResult=reconstructStrictSourceCertificate({typeRaw:falseType,valueRaw:falseValue})
  assert.equal(falseResult.formula,'SCBoolEq (SCBoolLiteral False) (SCBoolLiteral False)')
  assert.equal(falseResult.proof,'SCBoolRefl (SCBoolLiteral False)')
  assert.equal(falseResult.goalText,'(False = False)')
  const boolLemma='lbool',boolChecker='strict_cert_checked_lbool',boolName='StrictBool.false_refl',boolLine=23
  const boolProofTermMarker=`(* PROOF_TERM_ACCEPT ${JSON.stringify(boolName)} ${boolLemma} line ${boolLine} *)`
  const boolMarker=`(* SOURCE_TERM_CERTIFICATE_ACCEPT ${JSON.stringify(boolName)} line ${boolLine} lemma ${boolLemma} checker ${boolChecker} expr-schema strict-raw-expr-v1 type-raw-json ${JSON.stringify(JSON.stringify(falseType))} value-raw-json ${JSON.stringify(JSON.stringify(falseValue))} dependency-env-raw-json ${JSON.stringify('[]')} formula ${JSON.stringify(falseResult.formula)} proof ${JSON.stringify(falseResult.proof)} *)`
  const boolValid=`strict_cert_valid_${boolLemma}`
  const boolUnfolded=`  note ${boolValid} = ${boolValid}[unfolded strict_cert_holds.simps strict_cert_nat_value.simps strict_cert_bool_value.simps nth_Cons_Suc nth_Cons_0]`
  const boolBlock=`lemma ${boolLemma}: "${falseResult.goalText}"\n${boolProofTermMarker}\n${boolMarker}\nproof -\n\n`+
    `  have ${boolValid}: "strict_cert_holds (\\<lambda>i. nth [] i) [] [] [] [] (${falseResult.formula})"\n`+
    `    by (rule strict_cert_sound[OF ${boolChecker}])\n${boolUnfolded}\n`+
    `  show "${falseResult.goalText}" using ${boolValid} .\nqed\n`+
    `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${boolLemma} ${boolChecker}}) then () else error "oracle dependency: ${boolLemma}"\\<close>`
  assert.doesNotThrow(()=>assertStrictSourceCertificateBlock({block:boolBlock,name:boolName,line:boolLine,
    lemma:boolLemma,checker:boolChecker,marker:boolMarker,proofTermMarker:boolProofTermMarker,
    typeRawJson:JSON.stringify(falseType),valueRawJson:JSON.stringify(falseValue),dependencyEnvRawJson:'[]',
    formula:falseResult.formula,proof:falseResult.proof}))
  assert.throws(()=>assertStrictSourceCertificateBlock({block:boolBlock.replace(' strict_cert_bool_value.simps',''),
    name:boolName,line:boolLine,lemma:boolLemma,checker:boolChecker,marker:boolMarker,proofTermMarker:boolProofTermMarker,
    typeRawJson:JSON.stringify(falseType),valueRawJson:JSON.stringify(falseValue),dependencyEnvRawJson:'[]',
    formula:falseResult.formula,proof:falseResult.proof}),/source theorem block differs/)

  const variableType=forall('b',boolType,eqAt(boolType,bvar(0),bvar(0)))
  const variableValue=lam('b',boolType,eqReflAt(boolType,bvar(0)))
  const variableResult=reconstructStrictSourceCertificate({typeRaw:variableType,valueRaw:variableValue})
  assert.equal(variableResult.formula,'SCBoolEq (SCBoolVariable (0)) (SCBoolVariable (0))')
  assert.equal(variableResult.proof,'SCBoolRefl (SCBoolVariable (0))')
  assert.equal(variableResult.goalText,'(\\<forall>x0::bool. (x0 = x0))')
  assert.deepEqual(variableResult.boolNames,['x0'])

  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:eqAt(boolType,boolTrue,boolTrue,[{kind:'zero'}]),
    valueRaw:trueValue}),/unsupported exact universe or application shape/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:eqAt(boolType,boolTrue,boolTrue),
    valueRaw:eqReflAt(boolType,boolFalse)}),/exact declaration conclusion type/)
  const unsupportedType=eqAt(boolType,app(constExpr('Bool.not'),boolTrue),app(constExpr('Bool.not'),boolTrue))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:unsupportedType,
    valueRaw:eqReflAt(boolType,app(constExpr('Bool.not'),boolTrue))}),/exact variable\/true\/false fragment/)
  const unsupportedUniverse=eqReflAt(boolType,boolTrue)
  unsupportedUniverse.function.function.levels=[{kind:'zero'}]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:trueType,valueRaw:unsupportedUniverse}),
    /Eq\.refl has an unsupported exact universe/)
  const tampered={...trueResult,proof:'SCBoolRefl (SCBoolLiteral False)'}
  assert.throws(()=>assertStrictSourceCertificate({typeRawJson:JSON.stringify(trueType),
    valueRawJson:JSON.stringify(trueValue),formula:tampered.formula,proof:tampered.proof}),/does not match/)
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
    dependencyEvidence:[rflEnvironment]}),/Bool term node/)
})

test('certifies exact raw String literal reflexivity with a dedicated HOL datatype',()=>{
  const strings=[
    '', 'hi', '"hello"', '"hello" said the world', '"', String.raw`\n`, '\\', '#',
    "need two #'s in \"# to close", "foo #\"# bar", 'abc', 'aé𝄞z', 'hello', ' ', '\n', 'é𝄞'
  ]
  const eqReflString=value=>apps(
    {kind:'const',name:'Eq.refl',levels:[{kind:'succ',of:{kind:'zero'}}]},stringType,stringLit(value))
  const rflEvidence=equalityDeclarationEvidence.find(item=>item.name==='rfl')
  for(const value of strings){
    const literal=stringLit(value),type=stringEq(literal,literal),proof=eqReflString(value)
    const result=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:proof})
    const scalars=[...value].map(character=>character.codePointAt(0))
    const term=`SCStringLiteral [${scalars.join(', ')}]`
    assert.equal(result.formula,`SCStringEq (${term}) (${term})`)
    assert.equal(result.proof,`SCStringRefl (${term})`)
    assert.equal(result.goalText,`(${term} = ${term})`)
    assert.equal(result.bodyGoalText,`(${term} = ${term})`)
    assert.deepEqual(result.listNames,[],'String literals must not be introduced as List Nat binders')
    assertStrictSourceCertificate({typeRawJson:JSON.stringify(type),valueRawJson:JSON.stringify(proof),
      formula:result.formula,proof:result.proof})
  }
  const value='raw " # \\ newline\n 𝄞'
  const rfl=apps({kind:'const',name:'rfl',levels:[{kind:'succ',of:{kind:'zero'}}]},stringType,stringLit(value))
  const type=stringEq(stringLit(value),stringLit(value))
  const result=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:rfl,dependencyEvidence:[rflEvidence]})
  assert.match(result.proof,/^SCStringRefl /)
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(type),valueRawJson:JSON.stringify(rfl),
    dependencyEnvRawJson:JSON.stringify([rflEvidence]),formula:result.formula,proof:result.proof})

  const changedType=structuredClone(type)
  let changedHead=changedType
  while(changedHead?.kind==='app'){
    if(changedHead.argument?.kind==='lit'&&changedHead.argument.literalKind==='string'){
      changedHead.argument.value='tampered'
      break
    }
    changedHead=changedHead.function
  }
  assert.throws(()=>assertStrictSourceCertificate({typeRawJson:JSON.stringify(changedType),
    valueRawJson:JSON.stringify(rfl),dependencyEnvRawJson:JSON.stringify([rflEvidence]),
    formula:result.formula,proof:result.proof}),/source proof term does not have the exact declaration conclusion type/)
  const nonLiteral=apps({kind:'const',name:'Eq.refl',levels:[{kind:'succ',of:{kind:'zero'}}]},
    stringType,{kind:'bvar',index:'0'})
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:nonLiteral}),
    /String certificate term is not an exact raw Lean string literal/)
  const badScalar=stringEq(stringLit('\ud800'),stringLit('\ud800'))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:badScalar,valueRaw:eqReflString('\ud800')}),
    /non-scalar Unicode value/)
})

test('reconstructs Nat Eq.symm and Eq.trans only from exact premise endpoints',()=>{
  const a=bvar(2),b=bvar(1),h=bvar(0)
  const symmType=forall('a',natType,forall('b',natType,
    forall('h',natEq(bvar(1),bvar(0)),natEq(bvar(1),bvar(2)))))
  const symmValue=lam('a',natType,lam('b',natType,
    lam('h',natEq(bvar(1),bvar(0)),eqSymm(a,b,h))))
  const symmEvidence=[equalityDeclarationEvidence.find(item=>item.name==='Eq.symm'),
    equalityDeclarationEvidence.find(item=>item.name==='rfl')]
  const symm=reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:symmValue,dependencyEvidence:symmEvidence})
  assert.equal(symm.formula,
    'SCImp (SCNatEq (SCNatVariable (0)) (SCNatVariable ((Suc 0)))) (SCNatEq (SCNatVariable ((Suc 0))) (SCNatVariable (0)))')
  assert.equal(symm.proof,'SCLam (SCNatSymm (SCNatVariable (0)) (SCNatVariable ((Suc 0))) (SCHyp 0))')
  assert.equal(symm.bodyGoalText,'((x0 = x1) \\<longrightarrow> (x1 = x0))')

  const transType=forall('a',natType,forall('b',natType,forall('c',natType,
    forall('hab',natEq(bvar(2),bvar(1)),
      forall('hbc',natEq(bvar(2),bvar(1)),natEq(bvar(4),bvar(2)))))))
  const transValue=lam('a',natType,lam('b',natType,lam('c',natType,
    lam('hab',natEq(bvar(2),bvar(1)),lam('hbc',natEq(bvar(2),bvar(1)),
      eqTrans(bvar(4),bvar(3),bvar(2),bvar(1),bvar(0)))))))
  const transEvidence=[equalityDeclarationEvidence.find(item=>item.name==='Eq.trans')]
  const trans=reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:transValue,dependencyEvidence:transEvidence})
  assert.equal(trans.formula,
    'SCImp (SCNatEq (SCNatVariable (0)) (SCNatVariable ((Suc 0)))) (SCImp (SCNatEq (SCNatVariable ((Suc 0))) (SCNatVariable ((Suc (Suc 0))))) (SCNatEq (SCNatVariable (0)) (SCNatVariable ((Suc (Suc 0))))))')
  assert.equal(trans.proof,
    'SCLam (SCLam (SCNatTrans (SCNatVariable (0)) (SCNatVariable ((Suc 0))) (SCNatVariable ((Suc (Suc 0)))) (SCHyp (Suc 0)) (SCHyp 0)))')
  assert.equal(trans.bodyGoalText,'((x0 = x1) \\<longrightarrow> ((x1 = x2) \\<longrightarrow> (x0 = x2)))')
  const publicSymm={...structuredClone(symmEvidence[0]),kind:'axiom'}
  delete publicSymm.value
  const publicTrans={...structuredClone(transEvidence[0]),kind:'axiom'}
  delete publicTrans.value
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:symmValue,
    dependencyEvidence:[publicSymm]}),/exact exported declaration type\/body evidence/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:transValue,
    dependencyEvidence:[publicTrans]}),/exact exported declaration type\/body evidence/)
  const recoverPreludeDeclaration=declaration=>({
    ...structuredClone(declaration),kind:'recovered',sourceKind:declaration.kind,
    sourceDeclarationGroup:declaration.kind==='definition'?[]:[declaration.name],publicKind:'axiom',
    publicLevelParams:structuredClone(declaration.levelParams),publicType:structuredClone(declaration.type),
    visibleOrigin:'Init.Prelude',sourceOrigin:'Init.Prelude',visibleModuleIndex:0,sourceModuleIndex:0,
    sourceImportMode:'OLeanLevel.private',sourceVersion:'leanprover/lean4:v4.37.1',
  })
  const recoveredSymm=recoverPreludeDeclaration(symmEvidence[0])
  const recoveredRfl=recoverPreludeDeclaration(symmEvidence[1])
  const recoveredTrans=recoverPreludeDeclaration(transEvidence[0])
  assert.equal(reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:symmValue,
    dependencyEvidence:[recoveredSymm,recoveredRfl]}).proof,symm.proof)
  assert.equal(reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:transValue,
    dependencyEvidence:[recoveredTrans]}).proof,trans.proof)
  for(const field of ['sourceOrigin','visibleOrigin','sourceVersion','sourceModuleIndex','publicType','sourceDeclarationGroup','value']){
    const changed=structuredClone(recoveredTrans)
    if(field==='sourceOrigin')changed[field]='SurveyInput'
    else if(field==='visibleOrigin')changed[field]='ReplayInput'
    else if(field==='sourceVersion')changed[field]='leanprover/lean4:untrusted'
    else if(field==='sourceModuleIndex')changed[field]=1
    else if(field==='publicType')changed[field]=constExpr('True')
    else if(field==='sourceDeclarationGroup')changed[field]=['untrusted.assumption']
    else changed[field].body.body.body.body.body.argument=constExpr('Eq.refl')
    assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:transValue,
      dependencyEvidence:[changed]}),/exact exported declaration type\/body evidence/)
  }
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:symmValue}),
    /Eq\.symm requires exact exported declaration type\/body evidence/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:symmValue,
    dependencyEvidence:[symmEvidence[0]]}),/missing transitive declaration rfl/)
  const changedSymm=structuredClone(symmEvidence[0])
  changedSymm.value.body.body.body.body.argument=constExpr('True.intro')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:symmValue,
    dependencyEvidence:[changedSymm,symmEvidence[1]]}),/exact exported declaration type\/body evidence/)
  const changedSymmType=structuredClone(symmEvidence[0])
  changedSymmType.type.body.body.body.body=constExpr('True')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:symmValue,
    dependencyEvidence:[changedSymmType,symmEvidence[1]]}),/exact exported declaration type\/body evidence/)
  const changedTrans=structuredClone(transEvidence[0])
  changedTrans.value.body.body.body.body.body.argument=constExpr('Eq.refl')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:transValue,
    dependencyEvidence:[changedTrans]}),/exact exported declaration type\/body evidence/)
  const changedTransType=structuredClone(transEvidence[0])
  changedTransType.type.body.body.body.body.body=constExpr('True')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:transValue,
    dependencyEvidence:[changedTransType]}),/exact exported declaration type\/body evidence/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:transValue,
    dependencyEvidence:[...transEvidence,equalityDeclarationEvidence.find(item=>item.name==='rfl')]}),
    /dependency evidence must exactly match used source constants/)
})

test('rejects swapped Eq.symm endpoints, wrong Eq.trans middle terms, and exactness mutations',()=>{
  const symmEvidence=[equalityDeclarationEvidence.find(item=>item.name==='Eq.symm'),
    equalityDeclarationEvidence.find(item=>item.name==='rfl')]
  const transEvidence=[equalityDeclarationEvidence.find(item=>item.name==='Eq.trans')]
  const a=bvar(2),b=bvar(1),h=bvar(0)
  const symmType=forall('a',natType,forall('b',natType,
    forall('h',natEq(bvar(1),bvar(0)),natEq(bvar(1),bvar(2)))))
  const symmValue=lam('a',natType,lam('b',natType,
    lam('h',natEq(bvar(1),bvar(0)),eqSymm(a,b,h))))
  const wrongSymmTarget=structuredClone(symmType)
  wrongSymmTarget.body.body.body=natEq(bvar(2),bvar(1))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongSymmTarget,valueRaw:symmValue,
    dependencyEvidence:symmEvidence}),
    /premise does not match|exact declaration conclusion type/)
  const wrongSymmPremise=structuredClone(symmValue)
  wrongSymmPremise.body.body.body=eqSymm(a,natSucc(b),h)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:wrongSymmPremise,
    dependencyEvidence:symmEvidence}),
    /premise does not match its exact Nat endpoints/)
  const wrongSymmLevel=structuredClone(symmValue)
  wrongSymmLevel.body.body.body.function.function.function.function.levels=[{kind:'zero'}]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:symmType,valueRaw:wrongSymmLevel,
    dependencyEvidence:symmEvidence}),
    /Eq\.symm has an unsupported exact universe/)

  const transType=forall('a',natType,forall('b',natType,forall('c',natType,
    forall('hab',natEq(bvar(2),bvar(1)),
      forall('hbc',natEq(bvar(2),bvar(1)),natEq(bvar(4),bvar(2)))))))
  const transValue=lam('a',natType,lam('b',natType,lam('c',natType,
    lam('hab',natEq(bvar(2),bvar(1)),lam('hbc',natEq(bvar(2),bvar(1)),
      eqTrans(bvar(4),bvar(3),bvar(2),bvar(1),bvar(0)))))))
  const wrongMiddle=structuredClone(transValue)
  wrongMiddle.body.body.body.body.body=eqTrans(bvar(4),bvar(4),bvar(2),bvar(1),bvar(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:wrongMiddle,
    dependencyEvidence:transEvidence}),
    /first premise does not match its exact Nat endpoints and middle term/)
  const wrongLastEndpoint=structuredClone(transValue)
  wrongLastEndpoint.body.body.body.body.body=eqTrans(bvar(4),bvar(3),natSucc(bvar(2)),bvar(1),bvar(0))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:wrongLastEndpoint,
    dependencyEvidence:transEvidence}),
    /second premise does not match its exact Nat middle term and endpoint/)
  const wrongTransUniverse=structuredClone(transValue)
  wrongTransUniverse.body.body.body.body.body.function.function.function.function.function.function.levels=[{kind:'zero'}]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:transType,valueRaw:wrongTransUniverse,
    dependencyEvidence:transEvidence}),
    /Eq\.trans has an unsupported exact universe/)
})

test('reconstructs of_eq_true (eq_self n) only with exact transitive declaration bodies',()=>{
  assertStrictSourceCertificate(ofEqTrueShardCertificate)
  const zero={kind:'zero'},succZero={kind:'succ',of:zero}
  const c=(name,levels=[])=>({kind:'const',name,levels})
  const app3=(head,a,b,d)=>apps(head,a,b,d)
  const numeral=canonicalOfNat(1)
  const natEqOne=natEq(numeral,numeral)
  const value=apps(c('of_eq_true'),natEqOne,
    apps(c('eq_self',[succZero]),natType,numeral))
  const bvar0=bvar(0),bvar1=bvar(1),bvar2=bvar(2)
  const sort0={kind:'sort',level:zero}
  const rflLevel={kind:'param',name:'u'}
  const rflType=forall('α',{kind:'sort',level:rflLevel},
    forall('a',bvar0,app3(c('Eq',[rflLevel]),bvar1,bvar0,bvar0),'implicit'),'implicit')
  const rflValue=lam('α',{kind:'sort',level:rflLevel},
    lam('a',bvar0,apps(c('Eq.refl',[rflLevel]),bvar1,bvar0),'implicit'),'implicit')
  const rfl={name:'rfl',kind:'definition',levelParams:['u'],type:rflType,value:rflValue}
  const trivial={name:'trivial',kind:'theorem',levelParams:[],type:c('True'),value:c('True.intro')}
  const propextType=forall('a',sort0,forall('b',sort0,
    forall('h',apps(c('Iff'),bvar1,bvar0),
      app3(c('Eq',[succZero]),sort0,bvar2,bvar1),'default'),'implicit'),'implicit')
  const propext={name:'propext',kind:'axiom',levelParams:[],type:propextType}
  const eqTrueType=forall('p',sort0,forall('h',bvar0,
    apps(c('Eq',[succZero]),sort0,bvar1,c('True')),'default'),'implicit')
  const eqTrueValue=lam('p',sort0,lam('h',bvar0,
    app3(c('propext'),bvar1,c('True'),
      apps(c('Iff.intro'),bvar1,c('True'),lam('x',bvar1,c('trivial')),lam('x',c('True'),bvar1))),'default'),'implicit')
  const eqTrue={name:'eq_true',kind:'theorem',levelParams:[],type:eqTrueType,value:eqTrueValue}
  const eqSelfType=forall('α',{kind:'sort',level:{kind:'param',name:'u_1'}},
    forall('a',bvar0,app3(c('Eq',[succZero]),sort0,
      app3(c('Eq',[{kind:'param',name:'u_1'}]),bvar1,bvar0,bvar0),c('True')),'default'),'implicit')
  const eqSelfValue=lam('α',{kind:'sort',level:{kind:'param',name:'u_1'}},
    lam('a',bvar0,apps(c('eq_true'),
      app3(c('Eq',[{kind:'param',name:'u_1'}]),bvar1,bvar0,bvar0),
      apps(c('rfl',[{kind:'param',name:'u_1'}]),bvar1,bvar0)),'default'),'implicit')
  const eqSelf={name:'eq_self',kind:'theorem',levelParams:['u_1'],type:eqSelfType,value:eqSelfValue}
  const ofEqTrue=ofEqTrueDeclarationEvidence
  const eqSymmDecl=equalityDeclarationEvidence.find(entry=>entry.name==='Eq.symm')
  const deps=[eqSymmDecl,eqSelf,eqTrue,ofEqTrue,propext,rfl,trivial]
  const result=reconstructStrictSourceCertificate({typeRaw:natEqOne,valueRaw:value,dependencyEvidence:deps})
  assert.equal(result.proof,'SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatOfNat 1)))')
  const renamedEqTrue=structuredClone(eqTrue)
  renamedEqTrue.value.body.body.argument.argument.name='privateTrueIntroBinder'
  renamedEqTrue.value.body.body.argument.function.argument.name='privateReflexivityBinder'
  const renamedResult=reconstructStrictSourceCertificate({typeRaw:natEqOne,valueRaw:value,
    dependencyEvidence:[eqSymmDecl,eqSelf,renamedEqTrue,ofEqTrue,propext,rfl,trivial]})
  assert.equal(renamedResult.proof,result.proof,
    'alpha-renamed exported binders must preserve the same de Bruijn-bound declaration structure')
  for(const [name,lookupName,mutate] of [
    ['propext','propext',entry=>entry.type.body.body.body.domain={kind:'const',name:'False',levels:[]}],
    ['eq_true','eq_true',entry=>entry.value.body.body={kind:'const',name:'Classical.choice',levels:[]}],
    ['eq_self','eq_self',entry=>entry.value.body.body={kind:'const',name:'Classical.choice',levels:[]}],
    ['of_eq_true body','of_eq_true',entry=>entry.value.body.body={kind:'const',name:'Classical.choice',levels:[]}],
    ['of_eq_true type','of_eq_true',entry=>entry.type.body.body=bvar(0)]
  ]){
    const changed=structuredClone(deps)
    mutate(changed.find(entry=>entry.name===lookupName))
    assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:natEqOne,valueRaw:value,dependencyEvidence:changed}),
      /exact exported transitive declaration evidence/,
      `tampered ${name} evidence must fail closed`)
  }
  const symmDeclaration=equalityDeclarationEvidence.find(entry=>entry.name==='Eq.symm')
  const exactRfl=equalityDeclarationEvidence.find(entry=>entry.name==='rfl')
  const overlapTerm=natLit(1)
  const overlapEq=natEq(overlapTerm,overlapTerm)
  const overlapEqSelf=apps(c('of_eq_true'),overlapEq,
    apps(c('eq_self',[succZero]),natType,overlapTerm))
  const overlapAux={name:'StrictProofTermEquality._proof_3',kind:'theorem',levelParams:[],
    type:overlapEq,value:eqSymm(overlapTerm,overlapTerm,eqRefl(overlapTerm))}
  const overlapValue=apps(constExpr('And.intro'),overlapEq,overlapEq,
    constExpr(overlapAux.name),overlapEqSelf)
  const overlapType=and(overlapEq,overlapEq)
  const overlapDeps=[symmDeclaration,overlapAux,eqSelf,eqTrue,ofEqTrue,propext,exactRfl,trivial]
  const overlap=reconstructStrictSourceCertificate({typeRaw:overlapType,valueRaw:overlapValue,
    dependencyEvidence:overlapDeps})
  assert.equal(overlap.proof,
    'SCAndIntro (SCNatSymm (SCNatLiteral 1) (SCNatLiteral 1) (SCNatRefl (SCNatLiteral 1))) (SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatLiteral 1))))')
  assert.deepEqual(overlapDeps.map(entry=>entry.name),
    ['Eq.symm','StrictProofTermEquality._proof_3','eq_self','eq_true','of_eq_true','propext','rfl','trivial'],
    'nested auxiliary and equality families must retain the shared rfl declaration once in canonical order')
  const overlapMissingRfl=overlapDeps.filter(entry=>entry.name!=='rfl')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:overlapType,valueRaw:overlapValue,
    dependencyEvidence:overlapMissingRfl}),/rfl requires exact exported transitive declaration evidence/)
  const changedRfl=overlapDeps.map(entry=>entry.name==='rfl'?{...entry,value:constExpr('True.intro')}:entry)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:overlapType,valueRaw:overlapValue,
    dependencyEvidence:changedRfl}),/rfl requires exact exported transitive declaration evidence/)
})

test('normalizes only closed Nat addition through the exact exported standard definition chain',()=>{
  const zero={kind:'zero'},succZero={kind:'succ',of:zero}
  const inherited=JSON.parse(ofEqTrueShardCertificate.dependencyEnvRawJson)
  const dependencies=[...inherited,...natAddDependencyEvidence].sort((a,b)=>a.name<b.name?-1:a.name>b.name?1:0)
  const addNat=(left,right,instance=apps({kind:'const',name:'instHAdd',levels:[zero]},natType,constExpr('instAddNat')))=>apps({kind:'const',name:'HAdd.hAdd',levels:[zero,zero,zero]},
    natType,natType,natType,
    instance,left,right)
  const target=natEq(addNat(canonicalOfNat(2),canonicalOfNat(2)),canonicalOfNat(4))
  const value=apps(constExpr('of_eq_true'),target,
    apps({kind:'const',name:'eq_self',levels:[succZero]},natType,canonicalOfNat(4)))
  const result=reconstructStrictSourceCertificate({typeRaw:target,valueRaw:value,dependencyEvidence:dependencies})
  assert.equal(result.formula,'SCNatEq (SCNatOfNat 4) (SCNatOfNat 4)')
  assert.equal(result.proof,'SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatOfNat 4)))')
  assert.equal(result.normalization,true)
  assert.match(result.sourceBodyGoalText,/\(2::nat\).*\+.*\(2::nat\)/)
  assert.match(result.bodyGoalText,/\(4::nat\).*\(4::nat\)/)
  const typeRawJson=JSON.stringify(target),valueRawJson=JSON.stringify(value),dependencyEnvRawJson=JSON.stringify(dependencies)
  const lemma='l0',checker='strict_cert_checked_l0',name='StrictNatAdd.example',line=9
  const proofTermMarker=`(* PROOF_TERM_ACCEPT "${name}" ${lemma} line ${line} *)`
  const marker=`(* SOURCE_TERM_CERTIFICATE_ACCEPT "${name}" line ${line} lemma ${lemma} checker ${checker} *)`
  const validName='strict_cert_valid_l0',normalizationName='strict_cert_normalization_l0'
  const proofBlock=`proof -\n\n${result.normalizationProof.replaceAll('strict_cert_normalization',normalizationName)}`+
    `  have ${validName}: "strict_cert_holds (\\<lambda>i. nth [] i) [] [] [] [] (${result.formula})"\n`+
    `    by (rule strict_cert_sound[OF ${checker}])\n`+
    `  note ${validName} = ${validName}[unfolded strict_cert_holds.simps strict_cert_nat_value.simps strict_cert_bool_value.simps nth_Cons_Suc nth_Cons_0]\n`+
    `  show "${result.sourceBodyGoalText}" using ${validName} unfolding ${normalizationName} .\nqed`
  const block=`lemma ${lemma}: "${result.goalText}"\n${proofTermMarker}\n${marker}\n${proofBlock}\n`+
    `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${lemma} ${checker}}) then () else error "oracle dependency: ${lemma}"\\<close>`
  assertStrictSourceCertificateBlock({block,name,line,lemma,checker,marker,proofTermMarker,
    typeRawJson,valueRawJson,dependencyEnvRawJson,formula:result.formula,proof:result.proof})
  for(const [left,right,sum] of [[1,1,2],[1,2,3],[0,1,1]]){
    const edgeTarget=natEq(addNat(canonicalOfNat(left),canonicalOfNat(right)),canonicalOfNat(sum))
    const edgeValue=apps(constExpr('of_eq_true'),edgeTarget,
      apps({kind:'const',name:'eq_self',levels:[succZero]},natType,canonicalOfNat(sum)))
    const edgeResult=reconstructStrictSourceCertificate({typeRaw:edgeTarget,valueRaw:edgeValue,dependencyEvidence:dependencies})
    assert.equal(edgeResult.normalization,true,`${left}+${right} needs an exact normalization witness`)
    assert.equal(edgeResult.normalizationFacts.length,1)
    assert.match(edgeResult.normalizationFacts[0].rules,/One_nat_def/)
    assert.equal(edgeResult.formula,`SCNatEq (SCNatOfNat ${sum}) (SCNatOfNat ${sum})`)
    assert.match(edgeResult.sourceBodyGoalText,/\+/,`${left}+${right} must remain in the source proposition`)
  }
  const mixedTarget=forall('h23',natEq(addNat(canonicalOfNat(2),canonicalOfNat(3)),canonicalOfNat(5)),
    forall('h11',natEq(addNat(canonicalOfNat(1),canonicalOfNat(1)),canonicalOfNat(2)),constExpr('True')))
  const mixedValue=lam('h23',natEq(addNat(canonicalOfNat(2),canonicalOfNat(3)),canonicalOfNat(5)),
    lam('h11',natEq(addNat(canonicalOfNat(1),canonicalOfNat(1)),canonicalOfNat(2)),constExpr('True.intro')))
  const mixedDependencies=[...natAddDependencyEvidence].sort((a,b)=>a.name<b.name?-1:a.name>b.name?1:0)
  const mixedResult=reconstructStrictSourceCertificate({typeRaw:mixedTarget,valueRaw:mixedValue,dependencyEvidence:mixedDependencies})
  assert.deepEqual(mixedResult.normalizationFacts.map(fact=>fact.rules),[
    'One_nat_def numeral_2_eq_2 numeral_3_eq_3 add_Suc_right add_0_right add_0',
    'numeral_plus_numeral add_num_simps'
  ])
  assert.match(mixedResult.normalizationProof,/strict_cert_normalization_add_0/)
  assert.match(mixedResult.normalizationProof,/strict_cert_normalization_add_1/)
  const nestedTarget=natEq(addNat(addNat(canonicalOfNat(2),canonicalOfNat(3)),canonicalOfNat(4)),canonicalOfNat(9))
  const nestedValue=apps(constExpr('of_eq_true'),nestedTarget,
    apps({kind:'const',name:'eq_self',levels:[succZero]},natType,canonicalOfNat(9)))
  const nestedResult=reconstructStrictSourceCertificate({typeRaw:nestedTarget,valueRaw:nestedValue,dependencyEvidence:dependencies})
  assert.equal(nestedResult.normalizationFacts.length,2,'nested addition must retain each exact closed operation')
  assert.ok(nestedResult.normalizationFacts[0].source.includes('(4::nat)')&&
      nestedResult.normalizationFacts[1].source.includes('(2::nat)')&&
      !nestedResult.normalizationFacts[1].source.includes('(4::nat)'),
    'outer addition witness must be ordered before its nested operand witness')
  assert.match(nestedResult.normalizationProof,/by \(simp only: strict_cert_normalization_add_0; simp only: strict_cert_normalization_add_1; rule refl\)/,
    'nested addition rewrites must apply from the outer operation inward')
  const deepNestedTarget=natEq(
    addNat(addNat(addNat(canonicalOfNat(0),canonicalOfNat(1)),canonicalOfNat(2)),canonicalOfNat(3)),
    canonicalOfNat(6))
  const deepNestedValue=apps(constExpr('of_eq_true'),deepNestedTarget,
    apps({kind:'const',name:'eq_self',levels:[succZero]},natType,canonicalOfNat(6)))
  const deepNestedResult=reconstructStrictSourceCertificate({typeRaw:deepNestedTarget,
    valueRaw:deepNestedValue,dependencyEvidence:dependencies})
  assert.deepEqual(deepNestedResult.normalizationFacts.map(fact=>fact.source),[
    '(((((0::nat) + (1::nat)) + (2::nat)) + (3::nat)) = (6::nat))',
    '((((0::nat) + (1::nat)) + (2::nat)) = (3::nat))',
    '(((0::nat) + (1::nat)) = (1::nat))'
  ],'nested addition witnesses must retain exact operand trees in outer-to-inner order')
  assert.match(deepNestedResult.normalizationProof,
    /by \(simp only: strict_cert_normalization_add_0; simp only: strict_cert_normalization_add_1; simp only: strict_cert_normalization_add_2; rule refl\)/,
    'deep nested addition rewrites must apply from the outer operation inward')
  assert.throws(()=>assertStrictSourceCertificateBlock({block:block.replace(`unfolding ${normalizationName}`,''),
    name,line,lemma,checker,marker,proofTermMarker,typeRawJson,valueRawJson,dependencyEnvRawJson,
    formula:result.formula,proof:result.proof}),/differs/)
  for(const [label,mutate] of [
    ['operator instance',entries=>entries.find(e=>e.name==='instAddNat').value=constExpr('Nat.sub')],
    ['operator instance type',entries=>entries.find(e=>e.name==='instAddNat').type=constExpr('Nat')],
    ['Nat.add definition',entries=>entries.find(e=>e.name==='Nat.add').value.body.body.function=constExpr('Other.add')],
    ['Nat.add signature',entries=>entries.find(e=>e.name==='Nat.add').type=constExpr('Nat')],
    ['recursive source helper body',entries=>entries.find(e=>e.name==='Nat.add._f').value.body=constExpr('Classical.choice')],
    ['recursive source helper substitution',entries=>entries.find(e=>e.name==='Nat.add._f').value.body=constExpr('Nat.add.match_1')],
    ['recursive source helper type',entries=>entries.find(e=>e.name==='Nat.add._f').type=constExpr('Nat')],
    ['recursive match helper body',entries=>entries.find(e=>e.name==='Nat.add.match_1').value.body=constExpr('Nat.zero')],
    ['recursive match helper type',entries=>entries.find(e=>e.name==='Nat.add.match_1').type=constExpr('Nat')]
  ]){
    const changed=structuredClone(dependencies)
    mutate(changed)
    assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:target,valueRaw:value,dependencyEvidence:changed}),
      /Nat addition|dependency declaration/,`${label} mutation must be rejected`)
  }
  const customInstance=natEq(addNat(canonicalOfNat(2),canonicalOfNat(2),
    apps({kind:'const',name:'instHAdd',levels:[zero]},natType,constExpr('otherAddNat'))),canonicalOfNat(4))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:customInstance,valueRaw:value,dependencyEvidence:dependencies}),
    /does not use the exact standard instAddNat instance/)
  const openTarget=natEq(addNat(bvar(0),canonicalOfNat(0)),bvar(0))
  const openValue=lam('x',natType,apps(constExpr('of_eq_true'),openTarget,
    apps({kind:'const',name:'eq_self',levels:[succZero]},natType,bvar(0))))
  const openType=forall('x',natType,openTarget)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:openType,valueRaw:openValue,
    dependencyEvidence:dependencies}),/closed canonical numerals/)
})

test('certifies only exact Nat.succ congrArg with typed x+1 source conversions',()=>{
  const zero={kind:'zero'},succZero={kind:'succ',of:zero}
  const addNat=(left,right,instance=apps({kind:'const',name:'instHAdd',levels:[zero]},natType,constExpr('instAddNat')))=>
    apps({kind:'const',name:'HAdd.hAdd',levels:[zero,zero,zero]},natType,natType,natType,instance,left,right)
  const premise=natEq(bvar(1),bvar(0))
  const target=natEq(addNat(bvar(2),canonicalOfNat(1)),addNat(bvar(1),canonicalOfNat(1)))
  const type=forall('x',natType,forall('y',natType,forall('h',premise,target)))
  const congrArg=apps({kind:'const',name:'congrArg',levels:[succZero,succZero]},
    natType,natType,bvar(2),bvar(1),constExpr('Nat.succ'),bvar(0))
  const value=lam('x',natType,lam('y',natType,lam('h',premise,
    apps({kind:'const',name:'id',levels:[zero]},target,congrArg))))
  const result=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,
    dependencyEvidence:openTermSuccCongrArgEvidence})
  assert.equal(result.formula,
    'SCImp (SCNatEq (SCNatVariable \(0\)) (SCNatVariable ((Suc 0)))) (SCNatEq (SCNatSuccessor (SCNatVariable \(0\))) (SCNatSuccessor (SCNatVariable ((Suc 0)))))')
  assert.equal(result.proof,'SCLam (SCId (SCNatSuccCongr (SCHyp 0)))')
  assert.equal(result.normalization,true)
  assert.equal(result.normalizationFacts.length,2)
  assert.ok(result.normalizationFacts.every(fact=>fact.rules==='One_nat_def add_Suc_right add_0_right'))
  assert.match(result.normalizationProof,/strict_cert_normalization_add_0/)
  assert.match(result.normalizationProof,/strict_cert_normalization_add_1/)
  assert.match(result.sourceBodyGoalText,/\(1::nat\)/)
  assert.match(result.sourceBodyGoalText,/\+/)
  assert.match(result.bodyGoalText,/\(Suc x0\)/)
  assert.doesNotMatch(result.bodyGoalText,/\(1::nat\).*\+/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,
    dependencyEvidence:openTermSuccCongrArgEvidence.filter(entry=>entry.name!=='congrArg')}),
  /congrArg requires exact exported declaration type\/body evidence/)
  const changedEvidence=structuredClone(openTermSuccCongrArgEvidence)
  changedEvidence.find(entry=>entry.name==='congrArg').type=constExpr('True')
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,dependencyEvidence:changedEvidence}),
    /congrArg requires exact exported declaration type\/body evidence/)
  const wrongFunction=structuredClone(value)
  const fake=apps({kind:'const',name:'congrArg',levels:[succZero,succZero]},
    natType,natType,bvar(2),bvar(1),constExpr('Nat.zero'),bvar(0))
  wrongFunction.body.body.body=apps({kind:'const',name:'id',levels:[zero]},target,fake)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:type,valueRaw:wrongFunction,
    dependencyEvidence:openTermSuccCongrArgEvidence}),/exact Nat.succ/)
  const wrongOne=structuredClone(type)
  wrongOne.body.body.body=natEq(addNat(bvar(2),canonicalOfNat(2)),addNat(bvar(1),canonicalOfNat(1)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongOne,valueRaw:value,
    dependencyEvidence:openTermSuccCongrArgEvidence}),/Nat addition operands must be closed canonical numerals/)
  const wrongInstance=structuredClone(type)
  wrongInstance.body.body.body=natEq(
    addNat(bvar(2),canonicalOfNat(1),apps({kind:'const',name:'instHAdd',levels:[zero]},natType,constExpr('forgedAdd'))),
    addNat(bvar(1),canonicalOfNat(1)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongInstance,valueRaw:value,
    dependencyEvidence:openTermSuccCongrArgEvidence}),/exact standard instAddNat instance/)
})

test('preserves closed Nat addition in proof-binder premises with an exact whole-goal witness',()=>{
  const zero={kind:'zero'}
  const addNat=(left,right)=>apps({kind:'const',name:'HAdd.hAdd',levels:[zero,zero,zero]},
    natType,natType,natType,
    apps({kind:'const',name:'instHAdd',levels:[zero]},natType,constExpr('instAddNat')),left,right)
  const premise=natEq(addNat(canonicalOfNat(2),canonicalOfNat(3)),canonicalOfNat(5))
  const type=forall('h',premise,constExpr('True'))
  const value=lam('h',premise,constExpr('True.intro'))
  const result=reconstructStrictSourceCertificate({typeRaw:type,valueRaw:value,
    dependencyEvidence:[...natAddDependencyEvidence].sort((left,right)=>left.name<right.name?-1:left.name>right.name?1:0)})
  assert.equal(result.formula,'SCImp (SCNatEq (SCNatOfNat 5) (SCNatOfNat 5)) (SCTrue)')
  assert.equal(result.normalization,true)
  assert.equal(result.sourceBodyGoalText,result.goalText)
  assert.match(result.goalText,/\(2::nat\) \+ \(3::nat\)/)
  assert.match(result.goalText,/\\<longrightarrow> True/)
  assert.match(result.bodyGoalText,/\(5::nat\) = \(5::nat\)/)
  assert.doesNotMatch(result.bodyGoalText,/\(2::nat\) \+ \(3::nat\)/)

  const letPremise=letE('x',natType,canonicalOfNat(1),
    natEq(addNat(bvar(0),canonicalOfNat(1)),letE('y',natType,canonicalOfNat(2),bvar(0))))
  const letType=forall('h',letPremise,constExpr('True'))
  const letValue=lam('h',letPremise,constExpr('True.intro'))
  const letResult=reconstructStrictSourceCertificate({typeRaw:letType,valueRaw:letValue,
    dependencyEvidence:[...natAddDependencyEvidence].sort((left,right)=>left.name<right.name?-1:left.name>right.name?1:0)})
  assert.equal(letResult.formula,'SCImp (SCNatEq (SCNatOfNat 2) (SCNatOfNat 2)) (SCTrue)')
  assert.match(letResult.sourceBodyGoalText,/let x0 = \(\(1::nat\) :: nat\) in/)
  assert.match(letResult.sourceBodyGoalText,/x0 \+ \(1::nat\)/)
  assert.equal(letResult.normalization,true)

  const nestedLets=letE('a',natType,canonicalOfNat(2),natEq(
    letE('x',natType,bvar(0),bvar(0)),
    letE('y',natType,addNat(bvar(0),canonicalOfNat(0)),bvar(0))))
  const nestedLetResult=reconstructStrictSourceCertificate({typeRaw:nestedLets,
    valueRaw:eqRefl(canonicalOfNat(2)),
    dependencyEvidence:[...natAddDependencyEvidence].sort((left,right)=>left.name<right.name?-1:left.name>right.name?1:0)})
  assert.equal(nestedLetResult.goalText,nestedLetResult.sourceBodyGoalText)
  assert.equal(nestedLetResult.sourceBodyGoalText,
    '(let x0 = ((2::nat) :: nat) in ((let x1 = (x0 :: nat) in x1) = (let x1 = ((x0 + (0::nat)) :: nat) in x1)))')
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
    dependencyEvidence:[argumentInner,argumentOuter]})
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

test('matches the full-survey And.intro auxiliary closure without accepting forged primitive evidence',()=>{
  const helperName='SurveyExample5._proof_1'
  const helperType=forall('a',sortProp,forall('b',sortProp,
    forall('ha',bvar(1),forall('hb',bvar(1),and(bvar(3),bvar(2))))))
  const helperValue=lam('a',sortProp,lam('b',sortProp,
    lam('ha',bvar(1),lam('hb',bvar(1),apps(constExpr('And.intro'),bvar(3),bvar(2),bvar(1),bvar(0))))))
  const sourceType=helperType
  const sourceValue=lam('a',sortProp,lam('b',sortProp,
    lam('ha',bvar(1),lam('hb',bvar(1),apps(constExpr(helperName),bvar(3),bvar(2),bvar(1),bvar(0))))))
  const helper={name:helperName,kind:'theorem',levelParams:[],type:helperType,value:helperValue}
  const result=reconstructStrictSourceCertificate({typeRaw:sourceType,valueRaw:sourceValue,
    dependencyEvidence:[helper]})
  assert.equal(result.proof,'SCLam (SCLam (SCAndIntro (SCHyp (Suc 0)) (SCHyp 0)))')
  assert.match(result.formula,/SCAnd \(SCAtom 0\) \(SCAtom \(Suc 0\)\)/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:sourceType,valueRaw:sourceValue,
    dependencyEvidence:[helper,{name:'And.intro',kind:'theorem',levelParams:[],
      type:constExpr('True'),value:constExpr('True.intro')}]}),/exactly match used source constants/)
  const changedBody={...helper,value:lam('a',sortProp,lam('b',sortProp,
    lam('ha',bvar(1),lam('hb',bvar(1),apps(constExpr('Or.intro'),bvar(3),bvar(2),bvar(1),bvar(0))))))}
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:sourceType,valueRaw:sourceValue,
    dependencyEvidence:[changedBody]}),/outside the exact implication\/conjunction fragment|unsupported/)
})

test('carries auxiliary cycle detection through Eq.symm and Eq.trans premises',()=>{
  const one=natLit(1),same=natEq(one,one)
  const symmName='StrictProofTermEquality._proof_12'
  const symmAux={name:symmName,kind:'theorem',levelParams:[],type:same,
    value:eqSymm(one,one,constExpr(symmName))}
  const symmEvidence=[symmAux,equalityDeclarationEvidence.find(item=>item.name==='Eq.symm'),
    equalityDeclarationEvidence.find(item=>item.name==='rfl')]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:same,valueRaw:constExpr(symmName),
    dependencyEvidence:symmEvidence}),/dependency cycle/)

  const transName='StrictProofTermEquality._proof_13'
  const transAux={name:transName,kind:'theorem',levelParams:[],type:same,
    value:eqTrans(one,one,one,constExpr(transName),eqRefl(one))}
  const transEvidence=[transAux,equalityDeclarationEvidence.find(item=>item.name==='Eq.trans'),
    equalityDeclarationEvidence.find(item=>item.name==='rfl')]
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:same,valueRaw:constExpr(transName),
    dependencyEvidence:transEvidence}),/dependency cycle/)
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
    /Bool term node/)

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

test('accepts only closed numeral defeq across the exact of_eq_true eq_self wrapper',()=>{
  const zero={kind:'zero'},succZero={kind:'succ',of:zero}
  const sourceType=natEq(canonicalOfNat(0),constExpr('Nat.zero'))
  const wrappedType=natEq(natLit(0),natLit(0))
  const value=apps(constExpr('of_eq_true'),wrappedType,
    apps({kind:'const',name:'eq_self',levels:[succZero]},natType,natLit(0)))
  const dependencyEvidence=JSON.parse(ofEqTrueShardCertificate.dependencyEnvRawJson)
  const result=reconstructStrictSourceCertificate({typeRaw:sourceType,valueRaw:value,dependencyEvidence})
  assert.equal(result.formula,'SCNatEq (SCNatOfNat 0) (SCNatZero)')
  assert.equal(result.proof,'SCOfEqTrue (SCEqSelf (SCNatRefl (SCNatLiteral 0)))')

  const wrongTarget=natEq(natLit(1),natLit(1))
  const wrongValue=apps(constExpr('of_eq_true'),wrongTarget,
    apps({kind:'const',name:'eq_self',levels:[succZero]},natType,natLit(1)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:sourceType,valueRaw:wrongValue,dependencyEvidence}),
    /exact declaration conclusion type/)
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:sourceType,valueRaw:eqRefl(canonicalOfNat(0))}),
    /exact declaration conclusion type/)
})

test('certifies exact lets with capture avoiding substitution and rejects malformed let binders',()=>{
  const natLet=(name,value,body)=>letE(name,natType,natLit(value),body)
  const shadowed=natLet('x',9,natLet('x',2,natEq(bvar(0),bvar(0))))
  const shadowedProof=eqRefl(natLit(2))
  assert.equal(reconstructStrictSourceCertificate({typeRaw:shadowed,valueRaw:shadowedProof}).formula,
    'SCNatEq (SCNatLiteral 2) (SCNatLiteral 2)')

  const openLet=forall('n',natType,letE('x',natType,bvar(0),natEq(bvar(0),bvar(0))))
  const openLetProof=lam('n',natType,eqRefl(bvar(0)))
  assert.equal(reconstructStrictSourceCertificate({typeRaw:openLet,valueRaw:openLetProof}).formula,
    'SCNatEq (SCNatVariable (0)) (SCNatVariable (0))')

  const nestedUnderProofBinder=forall('P',sortProp,forall('h',bvar(0),
    letE('q',sortProp,bvar(1),bvar(0))))
  const nestedProof=lam('P',sortProp,lam('h',bvar(0),bvar(0)))
  assert.equal(reconstructStrictSourceCertificate({typeRaw:nestedUnderProofBinder,valueRaw:nestedProof}).formula,
    'SCImp (SCAtom 0) (SCAtom 0)')

  const letWrappingBinder=forall('P',sortProp,
    letE('q',sortProp,bvar(0),forall('h',bvar(0),bvar(1))))
  const letWrappingProof=lam('P',sortProp,lam('h',bvar(0),bvar(0)))
  assert.equal(reconstructStrictSourceCertificate({typeRaw:letWrappingBinder,valueRaw:letWrappingProof}).formula,
    'SCImp (SCAtom 0) (SCAtom 0)')
  const encodedLet=letE('unused',natType,natLit(1),constExpr('True'))
  const encodedCertificate=reconstructStrictSourceCertificate({typeRaw:encodedLet,valueRaw:constExpr('True.intro')})
  assert.equal(encodedCertificate.formula,'SCTrue','an exact but unused let value is checked before elimination')
  assertStrictSourceCertificate({typeRawJson:JSON.stringify(encodedLet),
    valueRawJson:JSON.stringify(constExpr('True.intro')),formula:'SCTrue',proof:'SCTrueIntro'})

  const malformed=letE('x',natType,natLit(1),natEq(bvar(2),bvar(2)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:malformed,valueRaw:eqRefl(natLit(1))}),
    /out-of-range or non-Nat data binder/)
  const wrongValue=letE('x',natType,boolTrue,natEq(bvar(0),bvar(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongValue,valueRaw:eqRefl(natLit(1))}),
    /Bool term node|Nat term node const/)
  const wrongDomain=letE('x',boolType,natLit(1),natEq(bvar(0),bvar(0)))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:wrongDomain,valueRaw:eqRefl(natLit(1))}),
    /let certificate binder domain|Bool term node/)
  const proofTermLet=letE('h',constExpr('True'),constExpr('True.intro'),constExpr('True'))
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:proofTermLet,valueRaw:constExpr('True.intro')}),
    /let certificate binder domain/,'a proof term type must not be confused with the Prop carrier')
})

test('preserves validated top-level lets while converting quantified goals',()=>{
  const source=letE('k',natType,natLit(2),forall('n',natType,natEq(bvar(1),bvar(1))))
  const proof=letE('k',natType,natLit(2),lam('n',natType,eqRefl(bvar(1))))
  const certificate=reconstructStrictSourceCertificate({typeRaw:source,valueRaw:proof})
  assert.equal(certificate.formula,'SCNatEq (SCNatLiteral 2) (SCNatLiteral 2)')
  assert.equal(certificate.goalText,'(\\<forall>x0::nat. ((2::nat) = (2::nat)))')
})

test('compares lambda domains only after exact typed zeta normalization',()=>{
  const letNatEquality=()=>letE('k',natType,natLit(1),natEq(bvar(0),bvar(0)))
  const source=forall('h',letNatEquality(),letNatEquality())
  const proof=lam('h',letNatEquality(),letE('k',natType,natLit(1),eqRefl(bvar(0))))
  const certificate=reconstructStrictSourceCertificate({typeRaw:source,valueRaw:proof})
  assert.equal(certificate.formula,'SCImp (SCNatEq (SCNatLiteral 1) (SCNatLiteral 1)) (SCNatEq (SCNatLiteral 1) (SCNatLiteral 1))')

  const forged=forall('h',letE('k',natType,boolTrue,natEq(bvar(0),bvar(0))),letNatEquality())
  assert.throws(()=>reconstructStrictSourceCertificate({typeRaw:forged,valueRaw:proof}),
    /Bool term node|Nat term node/,'zeta normalization must validate the definition before substitution')
})

test('reconstructs a 120-deep Nat let alias chain without expanding each prior value',()=>{
  let body=eqAt(natType,bvar(0),bvar(0))
  let proof=eqRefl(bvar(0))
  for(let index=119;index>=0;index--){
    const value=index===0?natLit(1):bvar(0)
    body=letE(`n${index}`,natType,value,body)
    proof=letE(`n${index}`,natType,value,proof)
  }
  const certificate=reconstructStrictSourceCertificate({typeRaw:body,valueRaw:proof})
  assert.equal(certificate.formula,'SCNatEq (SCNatLiteral 1) (SCNatLiteral 1)')
  assert.equal(certificate.proof,'SCNatRefl (SCNatLiteral 1)')
})
