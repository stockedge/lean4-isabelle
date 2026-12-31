import test from 'node:test'
import assert from 'node:assert/strict'
import {assertStrictSourceCertificate,reconstructStrictSourceCertificate} from './strict-source-certificate.mjs'

const sortProp={kind:'sort',level:{kind:'zero'}}
const bvar=index=>({kind:'bvar',index:String(index)})
const forall=(name,domain,body,binderInfo='default')=>({kind:'forallE',name,binderInfo,domain,body})
const lam=(name,domain,body,binderInfo='default')=>({kind:'lam',name,binderInfo,domain,body})
function sameTypeCase(selected){
  const type=forall('P',sortProp,
    forall('h0',bvar(0),forall('h1',bvar(1),bvar(2))))
  const proof=lam('P',sortProp,
    lam('h0',bvar(0),lam('h1',bvar(1),bvar(selected))))
  return {typeRawJson:JSON.stringify(type),valueRawJson:JSON.stringify(proof),
    formula:'SCImp (SCAtom 0) (SCImp (SCAtom 0) (SCAtom 0))',
    proof:`SCLam (SCLam (SCHyp ${selected===0?0:1}))`}
}

test('reconstructs exact first and second references among same-typed assumptions',()=>{
  const first=sameTypeCase(1),second=sameTypeCase(0)
  assert.deepEqual(reconstructStrictSourceCertificate({typeRaw:JSON.parse(first.typeRawJson),valueRaw:JSON.parse(first.valueRawJson)}),
    {formula:first.formula,proof:first.proof,goalText:'(\\<forall>x0::bool. (x0 \\<longrightarrow> (x0 \\<longrightarrow> x0)))',
      bodyGoalText:'(x0 \\<longrightarrow> (x0 \\<longrightarrow> x0))',dataNames:['x0']})
  assert.deepEqual(reconstructStrictSourceCertificate({typeRaw:JSON.parse(second.typeRawJson),valueRaw:JSON.parse(second.valueRawJson)}),
    {formula:second.formula,proof:second.proof,goalText:'(\\<forall>x0::bool. (x0 \\<longrightarrow> (x0 \\<longrightarrow> x0)))',
      bodyGoalText:'(x0 \\<longrightarrow> (x0 \\<longrightarrow> x0))',dataNames:['x0']})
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
    /not a direct assumption/)
})
