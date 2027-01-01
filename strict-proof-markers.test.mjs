import test from 'node:test'
import assert from 'node:assert/strict'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'

test('shared parser preserves legacy strict proof-term marker shape',()=>{
  const parsed=parseStrictProofMarkers([
    '(* PROOF_TERM_ACCEPT "demo" l0 line 3 *)',
    '(* PROOF_TERM_REJECT "old" "axiom-dependency" line 7 *)'
  ].join('\n'))
  assert.deepEqual(parsed,{accepted:[{name:'demo',lemma:'l0',line:3}],
    rejected:[{name:'old',reason:'axiom-dependency',line:7}],sourceTypes:[]})
})

test('source declaration type markers preserve exact raw ASTs and constant signatures',()=>{
  const sourceType='(* SOURCE_DECL_TYPE "SurveyExample1" line 4 expr-schema strict-raw-expr-v1 declaration-type-raw-json "{\\"kind\\":\\"const\\",\\"name\\":\\"Nat\\",\\"levels\\":[]}" constant-name "Nat" constant-type-raw-json "{\\"kind\\":\\"sort\\",\\"level\\":{\\"kind\\":\\"succ\\",\\"of\\":{\\"kind\\":\\"zero\\"}}}" *)'
  const rejection='(* PROOF_TERM_REJECT "SurveyExample1" "unsupported-strict-goal-type" line 4 deps [] head "OfNat.ofNat" *)'
  const parsed=parseStrictProofMarkers(`${sourceType}\n${rejection}`)
  assert.deepEqual(parsed.sourceTypes,[{name:'SurveyExample1',line:4,exprSchema:'strict-raw-expr-v1',
    declarationTypeRawJson:'{"kind":"const","name":"Nat","levels":[]}',constantName:'Nat',
    constantTypeRawJson:'{"kind":"sort","level":{"kind":"succ","of":{"kind":"zero"}}}'}])
  assert.throws(()=>parseStrictProofMarkers(sourceType.replace('constant-name "Nat"','constant-name "Nat*)"')),
    /malformed strict proof-term marker/)
  assert.throws(()=>parseStrictProofMarkers(`${sourceType}\n(* ordinary separator *)\n${rejection}`),
    /adjacent to its exact rejection marker/)
  assert.throws(()=>parseStrictProofMarkers(`${sourceType}\n(* PROOF_TERM_REJECT "Other" "unsupported" line 4 *)`),
    /adjacent to its exact rejection marker/)
})

test('shared parser decodes structured diagnostic tails and escaped comment delimiters',()=>{
  const theory=String.raw`(* PROOF_TERM_REJECT "Q\"name" "unsupported" line 27 deps ["A","B*\u0029C"] head "head*\u0029name" *)`
  const parsed=parseStrictProofMarkers(theory)
  assert.deepEqual(parsed.rejected,[{name:'Q"name',reason:'unsupported',line:27,
    deps:['A','B*)C'],head:'head*)name'}])
})

test('shared parser fails closed on malformed diagnostic tails',()=>{
  assert.throws(()=>parseStrictProofMarkers('(* PROOF_TERM_REJECT "Q" "unsupported" line 2 deps ["A"] *)'),
    /malformed strict proof-term marker/)
})
