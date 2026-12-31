import test from 'node:test'
import assert from 'node:assert/strict'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'

test('shared parser preserves legacy strict proof-term marker shape',()=>{
  const parsed=parseStrictProofMarkers([
    '(* PROOF_TERM_ACCEPT "demo" l0 line 3 *)',
    '(* PROOF_TERM_REJECT "old" "axiom-dependency" line 7 *)'
  ].join('\n'))
  assert.deepEqual(parsed,{accepted:[{name:'demo',lemma:'l0',line:3}],
    rejected:[{name:'old',reason:'axiom-dependency',line:7}]})
})

test('shared parser decodes structured diagnostic tails and escaped comment delimiters',()=>{
  const theory=String.raw`(* PROOF_TERM_REJECT "Q\"name" "unsupported" line 27 deps ["A", "B\u002a\u0029C"] head "head\u002a\u0029name" *)`
  const parsed=parseStrictProofMarkers(theory)
  assert.deepEqual(parsed.rejected,[{name:'Q"name',reason:'unsupported',line:27,
    deps:['A','B*)C'],head:'head*)name'}])
})

test('shared parser fails closed on malformed diagnostic tails',()=>{
  assert.throws(()=>parseStrictProofMarkers('(* PROOF_TERM_REJECT "Q" "unsupported" line 2 deps ["A"] *)'),
    /malformed strict proof-term marker/)
})
