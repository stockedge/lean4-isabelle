import test from 'node:test'
import assert from 'node:assert/strict'
import {surveyHolTimeout} from './survey-hol-timeout.mjs'

test('strict proof-term survey sessions get the extended Isabelle timeout',()=>{
  assert.equal(surveyHolTimeout({strictProofTerms:true}),180)
  assert.equal(surveyHolTimeout({strictProofTerms:false}),35)
  assert.equal(surveyHolTimeout({scope:'division'}),180)
  assert.equal(surveyHolTimeout({group:[{largeArithmetic:true}]}),180)
  assert.equal(surveyHolTimeout({group:[{interpretation:true}]}),180)
  assert.equal(surveyHolTimeout({group:[{modularPower:true}]}),180)
})
