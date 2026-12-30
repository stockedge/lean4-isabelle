import test from 'node:test'
import assert from 'node:assert/strict'
import { adaptSurveyBatchWidth, surveyBatchCompleted } from './survey-batch.mjs'

test('only a batch timeout reduces the reusable survey batch width', () => {
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 20 }), 10)
  assert.equal(adaptSurveyBatchWidth(10, { timedOut: true, groupSize: 10 }), 5)
  assert.equal(adaptSurveyBatchWidth(5, { timedOut: true, groupSize: 5 }), 2)
  assert.equal(adaptSurveyBatchWidth(2, { timedOut: true, groupSize: 2 }), 1)
})

test('a smaller threshold or one-theory timeout never widens the batch', () => {
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 8 }), 4)
  assert.equal(adaptSurveyBatchWidth(4, { timedOut: true, groupSize: 8 }), 4)
  assert.equal(adaptSurveyBatchWidth(1, { timedOut: true, groupSize: 1 }), 1)
})

test('proof failures and successful builds leave the batch policy unchanged', () => {
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: false, groupSize: 20 }), 20)
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: false, groupSize: 1 }), 20)
})

test('incomplete Isabelle sessions never provide batch credit', () => {
  assert.equal(surveyBatchCompleted(0), true)
  assert.equal(surveyBatchCompleted(1), false)
  assert.equal(surveyBatchCompleted(null), false)
})
