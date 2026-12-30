import test from 'node:test'
import assert from 'node:assert/strict'
import { adaptSurveyBatchWidth, retryBatchEnd, surveyBatchCompleted } from './survey-batch.mjs'

test('only a batch timeout reduces the reusable survey batch width', () => {
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 20 }), 20)
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 20, consecutiveTimeouts: 2 }), 10)
  assert.equal(adaptSurveyBatchWidth(10, { timedOut: true, groupSize: 10, consecutiveTimeouts: 2 }), 5)
})

test('a smaller threshold or one-theory timeout never widens the batch', () => {
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 8, consecutiveTimeouts: 2 }), 10)
  assert.equal(adaptSurveyBatchWidth(4, { timedOut: true, groupSize: 8, consecutiveTimeouts: 2 }), 2)
  assert.equal(adaptSurveyBatchWidth(1, { timedOut: true, groupSize: 1, consecutiveTimeouts: 2 }), 1)
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 2, consecutiveTimeouts: 2 }), 10)
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 20, consecutiveTimeouts: 1 }), 20)
  assert.equal(adaptSurveyBatchWidth(20, { timedOut: true, groupSize: 20, consecutiveTimeouts: 2 }), 10)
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

test('retry batches keep mixed fast and slow source files separate', () => {
  const items = [
    { r: { file: 'slow.lean' } }, { r: { file: 'slow.lean' } },
    { r: { file: 'slow.lean' } }, { r: { file: 'fast.lean' } },
    { r: { file: 'fast.lean' } }, { r: { file: 'fast.lean' } }
  ]
  const widths = new Map([['slow.lean', 2]])
  const slowFirst = retryBatchEnd(items, 0, widths)
  assert.deepEqual(slowFirst, { file: 'slow.lean', end: 2 })
  const slowTail = retryBatchEnd(items, slowFirst.end, widths)
  assert.deepEqual(slowTail, { file: null, end: 3 })
  const fast = retryBatchEnd(items, slowTail.end, widths)
  assert.deepEqual(fast, { file: null, end: 6 })
})

test('unadapted short sources keep sharing the default batch', () => {
  const items = [
    { r: { file: 'short-a.lean' } }, { r: { file: 'short-a.lean' } },
    { r: { file: 'short-b.lean' } }, { r: { file: 'short-c.lean' } }
  ]
  assert.deepEqual(retryBatchEnd(items, 0, new Map(), 20), { file: null, end: 4 })
})
