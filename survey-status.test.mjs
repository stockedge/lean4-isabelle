import test from 'node:test'
import assert from 'node:assert/strict'
import { surveyFailureStatus } from './survey-status.mjs'

const base = { candidateCount: 1, programs: [], missing: [12], sources: [], log: '', error: undefined }

test('compiler errors mentioning unsupported source are frontend failures', () => {
  const log = '/tmp/Bridge.lean:2677:4: error: Function expected at\n  throw (diagnostic?).getD\n'
  assert.equal(surveyFailureStatus({ ...base, log: log + 'unsupported expression e' }), 'frontend-or-driver-error')
})

test('runtime translator rejection remains unsupported', () => {
  assert.equal(surveyFailureStatus({ ...base, log: 'uncaught exception: unsupported expression Foo' }), 'unsupported')
})

test('resource and axiom failures retain their distinct statuses', () => {
  assert.equal(surveyFailureStatus({ ...base, error: { code: 'ETIMEDOUT' } }), 'resource-error')
  assert.equal(surveyFailureStatus({ ...base, log: 'forbidden axiom: Classical.choice' }), 'axiom-rejected')
})

test('program-only status requires complete candidate accounting', () => {
  assert.equal(surveyFailureStatus({ candidateCount: 1, programs: ['PROGRAM x'], missing: [], sources: [[12, 'x']], log: 'no named theorems' }), 'program-only')
  assert.equal(surveyFailureStatus({ candidateCount: 2, programs: ['PROGRAM x'], missing: [], sources: [], log: 'no named theorems' }), 'no-theorems')
  assert.equal(surveyFailureStatus({ candidateCount: 2, programs: ['PROGRAM x', 'PROGRAM y'], missing: [],
    sources: [[12, 'x'], [12, 'y']], log: 'no named theorems' }), 'program-only')
  assert.equal(surveyFailureStatus({ candidateCount: 2, programs: ['PROGRAM x', 'PROGRAM y'], missing: [],
    sources: [[12, 'x'], [12, 'x']], log: 'no named theorems' }), 'no-theorems')
  assert.equal(surveyFailureStatus({ candidateCount: 1, programs: ['PROGRAM other'], missing: [],
    sources: [[12, 'x']], log: 'no named theorems' }), 'no-theorems')
})
