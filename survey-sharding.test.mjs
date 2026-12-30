import test from 'node:test'
import assert from 'node:assert/strict'
import {surveyShardAssignments,balancedSurveyLayout,balancedSurveyShardCount} from './survey-sharding.mjs'

test('balanced-v1 isolates every file above the threshold and partitions all remaining inputs', () => {
  const rows = [
    {file:'ordinary-a.lean',candidates:Array(400)},
    {file:'heavy-a.lean',candidates:Array(875)},
    {file:'ordinary-b.lean',candidates:Array(37)},
    {file:'heavy-b.lean',candidates:Array(1200)},
    {file:'empty.lean',candidates:[]},
    {file:'ordinary-c.lean',candidates:Array(400)}
  ]
  const assignment = surveyShardAssignments(rows,balancedSurveyShardCount,balancedSurveyLayout)
  assert.equal(assignment.get('heavy-b.lean'),0)
  assert.equal(assignment.get('heavy-a.lean'),1)
  assert.notEqual(assignment.get('ordinary-a.lean'),0)
  assert.notEqual(assignment.get('ordinary-a.lean'),1)
  assert.notEqual(assignment.get('ordinary-c.lean'),0)
  assert.notEqual(assignment.get('ordinary-c.lean'),1)
  assert.equal(assignment.has('empty.lean'),false)
  assert.equal(assignment.size,5)
  assert.deepEqual([...assignment], [...surveyShardAssignments(rows,20,balancedSurveyLayout)])
})

test('legacy modulo shard identities and indices remain unchanged', () => {
  const rows = [
    {file:'a.lean',candidates:[[1,'theorem']]},
    {file:'empty.lean',candidates:[]},
    {file:'b.lean',candidates:[[2,'lemma']]},
    {file:'c.lean',candidates:[[3,'example']]}
  ]
  assert.deepEqual([...surveyShardAssignments(rows,4)], [['a.lean',0],['b.lean',2],['c.lean',3]])
  assert.throws(()=>surveyShardAssignments(rows,16,balancedSurveyLayout),/unsupported survey layout/)
})
