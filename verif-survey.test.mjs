import test from 'node:test'
import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { usesVerifLakeProject, verifProjectRoot, verifBuildCommand, verifBuildFailure, surveyInvocation } from './verif-survey.mjs'

test('routes only Verif project files through the Lake project', () => {
  assert.equal(usesVerifLakeProject('tests/verif/Verif/Lean/ConstTrie/Lookup.lean'), true)
  assert.equal(usesVerifLakeProject('tests/verifx/Look.lean'), false)
  assert.equal(usesVerifLakeProject('tests/elab/Look.lean'), false)
  assert.equal(verifProjectRoot('upstream'), resolve('upstream', 'tests/verif'))
})

test('builds the original Verif Lake project with warnings treated as errors', () => {
  assert.deepEqual(verifBuildCommand('lake'), { command: 'lake', args: ['build', '--wfail'] })
  assert.equal(verifBuildFailure({ status: 0 }), undefined)
  assert.match(verifBuildFailure({ status: 1, stdout: '', stderr: '' }), /status 1/)
  assert.equal(verifBuildFailure({ status: null, error: { message: 'timed out' } }), 'timed out')
})

test('uses Lake env for Verif while retaining ordinary fixture invocation', () => {
  const args = { file: 'tests/verif/Verif/X.lean', root: 'upstream', bridge: '/repo/Bridge.lean',
    input: '/tmp/Input.lean', output: '/tmp/Replay.thy', manifest: '/tmp/lines', base: '/tmp/survey',
    lean: 'lean', lake: 'lake' }
  assert.deepEqual(surveyInvocation(args), {
    command: 'lake', args: ['env', 'lean', '--run', '/repo/Bridge.lean', '--survey', '/tmp/Input.lean', '/tmp/Replay.thy', '/tmp/lines'],
    cwd: resolve('upstream', 'tests/verif')
  })
  assert.deepEqual(surveyInvocation({ ...args, file: 'tests/elab/X.lean' }), {
    command: 'lean', args: ['--run', '/repo/Bridge.lean', '--survey', '/tmp/Input.lean', '/tmp/Replay.thy', '/tmp/lines'],
    cwd: '/tmp/survey'
  })
  assert.deepEqual(surveyInvocation({ ...args, file: 'tests/elab/X.lean', officialElab: true }), {
    command: 'lean', args: ['--run', '/repo/Bridge.lean', '--survey-official', '/tmp/Input.lean', '/tmp/Replay.thy', '/tmp/lines'],
    cwd: '/tmp/survey'
  })
  assert.deepEqual(surveyInvocation({ ...args, file: 'tests/elab/X.lean', strictProofTerms: true }), {
    command: 'lean', args: ['--run', '/repo/Bridge.lean', '--survey-strict-proof-terms', '/tmp/Input.lean', '/tmp/Replay.thy', '/tmp/lines'],
    cwd: '/tmp/survey'
  })
  assert.throws(() => surveyInvocation({ ...args, officialElab: true, strictProofTerms: true }), /not yet combined/)
  assert.throws(() => surveyInvocation({ ...args, officialElab: true }), /not available for Verif/)
})
