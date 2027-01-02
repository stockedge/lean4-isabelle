import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync, writeFileSync, mkdtempSync, mkdirSync, rmSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { APPROVED_FRONTEND_RECOVERY_RUNS, validateApprovedSurveyRun } from './frontend-joint-coverage.mjs'
import { PINNED_COMMIT } from './parser-inventory.mjs'
import { buildFrontendJointCoverage, selectCurrentFrontendFailures, validateSurveyShardIdentity,
  verifySessionEvidenceRecords, ordinaryReportArgs, assignSurveyShard } from './frontend-joint-coverage.mjs'

const file = 'tests/elab/sample.lean'
const inventorySha256 = '1'.repeat(64)
const bridgeSha256 = '2'.repeat(64)
const sourceCommit = APPROVED_FRONTEND_RECOVERY_RUNS.get('52849232608')

test('historical joint recovery accepts only exact surveyed run and translator pairs', () => {
  assert.deepEqual([...APPROVED_FRONTEND_RECOVERY_RUNS], [
    ['52849232608', 'df7304cc8647b517b83ef0e5d78dda78f436d0b5'],
    ['52871565445', '3d25fbc8f0f7093053cc0de65a498bd22b56c6fa'],
  ])
  for (const [runId, sourceCommit] of APPROVED_FRONTEND_RECOVERY_RUNS) {
    const run = { id: Number(runId), path: '.github/workflows/survey.yml', status: 'completed', head_sha: sourceCommit }
    assert.deepEqual(validateApprovedSurveyRun(run, runId), { runId, sourceCommit, translatorCommit: sourceCommit })
    assert.throws(() => validateApprovedSurveyRun({ ...run, head_sha: 'f'.repeat(40) }, runId),
      /neither same-commit nor an approved historical pair/)
    assert.throws(() => validateApprovedSurveyRun({ ...run, path: '.github/workflows/focused.yml' }, runId), /does not match/)
    assert.throws(() => validateApprovedSurveyRun({ ...run, status: 'in_progress' }, runId), /does not match/)
  }
  const currentCommit = 'a'.repeat(40)
  const currentRun = { id: 123, path: '.github/workflows/survey.yml', status: 'completed', head_sha: currentCommit }
  assert.deepEqual(validateApprovedSurveyRun(currentRun, '123', currentCommit),
    { runId: '123', sourceCommit: currentCommit, translatorCommit: currentCommit })
  assert.throws(() => validateApprovedSurveyRun({ ...currentRun, head_sha: '3'.repeat(40) }, '123', currentCommit),
    /neither same-commit nor an approved historical pair/)
  assert.throws(() => validateApprovedSurveyRun({ id: 123, path: '.github/workflows/survey.yml', status: 'completed' }, '123'),
    /does not match its pinned workflow/)
})
const historicalManifest = JSON.parse(readFileSync(new URL('./frontend-evidence-manifest.json', import.meta.url), 'utf8'))

function sample() {
  const candidate = { line: 4, kind: 'example', occurrence: 0 }
  const normalCandidate = [4, 'example']
  const manifest = { schema: 1, upstreamCommit: PINNED_COMMIT,
    baseline: { runId: 1, attempt: 1, inventorySha256, files: 1, candidates: 1 },
    files: [{ file, status: 'frontend-or-driver-error', previouslyMappedSources: 0,
      possibleDeclarations: 1, candidates: [candidate] }] }
  const normal = { inventorySha256,
    metadata: { upstreamCommit: PINNED_COMMIT, sourceCommit, workflowRunId: '52849232608', workflowAttempt: '1', bridgeSha256 },
    inventory: { rows: [{ file, candidates: [normalCandidate] }] },
    coverage: { commit: PINNED_COMMIT, guided: 0, reproved: 0, counts: { 'frontend-or-driver-error': 1 },
      files: [{ file, status: 'frontend-or-driver-error', proofGuided: 0, reproved: 0 }] },
    results: new Map([[file, { file, status: 'frontend-or-driver-error', mapping: [], sources: [],
      rejected: ['REJECT unsupported Hidden.sample sorryAx'], programs: [], missing: [4] }]]) }
  const frontend = { upstreamCommit: PINNED_COMMIT, bridgeSha256,
    execution: { sourceCommit, workflowCommit: '4'.repeat(40), translatorCommit: sourceCommit,
      normalWorkflowRunId: '52849232608', workflowRunId: '11', workflowAttempt: '1' },
    baseline: { inventorySha256, files: 1, candidates: 1 },
    results: [{ file, baselineCandidateCount: 1, previouslyMappedSources: 0, fullFileChecked: false,
      verifiedDeclarations: 1, candidates: [{ line: 4, count: 1, eligible: true }],
      sources: [{ line: 4, name: 'Hidden.sample' }], rejected: [], programs: [], unmapped: [],
      oracle: { ok: true, guarded: ['l0'] }, isabelle: { checkedLemmaIds: ['l0'] } }] }
  return { normal, frontend, manifest }
}

test('joint coverage adds frontend proofs once while retaining original failure details', () => {
  const input = sample()
  const result = buildFrontendJointCoverage(input)
  assert.deepEqual(result.totals, { officialCandidates: 1, ordinaryVerified: 0,
    frontendSupplementalVerified: 1, combinedVerified: 1, unverified: 0 })
  assert.equal(result.scope.inventoryFiles, 1)
  assert.equal(result.scope.officialFiles, 1)
  assert.equal(result.scope.surveyedCandidateFiles, 1)
  assert.equal(result.scope.allOfficialSurveyFilesRetained, true)
  assert.equal(result.scope.fullFileCheckedByFrontendRecovery, false)
  assert.deepEqual(result.files[0].normal.rejected, ['REJECT unsupported Hidden.sample sorryAx'])
  assert.deepEqual(result.files[0].normal.missing, [4])
  assert.equal(result.files[0].frontendRecovery.sources[0].name, 'Hidden.sample')
})

test('joint coverage rejects different Bridge, source, or inventory identity', () => {
  for (const mutate of [
    x => { x.frontend.bridgeSha256 = '4'.repeat(64) },
    x => { x.frontend.execution.sourceCommit = '5'.repeat(40) },
    x => { x.frontend.baseline.inventorySha256 = '6'.repeat(64) }
  ]) {
    const input = sample(); mutate(input)
    assert.throws(() => buildFrontendJointCoverage(input), /same source, Bridge, and inventory hashes/)
  }
})

test('joint coverage accepts exact same-commit provenance and rejects incomplete metadata', () => {
  const input = sample()
  const currentCommit = 'c'.repeat(40)
  input.normal.metadata.sourceCommit = currentCommit
  input.normal.metadata.workflowRunId = '123'
  Object.assign(input.frontend.execution, { sourceCommit: currentCommit, workflowCommit: currentCommit,
    translatorCommit: currentCommit, normalWorkflowRunId: '123' })
  assert.equal(buildFrontendJointCoverage(input).totals.combinedVerified, 1)
  for (const mutate of [
    x => { delete x.frontend.execution.workflowCommit },
    x => { delete x.frontend.execution.translatorCommit },
    x => { x.frontend.execution.translatorCommit = 'd'.repeat(40) },
    x => { x.frontend.execution.normalWorkflowRunId = undefined },
  ]) {
    const broken = sample()
    mutate(broken)
    assert.throws(() => buildFrontendJointCoverage(broken), /same source, Bridge, and inventory hashes/)
  }
})

test('joint coverage refuses any ordinary source mapping before supplemental credit', () => {
  const input = sample()
  input.normal.results.get(file).mapping = ['l0 Hidden.sample #[propext] true']
  assert.throws(() => buildFrontendJointCoverage(input), /actual zero-mapping frontend failure/)
})

test('recovery selection uses only same-run frontend errors with zero mappings', () => {
  const input = sample()
  const selected = selectCurrentFrontendFailures(input.normal, input.manifest)
  assert.equal(selected.baseline.runId, 52849232608)
  assert.equal(selected.baseline.attempt, 1)
  assert.equal(selected.baseline.inventorySha256, inventorySha256)
  assert.deepEqual(selected.files.map(row => row.file), [file])
  input.normal.results.get(file).status = 'batch-checked'
  const empty = selectCurrentFrontendFailures(input.normal, input.manifest)
  assert.deepEqual(empty.files, [])
  assert.equal(empty.baseline.candidates, 0)
})

test('recovery selection includes a newly failing official file outside the historical cohort', () => {
  const input = sample()
  const newFile = 'tests/elab/new_frontend_error.lean'
  input.normal.inventory.rows.push({ file: newFile, candidates: [[9, 'theorem'], [14, 'example']] })
  input.normal.coverage.files.push({ file: newFile, status: 'frontend-or-driver-error', proofGuided: 0, reproved: 0 })
  input.normal.results.set(newFile, { file: newFile, status: 'frontend-or-driver-error', mapping: [], sources: [] })
  const selected = selectCurrentFrontendFailures(input.normal, input.manifest)
  assert.deepEqual(selected.files.map(row => row.file), [file, newFile])
  assert.deepEqual(selected.files[1].candidates, [
    { line: 9, kind: 'theorem', occurrence: 0 }, { line: 14, kind: 'example', occurrence: 1 }
  ])
  assert.equal(selected.baseline.candidates, 3)
})

test('selection covers the historical cohort plus newly failing files, excluding current successes', () => {
  const input = sample()
  input.normal.inventory.rows = historicalManifest.files.map(row => ({ file: row.file,
    candidates: row.candidates.map(candidate => [candidate.line, candidate.kind]) }))
  input.normal.coverage.files = historicalManifest.files.map(row => ({ file: row.file,
    status: 'frontend-or-driver-error', proofGuided: 0, reproved: 0 }))
  input.normal.results = new Map(historicalManifest.files.map((row, index) => [row.file, {
    file: row.file, status: index % 3 === 0 ? 'batch-checked' : 'frontend-or-driver-error',
    mapping: index % 3 === 0 ? ['l0 previously checked'] : [], sources: []
  }]))
  const newFile = 'tests/elab/new_frontend_error.lean'
  input.normal.inventory.rows.push({ file: newFile, candidates: [[9, 'theorem']] })
  input.normal.coverage.files.push({ file: newFile, status: 'frontend-or-driver-error', proofGuided: 0, reproved: 0 })
  input.normal.results.set(newFile, { file: newFile, status: 'frontend-or-driver-error', mapping: [], sources: [] })
  const selected = selectCurrentFrontendFailures(input.normal, historicalManifest)
  assert.ok(selected.files.some(row => row.file === newFile))
  assert.ok(selected.files.length < historicalManifest.files.length + 1)
  assert.equal(selected.baseline.candidates,
    selected.files.reduce((sum, row) => sum + row.possibleDeclarations, 0))
})

test('empty current failure set yields a valid zero-supplement report', () => {
  const input = sample()
  input.normal.results.get(file).status = 'batch-checked'
  input.normal.coverage.files[0].status = 'batch-checked'
  const manifest = selectCurrentFrontendFailures(input.normal, input.manifest)
  const frontend = { upstreamCommit: PINNED_COMMIT, bridgeSha256,
    execution: { sourceCommit, workflowCommit: '4'.repeat(40), translatorCommit: sourceCommit,
      normalWorkflowRunId: '52849232608', workflowRunId: '12', workflowAttempt: '1', shardAttempts: [] },
    baseline: manifest.baseline, results: [] }
  const result = buildFrontendJointCoverage({ normal: input.normal, frontend, manifest })
  assert.deepEqual(result.totals, { officialCandidates: 1, ordinaryVerified: 0,
    frontendSupplementalVerified: 0, combinedVerified: 0, unverified: 1 })
  assert.equal(result.scope.frontendRecoveryFiles, 0)
})

test('inventory rows without declarations are excluded from surveyed candidate files', () => {
  const input = sample()
  input.normal.inventory.rows.push({ file: 'tests/elab/no_declarations.lean', candidates: [] })
  const result = buildFrontendJointCoverage(input)
  assert.equal(result.scope.inventoryFiles, 2)
  assert.equal(result.scope.officialFiles, 1)
  assert.equal(result.scope.surveyedCandidateFiles, 1)
})

test('ordinary result and coverage file sets must exactly match candidate-bearing inventory rows', () => {
  const input = sample()
  input.normal.inventory.rows.push({ file: 'tests/elab/unreported.lean', candidates: [[8, 'theorem']] })
  assert.throws(() => buildFrontendJointCoverage(input), /exactly the candidate-bearing inventory files/)
  const duplicate = sample()
  duplicate.normal.inventory.rows.push(duplicate.normal.inventory.rows[0])
  assert.throws(() => buildFrontendJointCoverage(duplicate), /invalid or duplicate file rows/)
})

test('ordinary shard identity permits retry attempts but rejects mixed source or Bridge hashes', () => {
  const rows = Array.from({ length: 20 }, (_, shard) => ({ upstreamCommit: PINNED_COMMIT,
    sourceCommit, workflowRunId: '10', workflowAttempt: String(shard % 2 + 1),
    inventorySha256, bridgeSha256, shardCount: 20, shardLayout: 'balanced-v1', shard }))
  assert.equal(validateSurveyShardIdentity(rows).shardAttempts[1].attempt, '2')
  assert.equal(validateSurveyShardIdentity(rows, { expectedRunId: '10', expectedSourceCommit: sourceCommit }).workflowRunId, '10')
  assert.throws(() => validateSurveyShardIdentity(rows, { expectedRunId: '12', expectedSourceCommit: sourceCommit }), /run ID differs/)
  assert.throws(() => validateSurveyShardIdentity(rows, { expectedRunId: '10', expectedSourceCommit: '5'.repeat(40) }), /source commit differs/)
  const mixed = structuredClone(rows)
  mixed[19].bridgeSha256 = '4'.repeat(64)
  assert.throws(() => validateSurveyShardIdentity(mixed), /disagree on bridgeSha256/)
})

test('each checked batch is bound to its immutable ROOT snapshot, theory bytes and finished build log', () => {
  const root = mkdtempSync(join(tmpdir(), 'joint-session-evidence-'))
  try {
    const records = []
    for (const [sessionId, name] of [[0, 'Survey0'], [1, 'Survey1']]) {
      const rootText = `session LeanSurvey = HOL +\n  theories\n    ${name}\n`
      const log = `Building LeanSurvey ...\nFinished LeanSurvey (0:00:01 elapsed time)\n`
      const theory = `theory ${name} imports Main begin\nlemma l0: True by simp\nend\n`
      const hash = text => createHash('sha256').update(text).digest('hex')
      const rootSnapshot = `session${sessionId}.root.json`, logPath = `session${sessionId}.log`
      writeFileSync(join(root, rootSnapshot), JSON.stringify({ sessionId, rootText, rootSha256: hash(rootText) }) + '\n')
      writeFileSync(join(root, logPath), log)
      writeFileSync(join(root, `${name}.thy`), theory)
      records.push({ sessionId, rootSnapshot, rootSha256: hash(rootText), logPath,
        logSha256: hash(log), exitCode: 0, runnerError: null, finished: true,
        theories: [{ name, sha256: hash(theory) }] })
    }
    const readArtifact = name => readFileSync(join(root, name))
    assert.deepEqual(verifySessionEvidenceRecords(records, { readArtifact,
      checkedParts: [{ name: 'Survey0', status: 'batch-checked' }, { name: 'Survey1', status: 'batch-checked' }] }),
    { sessions: 2, successfulSessions: 2, checkedTheoryParts: 2 })
    writeFileSync(join(root, 'Survey1.thy'), 'changed after its session')
    assert.throws(() => verifySessionEvidenceRecords(records, { readArtifact,
      checkedParts: [{ name: 'Survey0', status: 'batch-checked' }, { name: 'Survey1', status: 'batch-checked' }] }),
    /no matching finished session/)
    writeFileSync(join(root, 'Survey1.thy'), `theory Survey1 imports Main begin\nlemma l0: True by simp\nend\n`)
    writeFileSync(join(root, 'session0.log'), 'Finished LeanSurvey (tampered)\n')
    assert.throws(() => verifySessionEvidenceRecords(records, { readArtifact,
      checkedParts: [{ name: 'Survey0', status: 'batch-checked' }, { name: 'Survey1', status: 'batch-checked' }] }),
    /session log hash mismatch/)
    const incompleteLog = 'Building LeanSurvey ...\nBuild failed before the session finished.\n'
    writeFileSync(join(root, 'session0.log'), incompleteLog)
    records[0].logSha256 = createHash('sha256').update(incompleteLog).digest('hex')
    assert.throws(() => verifySessionEvidenceRecords(records, { readArtifact,
      checkedParts: [{ name: 'Survey0', status: 'batch-checked' }, { name: 'Survey1', status: 'batch-checked' }] }),
    /completion marker differs from its build log/)
    const freeConstructor = `theory Survey0 imports Main begin\nlemma l0: "BridgeC0_0 1 = BridgeC0_0 1" by simp\nend\n`
    const freeConstructorHash = createHash('sha256').update(freeConstructor).digest('hex')
    const restoredLog = 'Building LeanSurvey ...\nFinished LeanSurvey (0:00:01 elapsed time)\n'
    writeFileSync(join(root, 'session0.log'), restoredLog)
    records[0].logSha256 = createHash('sha256').update(restoredLog).digest('hex')
    records[0].theories[0].sha256 = freeConstructorHash
    writeFileSync(join(root, 'Survey0.thy'), freeConstructor)
    assert.throws(() => verifySessionEvidenceRecords(records, { readArtifact,
      checkedParts: [{ name: 'Survey0', status: 'batch-checked' }] }), /undeclared: BridgeC0_0/)
  } finally { rmSync(root, { recursive: true, force: true }) }
})

test('shared certificate imports are bound to the exact ROOT theory and support bytes',()=>{
  const root=mkdtempSync(join(tmpdir(),'shared-session-evidence-'))
  try{
    const hash=text=>createHash('sha256').update(text).digest('hex')
    const shared='theory StrictProofCertificate imports Main begin\nend\n'
    const survey='theory Survey0 imports LeanCertSupport.StrictProofCertificate begin\n'+
      'lemma strict_cert_checked_l0: True by simp\nlemma l0: True by simp\nend\n'
    const surveyRoot='session LeanSurvey = LeanCertSupport +\n  theories\n    Survey0\n'
    const supportRoot='session LeanCertSupport = HOL +\n  theories\n    StrictProofCertificate\n'
    const log='Session Unsorted/LeanSurvey\nFinished at Sat Jan 2 12:04:44 GMT+9 2027\n'
    const sessionId=0,rootSnapshot='session0.root.json',sharedRootSnapshot='session0.support-root.json',logPath='session0.log'
    mkdirSync(join(root,'certificate-support'),{recursive:true})
    writeFileSync(join(root,'certificate-support','StrictProofCertificate.thy'),shared)
    writeFileSync(join(root,sharedRootSnapshot),JSON.stringify({sessionId,rootText:supportRoot,
      rootSha256:hash(supportRoot)})+'\n')
    writeFileSync(join(root,'Survey0.thy'),survey)
    writeFileSync(join(root,rootSnapshot),JSON.stringify({sessionId,rootText:surveyRoot,rootSha256:hash(surveyRoot)})+'\n')
    writeFileSync(join(root,logPath),log)
    const record={sessionId,rootSnapshot,rootSha256:hash(surveyRoot),logPath,logSha256:hash(log),
      exitCode:0,runnerError:null,finished:true,
      sharedRootSnapshot,sharedRootSha256:hash(supportRoot),
      sharedTheories:[{name:'StrictProofCertificate',artifact:'certificate-support/StrictProofCertificate.thy',sha256:hash(shared)}],
      theories:[{name:'Survey0',sha256:hash(survey)}]}
    const readArtifact=name=>readFileSync(join(root,name))
    const checkedParts=[{name:'Survey0',status:'batch-checked'}]
    assert.equal(verifySessionEvidenceRecords([record],{readArtifact,checkedParts,
      sharedTheoryNames:['StrictProofCertificate'],sharedRootSha256:hash(supportRoot)}).checkedTheoryParts,1)
    writeFileSync(join(root,sharedRootSnapshot),JSON.stringify({sessionId,rootText:supportRoot+'\n',
      rootSha256:hash(supportRoot)})+'\n')
    assert.throws(()=>verifySessionEvidenceRecords([record],{readArtifact,checkedParts,
      sharedTheoryNames:['StrictProofCertificate'],sharedRootSha256:hash(supportRoot)}),
      /shared ROOT snapshot hash mismatch/)
    writeFileSync(join(root,sharedRootSnapshot),JSON.stringify({sessionId,rootText:supportRoot,
      rootSha256:hash(supportRoot)})+'\n')
    writeFileSync(join(root,'certificate-support','StrictProofCertificate.thy'),shared.replace('end','lemma altered: True by simp\nend'))
    assert.throws(()=>verifySessionEvidenceRecords([record],{readArtifact,checkedParts,
      sharedTheoryNames:['StrictProofCertificate'],sharedRootSha256:hash(supportRoot)}),/shared Isabelle theory hash mismatch/)
    writeFileSync(join(root,'certificate-support','StrictProofCertificate.thy'),shared)
    const unimported=survey.replace('imports LeanCertSupport.StrictProofCertificate','imports Main')
    writeFileSync(join(root,'Survey0.thy'),unimported)
    record.theories[0].sha256=hash(unimported)
    assert.throws(()=>verifySessionEvidenceRecords([record],{readArtifact,checkedParts,
      sharedTheoryNames:['StrictProofCertificate'],sharedRootSha256:hash(supportRoot)}),
      /shared Isabelle theory session binding differs/)
  }finally{rmSync(root,{recursive:true,force:true})}
})

test('a batch without session records cannot receive ordinary proof credit', () => {
  assert.deepEqual(verifySessionEvidenceRecords([], { readArtifact: () => Buffer.alloc(0), checkedParts: [] }),
    { sessions: 0, successfulSessions: 0, checkedTheoryParts: 0 })
  assert.throws(() => verifySessionEvidenceRecords([], { readArtifact: () => Buffer.alloc(0),
    checkedParts: [{ name: 'Survey0', status: 'batch-checked' }] }), /no session evidence/)
})

test('ordinary aggregation requires oracle guards and cannot trust shard fields from JSONL', () => {
  assert.deepEqual(ordinaryReportArgs('report.mjs', 'normal-artifacts'),
    ['report.mjs', 'normal-artifacts', '--require-oracles'])
  assert.deepEqual(assignSurveyShard({ file, status: 'batch-checked' }, 3),
    { file, status: 'batch-checked', shard: 3 })
  assert.throws(() => assignSurveyShard({ file, shard: 19 }, 3), /shard provenance/)
})

test('joint coverage checks candidate multiplicity and forbids over-credit', () => {
  const input = sample()
  input.manifest.files[0].candidates.push({ line: 4, kind: 'example', occurrence: 1 })
  input.manifest.files[0].possibleDeclarations = 2
  input.manifest.baseline.candidates = 2
  input.frontend.baseline.candidates = 2
  assert.throws(() => buildFrontendJointCoverage(input), /candidates differ/)
  const other = sample()
  other.frontend.results[0].verifiedDeclarations = 2
  assert.throws(() => buildFrontendJointCoverage(other), /overclaims source or file coverage/)
})
