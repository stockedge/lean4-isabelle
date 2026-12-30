import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync, mkdirSync, writeFileSync, rmSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { validateFrontendEvidenceManifest, matchBaselineCandidates, validateFrontendEvidenceReport,
  partitionFrontendEvidence, aggregateFrontendEvidenceReports, verifyFrontendRecoveryArtifacts } from './frontend-evidence.mjs'

const manifest = JSON.parse(readFileSync(new URL('./frontend-evidence-manifest.json', import.meta.url), 'utf8'))

test('pinned baseline contains exactly 177 frontend-error files and 2056 candidates', () => {
  assert.deepEqual(validateFrontendEvidenceManifest(manifest), { fileCount: 177, candidateCount: 2056 })
  assert.equal(manifest.baseline.runId, 52734356523)
  assert.equal(manifest.baseline.attempt, 1)
  assert.ok(manifest.files.some(row => row.file === 'tests/lean/grind/experiments/list.lean'))
  assert.ok(manifest.files.some(row => row.file === 'tests/elab/grind_mon_order.lean'))
})

test('manifest rejects duplicate files, candidate identities, and prior proof credit', () => {
  const duplicateFile = structuredClone(manifest)
  duplicateFile.files[1].file = duplicateFile.files[0].file
  assert.throws(() => validateFrontendEvidenceManifest(duplicateFile), /duplicate baseline file/)
  const duplicateCandidate = structuredClone(manifest)
  duplicateCandidate.files[0].candidates[1] = { ...duplicateCandidate.files[0].candidates[0] }
  assert.throws(() => validateFrontendEvidenceManifest(duplicateCandidate), /duplicate baseline candidate/)
  const priorCredit = structuredClone(manifest)
  priorCredit.files[0].previouslyMappedSources = 1
  assert.throws(() => validateFrontendEvidenceManifest(priorCredit), /invalid or duplicate baseline file/)
})

test('candidate matching preserves multiplicity and isolates parser-only declarations', () => {
  const baseline = { file: 'tests/elab/sample.lean', candidates: [
    { line: 4, kind: 'example', occurrence: 0 }, { line: 4, kind: 'example', occurrence: 1 },
    { line: 8, kind: 'theorem', occurrence: 2 }
  ] }
  const parserRow = { file: baseline.file, parserCandidates: [
    { line: 4, kind: 'example', column: 0 }, { line: 8, kind: 'theorem', column: 0 },
    { line: 9, kind: 'theorem', column: 0 }
  ] }
  const result = matchBaselineCandidates(baseline, parserRow)
  assert.equal(result.matched.length, 2)
  assert.deepEqual(result.unmatchedBaseline, [baseline.candidates[1]])
  assert.deepEqual(result.parserOnly, [{ line: 9, kind: 'theorem', column: 0 }])
})

test('eight-way partition isolates bitvec and balances every other candidate cohort', () => {
  const groups = partitionFrontendEvidence(manifest)
  assert.equal(groups.length, 8)
  assert.deepEqual(groups[0].map(row => row.file), ['tests/lean/grind/experiments/bitvec.lean'])
  const names = groups.flat().map(row => row.file)
  assert.equal(new Set(names).size, 177)
  const loads = groups.slice(1).map(group => group.reduce((sum, row) => sum + row.possibleDeclarations, 0))
  assert.ok(Math.max(...loads) - Math.min(...loads) <= 1)
  assert.deepEqual(groups.map(group => group.map(row => row.file)),
    partitionFrontendEvidence(manifest).map(group => group.map(row => row.file)))
})

test('dynamic recovery manifests work without bitvec and with one currently failing file', () => {
  const row = manifest.files.find(item => item.file !== 'tests/lean/grind/experiments/bitvec.lean')
  const selected = { ...manifest, files: [row], baseline: { ...manifest.baseline, files: 1,
    candidates: row.possibleDeclarations } }
  const groups = partitionFrontendEvidence(selected, 1)
  assert.deepEqual(groups.map(group => group.map(item => item.file)), [[row.file]])
})

test('report is bound to baseline run, parser audit digest, and exact zero-credit denominator', () => {
  const results = manifest.files.map(row => ({ file: row.file, baselineCandidateCount: row.possibleDeclarations,
    previouslyMappedSources: 0, matchedBaselineCandidates: 0,
    unmatchedBaselineCandidates: row.possibleDeclarations, verifiedDeclarations: 0, fullFileChecked: false }))
  const report = { schema: 1, upstreamCommit: manifest.upstreamCommit, leanVersion: 'Lean (version 4.37.1)',
    bridgeSha256: createHash('sha256').update('bridge').digest('hex'),
    parserAuditSha256: createHash('sha256').update('same parser run').digest('hex'),
    baseline: manifest.baseline, scope: { shard: null, shardCount: 8, files: manifest.files.map(row => row.file) },
    totals: { baselineCandidates: 2056, verifiedDeclarations: 0,
      previouslyMappedSources: 0, fullFilesChecked: 0 }, results }
  assert.deepEqual(validateFrontendEvidenceReport(report, manifest),
    { files: 177, baselineCandidates: 2056, verifiedDeclarations: 0 })
  const mixedRun = structuredClone(report)
  mixedRun.baseline.runId++
  assert.throws(() => validateFrontendEvidenceReport(mixedRun, manifest), /exact pinned baseline/)
  const overCredit = structuredClone(report)
  overCredit.results[0].verifiedDeclarations = 1
  assert.throws(() => validateFrontendEvidenceReport(overCredit, manifest), /invalid or duplicate per-file/)
  const missingScope = structuredClone(report)
  delete missingScope.results[0].fullFileChecked
  assert.throws(() => validateFrontendEvidenceReport(missingScope, manifest), /invalid or duplicate per-file/)
  const duplicate = structuredClone(report)
  duplicate.results[1] = structuredClone(duplicate.results[0])
  assert.throws(() => validateFrontendEvidenceReport(duplicate, manifest), /invalid or duplicate per-file/)
})

test('aggregate accepts only exact disjoint shard reports from one pinned run', () => {
  const groups = partitionFrontendEvidence(manifest)
  const shards = groups.map((rows, shard) => {
    const count = rows.reduce((sum, row) => sum + row.possibleDeclarations, 0)
    const scopedManifest = { ...manifest, files: rows,
      baseline: { ...manifest.baseline, files: rows.length, candidates: count } }
    const results = rows.map(row => ({ file: row.file, baselineCandidateCount: row.possibleDeclarations,
      previouslyMappedSources: 0, matchedBaselineCandidates: 0,
      unmatchedBaselineCandidates: row.possibleDeclarations, verifiedDeclarations: 0, fullFileChecked: false }))
    return { artifactRoot: `artifacts/shard-${shard}`, report: { schema: 1,
      upstreamCommit: manifest.upstreamCommit, leanVersion: 'Lean (version 4.37.1)',
      parserAuditSha256: createHash('sha256').update(`parser-${shard}`).digest('hex'),
      bridgeSha256: createHash('sha256').update('bridge').digest('hex'), baseline: scopedManifest.baseline,
      scope: { shard, shardCount: 8, files: rows.map(row => row.file) },
      totals: { baselineCandidates: count, verifiedDeclarations: 0, previouslyMappedSources: 0, fullFilesChecked: 0 },
      results } }
  })
  const report = aggregateFrontendEvidenceReports({ manifest, shards })
  assert.equal(report.totals.baselineFiles, 177)
  assert.equal(report.totals.baselineCandidates, 2056)
  assert.equal(report.results.length, 177)
  assert.equal(report.totals.fullFilesChecked, 0)
  assert.throws(() => aggregateFrontendEvidenceReports({ manifest, shards: shards.slice(1) }), /all frontend evidence shards/)
  const forged = structuredClone(shards)
  forged[1].report.scope.files[0] = forged[0].report.scope.files[0]
  assert.throws(() => aggregateFrontendEvidenceReports({ manifest, shards: forged }), /does not match the pinned partition/)
})

test('credited report requires a guarded emitted theory and successful Isabelle build log', () => {
  const root = join(tmpdir(), `frontend-evidence-${process.pid}-${Date.now()}`)
  const dir = join(root, 'file')
  mkdirSync(dir, { recursive: true })
  const audit = String.raw`ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>`
  writeFileSync(join(dir, 'FrontendRecoveryPart0000.thy'),
    `theory FrontendRecoveryPart0000 imports Main begin\nlemma l0: "True" by simp\n${audit}\nend\n`)
  writeFileSync(join(dir, 'Replay.thy'),
    `theory Replay imports Main begin\nlemma l0: "True" by simp\n${audit}\nend\n`)
  writeFileSync(join(dir, 'isabelle-part-0000.log'), 'Running FrontendRecovery ...\nFinished FrontendRecovery (0:00:01 elapsed time)\n')
  writeFileSync(join(dir, 'isabelle-root-0000.txt'), 'session FrontendRecovery = HOL +\n  theories\n    FrontendRecoveryPart0000\n')
  const row = { artifactDirectory: 'file', isabelle: { checkedLemmaIds: ['l0'], attempts: [
    { theory: 'FrontendRecoveryPart0000', statementCount: 1, exitCode: 0, runnerError: null }
  ] } }
  assert.deepEqual(verifyFrontendRecoveryArtifacts(row, root), { checkedLemmaIds: ['l0'], attemptCount: 1 })
  writeFileSync(join(dir, 'FrontendRecoveryPart0000.thy'),
    `theory FrontendRecoveryPart0000 imports Main begin\nlemma l0: "False" by simp\n${audit}\nend\n`)
  assert.throws(() => verifyFrontendRecoveryArtifacts(row, root), /statements differ from the original Replay/)
  writeFileSync(join(dir, 'FrontendRecoveryPart0000.thy'),
    `theory FrontendRecoveryPart0000 imports Main begin\nlemma l0: "True" by simp\n${audit}\nend\n`)
  writeFileSync(join(dir, 'isabelle-part-0000.log'), 'Running FrontendRecovery ...\n')
  assert.throws(() => verifyFrontendRecoveryArtifacts(row, root), /no finished session/)
  rmSync(root, { recursive: true, force: true })
})
