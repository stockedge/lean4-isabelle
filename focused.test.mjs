import test from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync, statSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { copySurveyOutput, focusedDatatypePruningRegressionFixtures, focusedTimeoutMs, focusedWorkspaceFiles, runSurveyAndPersist, selectFixtures, selectFocusedFixtures, verifyFocusedResult, verifyGeneratedDatatypeClosure } from './focused.mjs'

const inventory = { rows: [
  { file: 'tests/elab/alpha.lean', candidates: [[2, 'theorem']] },
  { file: 'tests/elab/beta.lean', candidates: [] },
  { file: 'doc/examples/example.lean', candidates: [[8, 'example']] }
] }

test('focused workspace stages every transitive local survey module', () => {
  const staged = new Set(focusedWorkspaceFiles)
  assert.equal(staged.size, focusedWorkspaceFiles.length, 'staging list has duplicate files')
  const pending = ['survey.mjs']
  const visited = new Set()
  while (pending.length) {
    const name = pending.pop()
    if (visited.has(name)) continue
    visited.add(name)
    const source = readFileSync(new URL(`./${name}`, import.meta.url), 'utf8')
    for (const match of source.matchAll(/from\s+['"]\.\/([^'"]+\.mjs)['"]/g)) {
      const dependency = match[1]
      assert.ok(staged.has(dependency), `focused workspace does not stage ${dependency}, imported by ${name}`)
      pending.push(dependency)
    }
  }
})

test('focused timeout accepts only 1 through 300 minutes', () => {
  assert.equal(focusedTimeoutMs(75), 4_500_000)
  assert.equal(focusedTimeoutMs('300'), 18_000_000)
  assert.throws(() => focusedTimeoutMs(0), /between 1 and 300 minutes/)
  assert.throws(() => focusedTimeoutMs(301), /between 1 and 300 minutes/)
})

test('focused output synchronization copies newly written and updated survey artifacts', t => {
  const workspace = mkdtempSync(join(tmpdir(), 'focused-workspace-'))
  const artifact = mkdtempSync(join(tmpdir(), 'focused-artifact-'))
  t.after(() => { rmSync(workspace, { recursive: true, force: true }); rmSync(artifact, { recursive: true, force: true }) })
  const source = join(workspace, 'build', 'survey')
  mkdirSync(source, { recursive: true })
  const session = join(source, 'session0.log')
  writeFileSync(session, 'first check\n')
  const copied = copySurveyOutput(workspace, artifact)
  const destination = join(artifact, 'survey', 'session0.log')
  assert.equal(readFileSync(destination, 'utf8'), 'first check\n')
  writeFileSync(session, 'same-size edit')
  const stat = statSync(session)
  copied.set(session, `${stat.size}:${stat.mtimeMs}`)
  copySurveyOutput(workspace, artifact, copied, true)
  assert.equal(readFileSync(destination, 'utf8'), 'same-size edit')
})

test('focused runner keeps artifacts from an early failed survey exit', async t => {
  const workspace = mkdtempSync(join(tmpdir(), 'focused-early-workspace-'))
  const artifact = mkdtempSync(join(tmpdir(), 'focused-early-artifact-'))
  t.after(() => { rmSync(workspace, { recursive: true, force: true }); rmSync(artifact, { recursive: true, force: true }) })
  const script = `const fs=require('node:fs');fs.mkdirSync('build/survey',{recursive:true});fs.writeFileSync('build/survey/Survey0P0.thy','theory Survey0P0\\n');console.log('proof failed');process.exitCode=1`
  const result = await runSurveyAndPersist(process.execPath, ['-e', script], workspace, process.env,
    5000, workspace, artifact, 10)
  assert.equal(result.status, 1)
  assert.equal(readFileSync(join(artifact, 'survey', 'Survey0P0.thy'), 'utf8'), 'theory Survey0P0\n')
  assert.match(readFileSync(join(artifact, 'runner.log'), 'utf8'), /proof failed/)
})

test('focused runner preserves current artifacts after a timeout without success status', async t => {
  const workspace = mkdtempSync(join(tmpdir(), 'focused-timeout-workspace-'))
  const artifact = mkdtempSync(join(tmpdir(), 'focused-timeout-artifact-'))
  t.after(() => { rmSync(workspace, { recursive: true, force: true }); rmSync(artifact, { recursive: true, force: true }) })
  const source = join(workspace, 'build', 'survey')
  mkdirSync(source, { recursive: true })
  writeFileSync(join(source, 'session0.log'), 'runner started\n')
  const script = `const fs=require('node:fs');fs.appendFileSync('build/survey/session0.log','process ready\\n');console.log('READY');setTimeout(()=>fs.appendFileSync('build/survey/session0.log','still running\\n'),100);setInterval(()=>{},1000)`
  const result = await runSurveyAndPersist(process.execPath, ['-e', script], workspace, process.env,
    1200, workspace, artifact, 20, 'READY')
  assert.equal(result.status, null)
  assert.equal(result.error?.code, 'ETIMEDOUT')
  assert.equal(readFileSync(join(artifact, 'survey', 'session0.log'), 'utf8'), 'runner started\nprocess ready\nstill running\n')
})

test('accepts exact candidate paths from inventory', () => {
  assert.deepEqual(selectFixtures('tests/elab/alpha.lean\ndoc/examples/example.lean', inventory).map(item => item.path),
    ['tests/elab/alpha.lean', 'doc/examples/example.lean'])
})

test('focused replay includes datatype-pruning regressions', () => {
  const regressionInventory = { rows: [
    { file: 'tests/elab/other.lean', candidates: [[2, 'theorem']] },
    { file: focusedDatatypePruningRegressionFixtures[0], candidates: [[4, 'example'], [8, 'example']] },
    { file: focusedDatatypePruningRegressionFixtures[1], candidates: [[5, 'example'], [7, 'example'], [9, 'example'], [11, 'example'], [13, 'example']] },
    { file: focusedDatatypePruningRegressionFixtures[2], candidates: [[3, 'example']] },
    { file: focusedDatatypePruningRegressionFixtures[3], candidates: [[5, 'example'], [7, 'example'], [9, 'example']] },
    { file: focusedDatatypePruningRegressionFixtures[4], candidates: [[3, 'example']] },
    { file: focusedDatatypePruningRegressionFixtures[5], candidates: [[3, 'example']] },
    { file: focusedDatatypePruningRegressionFixtures[6], candidates: [[3, 'example']] }
  ] }
  const selected = selectFocusedFixtures('tests/elab/other.lean', regressionInventory)
  assert.deepEqual(selected.map(item => item.path), [
    'tests/elab/other.lean',
    ...focusedDatatypePruningRegressionFixtures
  ])
  assert.deepEqual(selectFocusedFixtures(focusedDatatypePruningRegressionFixtures[0], regressionInventory)
    .map(item => item.path), focusedDatatypePruningRegressionFixtures)
})

test('generated datatype closure rejects reflexivity over pruned constructors', () => {
  const falsePositive = 'theory Replay imports Main begin\nlemma l0: "BridgeC0_0 1 = BridgeC0_0 1" by simp\nend\n'
  assert.deepEqual(verifyGeneratedDatatypeClosure(falsePositive), {
    ok: false, reason: 'generated datatype identifier is undeclared: BridgeC0_0'
  })
  const declared = 'theory Replay imports Main begin\ndatatype bridge_data0 = BridgeC0_0 (bridge_field0_0: "nat")\nlemma l0: "bridge_field0_0 (BridgeC0_0 1) = 1" by simp\nend\n'
  assert.deepEqual(verifyGeneratedDatatypeClosure(declared), { ok: true })
})

test('preserves a nonzero global candidate index in the theory name check', t => {
  const selected = selectFixtures('doc/examples/example.lean', inventory)[0]
  assert.equal(selected.index, 1)
  const root = mkdtempSync(join(tmpdir(), 'focused-check-'))
  t.after(() => rmSync(root, { recursive: true, force: true }))
  mkdirSync(join(root, 'survey'))
  const guard = 'ML \\<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\\<close>'
  writeFileSync(join(root, 'survey', 'Survey1.thy'), `theory Survey1 imports Main\n\nlemma l0: True by simp\n${guard}\nend\n`)
  const record = {
    file: selected.path, status: 'batch-checked', possibleDeclarations: 1,
    sources: [[8, 'sample']], missing: [], rejected: [], programs: [],
    theory: 'Survey1', mapping: ['l0 sample #[] true'],
    parts: [{ name: 'Survey1', status: 'batch-checked', map: ['l0 sample #[] true'] }]
  }
  const checked = verifyFocusedResult(JSON.stringify(record) + '\n', selected, root)
  assert.equal(checked.ok, true)
  assert.equal(checked.verified, 1)
})

test('missing result data is rejected', () => {
  const selected = selectFixtures('tests/elab/alpha.lean', inventory)[0]
  assert.match(verifyFocusedResult('', selected, '.').reason, /expected one result record, found 0/)
})

test('rejects substring matches, unknown paths and non-candidate fixtures', () => {
  assert.throws(() => selectFixtures('alpha.lean', inventory), /not in the pinned Lean inventory/)
  assert.throws(() => selectFixtures('tests/elab/beta.lean', inventory), /no theorem candidates/)
  assert.throws(() => selectFixtures('../tests/elab/alpha.lean', inventory), /invalid repository-relative/)
  const ambiguous = { rows: [...inventory.rows, { file: 'tests/elab/alpha.lean-extra', candidates: [[3, 'theorem']] }] }
  assert.throws(() => selectFixtures('tests/elab/alpha.lean', ambiguous), /match exactly one inventory entry/)
})

test('rejects empty, duplicate and oversized selections', () => {
  assert.throws(() => selectFixtures('', inventory), /at least one/)
  assert.throws(() => selectFixtures('tests/elab/alpha.lean\ntests/elab/alpha.lean', inventory), /unique/)
  assert.throws(() => selectFixtures('a\nb', inventory, 1), /at most 1/)
})
