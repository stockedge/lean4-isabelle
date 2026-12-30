import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {relative, resolve, sep, delimiter} from 'node:path'
import {execFileSync, spawnSync} from 'node:child_process'
import {rewriteSurveyExamples} from './survey-provenance.mjs'

const build = resolve('build/native-bv-statement')
const driver = resolve('build/driver')
mkdirSync(build, {recursive: true})
mkdirSync(driver, {recursive: true})
const modulePath = resolve(driver, 'Bridge.olean')
const launcher = resolve(driver, 'Launch.lean')
const compile = spawnSync('lean', ['-o', modulePath, 'Bridge.lean'], {encoding: 'utf8', maxBuffer: 8_000_000})
assert.equal(compile.status, 0, compile.stderr || 'Bridge.lean must compile')
writeFileSync(launcher, 'import Bridge\n')

const upstreamDir = existsSync(resolve('upstream')) ? resolve('upstream') : resolve('../upstream')
const sourcePath = resolve(upstreamDir, 'tests/elab/bv_minmax.lean')
const upstreamCommit = execFileSync('git', ['-C', upstreamDir, 'rev-parse', 'HEAD'], {encoding: 'utf8'}).trim()
assert.equal(upstreamCommit, '6be762c4573d467cf3159beda61a8e74cc269a36',
  'native statement proof must use the pinned upstream source')
const source = readFileSync(sourcePath, 'utf8')
const sourceBlobHash = execFileSync('git', ['-C', upstreamDir, 'hash-object', sourcePath], {encoding: 'utf8'}).trim()
const committedSourceBlob = execFileSync('git', ['-C', upstreamDir, 'rev-parse', 'HEAD:tests/elab/bv_minmax.lean'],
  {encoding: 'utf8'}).trim()
assert.equal(sourceBlobHash, committedSourceBlob, 'the tested source must equal its pinned upstream blob')
assert.equal(sourceBlobHash, 'eaa61090959b5550419dcf6568783b41c23446a7', 'unexpected upstream fixture blob')
const sourceLines = source.split(/\r?\n/)
const exampleLines = sourceLines.flatMap((line, index) => /^\s*example\b/.test(line) ? [index + 1] : [])
assert.equal(exampleLines.length, 22, 'pinned upstream bv_minmax must contain 22 examples')
const rewrittenPath = resolve(build, 'bv_minmax.lean')
writeFileSync(rewrittenPath, rewriteSurveyExamples(source, exampleLines.map(line => [line, 'example'])))
const manifest = resolve(build, 'lines')
writeFileSync(manifest, exampleLines.join(','))
const theoryPath = resolve(build, 'Replay.thy')
const logPath = resolve(build, 'bridge.log')
const env = {...process.env, LEAN_PATH: [driver, process.env.LEAN_PATH].filter(Boolean).join(delimiter)}
const render = spawnSync('lean', ['--run', launcher, '--statement-replay', rewrittenPath, theoryPath, manifest], {
  env, encoding: 'utf8', maxBuffer: 8_000_000
})
writeFileSync(logPath, `${render.stdout ?? ''}${render.stderr ?? ''}`)
assert.equal(render.status, 0, render.stderr || 'statement-only Bridge replay must render')

const log = readFileSync(logPath, 'utf8')
const theory = readFileSync(theoryPath, 'utf8')
const candidates = [...log.matchAll(/^STATEMENT-CANDIDATE (\d+) (\S+) (statement_repro\d+)$/gm)]
const rejected = [...log.matchAll(/^REJECT axiom (\S+) forbidden axiom (\S+)$/gm)]
const axRows = [...log.matchAll(/^STATEMENT-AXIOMS (\S+) (.*)$/gm)]
assert.equal(candidates.length, 22, 'all upstream examples must be classified for statement-only reproof')
assert.equal(rejected.length, 22, 'the source bv_decide axiom must remain rejected for every statement')
assert.equal(axRows.length, 22, 'all source declarations need an auditable untrusted-axiom inventory')
assert.equal(log.split(/\r?\n/).filter(line => /^l\d+ /.test(line)).length, 0,
  'independent reproofs must not enter ordinary theorem mappings')
const candidatesBySource = [...candidates].sort((a, b) => Number(a[1]) - Number(b[1]))
const candidateNames = candidatesBySource.map(([, , name]) => name)
assert.deepEqual(candidateNames,
  Array.from({length: 22}, (_, i) => `_private.ReplayInput.0.SurveyExample${i + 1}`),
  'source example order must map bijectively to exact generated declaration names')
assert.deepEqual(candidates.map(([, , , lemma]) => lemma).sort(),
  Array.from({length: 22}, (_, i) => `statement_repro${i}`).sort(),
  'every generated theorem ID must map exactly once')
assert.deepEqual(candidatesBySource.map(([, line]) => Number(line)), exampleLines,
  'source line mapping must match the pinned upstream file')
assert.deepEqual(rejected.map(([, name]) => name).sort(), [...candidateNames].sort(),
  'each candidate must have exactly its own source axiom rejection')
assert.ok(rejected.every(([, , ax]) => /\._native\.bv_decide\.ax_/.test(ax)),
  'only generated native bv_decide axiom rejections are expected')
assert.deepEqual(axRows.map(([, name]) => name).sort(), [...candidateNames].sort(),
  'axiom inventories must be associated with the same declarations')
const axiomInventory = axRows.map(([, declaration, raw]) => ({declaration, axioms: raw ? raw.split(',') : []}))
assert.ok(axiomInventory.every(row => row.axioms.length > 0 && row.axioms.every(ax =>
  ax.startsWith(`${row.declaration}._native.bv_decide.ax_`))),
  'every source proof must expose only its own generated bv_decide axiom')
assert.equal((theory.match(/^lemma statement_repro\d+:/gm) ?? []).length, 22)

const ordinaryPath = resolve(build, 'OrdinaryReplay.thy')
const ordinary = spawnSync('lean', ['--run', launcher, '--survey', rewrittenPath, ordinaryPath, manifest], {
  env, encoding: 'utf8', maxBuffer: 8_000_000
})
const ordinaryLog = `${ordinary.stdout ?? ''}${ordinary.stderr ?? ''}`
assert.equal(ordinary.error, undefined, `ordinary upstream survey did not execute: ${ordinary.error}`)
assert.notEqual(ordinary.status, 0, 'ordinary upstream survey must retain its no-mappings failure')
assert.equal(ordinaryLog.split(/\r?\n/).filter(line => /^REJECT axiom /.test(line)).length, 22,
  'ordinary survey must continue rejecting every native source proof')
assert.equal(ordinaryLog.split(/\r?\n/).filter(line => /^l\d+ /.test(line)).length, 0,
  'ordinary survey must grant no mappings to native source proofs')
assert.doesNotMatch(ordinaryLog, /STATEMENT-CANDIDATE/)
assert.match(ordinaryLog, /no named theorems/, 'ordinary survey must report the expected all-rejected outcome')
writeFileSync(resolve(build, 'ordinary-survey.log'), ordinaryLog)

const sha256 = text => createHash('sha256').update(text, 'utf8').digest('hex')
const runIsabelle = (args, timeout) => {
  if (process.platform === 'win32') {
    const command = `isabelle.cmd ${args.join(' ')}`
    return spawnSync('cmd.exe', ['/d', '/s', '/c', command], {
      encoding: 'utf8', maxBuffer: 8_000_000, timeout
    })
  }
  return spawnSync('isabelle', args, {encoding: 'utf8', maxBuffer: 8_000_000, timeout})
}
const statements = candidates.map(([, sourceLine, declaration, lemma]) => {
  const escaped = lemma.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
  const match = theory.match(new RegExp(`^lemma ${escaped}: "([^"\\r\\n]*)"$`, 'm'))
  assert.ok(match, `missing generated statement for ${declaration}`)
  if (['SurveyExample6', 'SurveyExample11', 'SurveyExample17', 'SurveyExample22']
      .some(suffix => declaration.endsWith(suffix))) {
    assert.match(match[1], /2 \^ 32/, `${declaration} must include the 32-bit platform case`)
    assert.match(match[1], /2 \^ 64/, `${declaration} must include the 64-bit platform case`)
    assert.doesNotMatch(match[1], /bridge_platform_bits/)
  }
  const strictCheck = `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${lemma}}) then () else error "oracle dependency: ${lemma}"\\<close>`
  assert.ok(theory.split(/\r?\n/).includes(strictCheck), `missing exact strict oracle check for ${lemma}`)
  return {sourceLine: Number(sourceLine), declaration, lemma, holStatementSha256: sha256(match[1])}
})

const root = `session NativeBvStatement = HOL + theories Replay\n`
writeFileSync(resolve(build, 'ROOT'), root)
const sessionDir = relative(process.cwd(), build).replaceAll(sep, '/')
const verify = runIsabelle(['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', sessionDir,
  'NativeBvStatement'], 300_000)
writeFileSync(resolve(build, 'isabelle-positive.log'), `${verify.stdout ?? ''}\n${verify.stderr ?? ''}`)
assert.equal(verify.error, undefined, `Isabelle positive verification did not run: ${verify.error}`)
assert.equal(verify.status, 0, `${verify.stdout}\n${verify.stderr}`)
assert.match(`${verify.stdout}\n${verify.stderr}`, /Finished NativeBvStatement/,
  'positive Isabelle session must finish and be reported by name')

const customSource = resolve('CustomMinInstanceFixture.lean')
const customLines = resolve(build, 'custom-lines')
writeFileSync(customLines, '4')
const customOut = spawnSync('lean', ['--run', launcher, '--statement-replay', customSource,
  resolve(build, 'CustomMin.thy'), customLines], {
  env, encoding: 'utf8', maxBuffer: 2_000_000
})
const customLog = `${customOut.stdout ?? ''}${customOut.stderr ?? ''}`
assert.equal(customOut.error, undefined, `custom-instance Lean check did not execute: ${customOut.error}`)
assert.notEqual(customOut.status, 0, 'custom Min instance must not be accepted for statement replay')
assert.match(customLog, /no named theorems/, 'custom-instance rejection must be the expected empty replay')
assert.doesNotMatch(customLog, /STATEMENT-CANDIDATE/)
writeFileSync(resolve(build, 'custom-instance.log'), customLog)
const customOrdinary = spawnSync('lean', ['--run', launcher, '--survey', customSource,
  resolve(build, 'CustomOrdinary.thy'), customLines], {env, encoding: 'utf8', maxBuffer: 2_000_000})
const customOrdinaryLog = `${customOrdinary.stdout ?? ''}${customOrdinary.stderr ?? ''}`
assert.equal(customOrdinary.error, undefined, `ordinary custom-instance check did not execute: ${customOrdinary.error}`)
assert.notEqual(customOrdinary.status, 0, 'ordinary renderer must reject the custom Min dictionary')
assert.match(customOrdinaryLog, /REJECT unsupported custom_min_instance_commutative/,
  'custom Min dictionary must fail the ordinary standard-instance gate')
writeFileSync(resolve(build, 'custom-instance-ordinary.log'), customOrdinaryLog)

const guardFixture = resolve('NativeBvGuardNegativeFixture.lean')
const guardManifest = resolve(build, 'guard-negative-lines')
writeFileSync(guardManifest, '3,9')
const guardOut = spawnSync('lean', ['--run', launcher, '--statement-replay', guardFixture,
  resolve(build, 'GuardNegative.thy'), guardManifest], {env, encoding: 'utf8', maxBuffer: 2_000_000})
const guardLog = `${guardOut.stdout ?? ''}${guardOut.stderr ?? ''}`
assert.equal(guardOut.error, undefined, `negative guard fixture did not execute: ${guardOut.error}`)
assert.notEqual(guardOut.status, 0, 'negative guard fixture must produce no statement replay')
assert.match(guardLog, /no named theorems/)
assert.match(guardLog, /REJECT axiom .*shifted_min_operands.*_native\.bv_decide\.ax_/,
  'non-variable min operands must remain rejected')
assert.match(guardLog, /REJECT axiom forged_min forbidden axiom forged_min\._native\.bv_decide\.ax_fake/,
  'forged nonnumeric native axiom names must remain rejected')
assert.doesNotMatch(guardLog, /STATEMENT-CANDIDATE/)
writeFileSync(resolve(build, 'negative-guards.log'), guardLog)

const mutatedDir = resolve('build/native-bv-statement-mutated')
mkdirSync(mutatedDir, {recursive: true})
const mutated = theory.replace(/^(lemma statement_repro0: )"[^"\r\n]*"/m, '$1"False"')
assert.notEqual(mutated, theory, 'the mutation fixture must alter the proved statement')
assert.match(mutated, /^lemma statement_repro0: "False"$/m, 'mutation must target the exact generated proposition')
writeFileSync(resolve(mutatedDir, 'Replay.thy'), mutated)
writeFileSync(resolve(mutatedDir, 'ROOT'), 'session NativeBvStatementMutated = HOL + theories Replay\n')
const mutatedSessionDir = relative(process.cwd(), mutatedDir).replaceAll(sep, '/')
const mutatedCheck = runIsabelle(['build', '-c', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-d', mutatedSessionDir,
  'NativeBvStatementMutated'], 300_000)
const mutatedLog = `${mutatedCheck.stdout ?? ''}\n${mutatedCheck.stderr ?? ''}`
writeFileSync(resolve(build, 'isabelle-mutated.log'), mutatedLog)
assert.equal(mutatedCheck.error, undefined, `mutated Isabelle run did not execute: ${mutatedCheck.error}`)
assert.notEqual(mutatedCheck.status, 0, 'a false mutated statement must fail Isabelle verification')
assert.match(mutatedLog, /NativeBvStatementMutated/, 'failure must belong to the exact mutated session')
assert.match(mutatedLog, /Failed to finish proof|Failed to apply initial proof method/,
  'mutation must fail while proving the false proposition')
assert.doesNotMatch(mutatedLog, /Timeout|timed out|No such file|Unable to load/, 'tool failures are not mutation evidence')

const report = {
  mode: 'statement-only native bv_decide reproof',
  sourceFile: 'upstream/tests/elab/bv_minmax.lean',
  upstreamCommit,
  sourceFileSha256: sha256(source),
  sourceBlobHash,
  sourceProofUsed: false,
  ordinaryMappings: [],
  rejectedSourceAxioms: rejected.map(([, name, ax]) => ({declaration: name, axiom: ax})),
  sourceAxiomInventory: axiomInventory,
  independentlyVerifiedStatements: statements,
  mutatedStatementRejected: true
}
writeFileSync(resolve(build, 'statement-reproof.json'), `${JSON.stringify(report, null, 2)}\n`)
process.stdout.write(`Verified ${statements.length} independent statements; preserved ${rejected.length} source axiom rejections.\n`)
