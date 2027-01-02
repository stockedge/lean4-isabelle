import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {splitStrictProofTheory} from './strict-proof-split.mjs'

const fixture='StrictModuleEqTransFixture.lean'
const source=readFileSync(fixture,'utf8')
const lineFor=name=>{
  const index=source.split(/\r?\n/).findIndex(line=>line.startsWith(`theorem ${name} `))
  assert.notEqual(index,-1,`missing module fixture theorem ${name}`)
  return index+1
}
const outDir=resolve('build/strict-module-eqtrans')
mkdirSync(outDir,{recursive:true})
const theoryPath=resolve(outDir,'Replay.thy')
const linesPath=resolve(outDir,'lines.csv')
writeFileSync(linesPath,[
  lineFor('strict_module_eq_trans'),
  lineFor('strict_module_fake_eq_trans')
].join(','))
const bridgeLog=execFileSync('lean',[
  '--run','Bridge.lean','--survey-strict-proof-terms',resolve(fixture),theoryPath,linesPath
],{encoding:'utf8',env:process.env})
writeFileSync(resolve(outDir,'bridge.log'),bridgeLog)
const theory=readFileSync(theoryPath,'utf8')
const markers=parseStrictProofMarkers(theory)
assert.equal(markers.accepted.length,1,'only the real Prelude equality theorem is accepted')
assert.equal(markers.rejected.length,1,'the fake same-signature theorem is rejected')
assert.equal(markers.accepted[0].name,'strict_module_eq_trans')
assert.equal(markers.rejected[0].name,'strict_module_fake_eq_trans')
assert.equal(markers.rejected[0].reason,'axiom-dependency')

const plan=splitStrictProofTheory(theory)
assert.equal(plan.certificates.length,1,'the real module proof has one exact source certificate')
const certificate=plan.certificates[0]
const recovered=certificate.dependencyEnvRawJson.find(item=>item?.name==='Eq.trans')
assert.ok(recovered,'the certificate carries Eq.trans private reimport evidence')
assert.equal(recovered.kind,'recovered')
assert.equal(recovered.sourceKind,'theorem')
assert.equal(recovered.publicKind,'axiom')
assert.equal(recovered.visibleOrigin,'Init.Prelude')
assert.equal(recovered.sourceOrigin,'Init.Prelude')
assert.equal(recovered.sourceImportMode,'OLeanLevel.private')
assert.equal(recovered.sourceVersion,'leanprover/lean4:v4.37.1')
assert.deepEqual(recovered.sourceDeclarationGroup,['Eq.trans'])

assert.ok(theory.includes('Init.Prelude'),'recovered payload must name the real Prelude origin')
const forgedOrigin=theory.replace('Init.Prelude','StrictFakePrelude')
assert.notEqual(forgedOrigin,theory,'the recovered-origin mutation must hit the encoded dependency payload')
assert.throws(()=>splitStrictProofTheory(forgedOrigin),
  /source certificate|dependency evidence|exact raw Lean|exported declaration type\/body evidence/,
  'a fake module origin cannot preserve certificate credit')

writeFileSync(resolve(outDir,'ROOT'),`session StrictModuleEqTrans = HOL +
  options [quick_and_dirty = false]
  theories Replay
`)
const replayLog=execFileSync('isabelle',[
  'build','-c','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=480','-D',outDir
],{encoding:'utf8',timeout:540_000,shell:process.platform==='win32',env:{...process.env,
  _JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
writeFileSync(resolve(outDir,'isabelle.log'),replayLog)
assert.match(replayLog,/Finished StrictModuleEqTrans\b/,'module equality certificate must replay cleanly in Isabelle')
console.log('PASS: module-mode Eq.trans reimport payload, fake dependency rejection, and Isabelle replay')
