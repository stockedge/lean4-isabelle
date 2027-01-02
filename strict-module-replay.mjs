import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {mkdirSync,readFileSync,rmSync,writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {resolve} from 'node:path'
import {assertAcceptedEvidence,assertOracleGuard,sourceMarkerMatches} from './strict-proof-evidence.mjs'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'

const upstream=process.env.UPSTREAM_ROOT
assert.ok(upstream,'UPSTREAM_ROOT must point at the pinned Lean checkout')
const relative='tests/elab/grind_eq_bwd.lean'
const sourcePath=resolve(upstream,relative)
const source=readFileSync(sourcePath,'utf8')
const sourceLines=source.split(/\r?\n/)
const sourceCandidates=[[2,'theorem']]
assert.match(sourceLines[1],/^theorem dummy\b/,'pinned module fixture moved from line 2')
const outDir='build/strict-module-replay'
mkdirSync(outDir,{recursive:true})
const theoryPath=resolve(outDir,'Replay.thy')
const linesPath=resolve(outDir,'lines.csv')
const rootPath=resolve(outDir,'ROOT')
const replayLogPath=resolve(outDir,'isabelle.log')
rmSync(theoryPath,{force:true})
rmSync(rootPath,{force:true})
rmSync(replayLogPath,{force:true})
writeFileSync(linesPath,'2')
const log=execFileSync('lean',['--run','Bridge.lean','--survey-strict-proof-terms',sourcePath,theoryPath,linesPath],
  {encoding:'utf8',env:process.env})
writeFileSync(resolve(outDir,'bridge.log'),log)
const theory=readFileSync(theoryPath,'utf8')
assert.match(theory,/\(\* PROOF_TERM_SELFTEST_REJECT "invalid-mutation" /,
  'strict mutation self-check did not complete')
const markers=parseStrictProofMarkers(theory)
assert.equal(markers.accepted.length,1,'module fixture must emit exactly one accepted theorem')
const accepted=markers.accepted[0]
assert.equal(accepted.line,2)
assert.equal(accepted.name.endsWith('.dummy'),true)
assert.ok(/^_private\.ReplayInput\.\d+\.dummy$/.test(accepted.name),
  'module theorem did not preserve Lean module-private name')
assert.equal(sourceMarkerMatches({marker:accepted,candidates:sourceCandidates,sourceText:source}),true)
assert.equal(markers.rejected.length,0,'module fixture unexpectedly rejected its theorem')
const withoutEnd=theory.replace(/\nend\s*$/,'\n')
const blocks=withoutEnd.split(/(?=^lemma l\d+:)/m).slice(1)
const block=blocks.find(text=>text.startsWith(`lemma ${accepted.lemma}:`))?.trimEnd()
assert.ok(block,'accepted module theorem is absent from generated theory')
accepted.bodySha256=createHash('sha256').update(block).digest('hex')
assertAcceptedEvidence({accepted,sourceCandidates,sourceText:source,block,sourceTheory:theory})
assertOracleGuard(accepted.lemma,block)
writeFileSync(theoryPath,theory)
writeFileSync(resolve(outDir,'ROOT'),'session StrictModuleReplay = HOL + theories Replay\n')
const replayLog=execFileSync('isabelle',['build','-c','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=480','-D',outDir],
  {encoding:'utf8',timeout:540_000,shell:process.platform==='win32',env:{...process.env,
    _JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
writeFileSync(replayLogPath,replayLog)
assert.match(replayLog,/Finished StrictModuleReplay\b/,'Isabelle did not finish StrictModuleReplay')
console.log(`PASS: ${relative}:2 -> ${accepted.name} ${accepted.lemma}; mutation self-check and Isabelle replay`)
