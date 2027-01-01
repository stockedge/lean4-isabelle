import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {parseStrictProofMarkers} from './strict-proof-markers.mjs'
import {splitStrictProofTheory} from './strict-proof-split.mjs'

const outDir='build/string-reflexivity/'
mkdirSync(outDir,{recursive:true})
const fixture='StringReflexivityFixture.lean'
const source=readFileSync(fixture,'utf8')
const rows=source.split(/\r?\n/)
const entries=rows.flatMap((line,index)=>{
  const match=line.match(/^theorem ([A-Za-z0-9_]+)/)
  return match?[{name:match[1],line:index+1}]:[]
})
assert.equal(entries.length,16,'the required String regression fixture must contain 16 exact cases')
const theory=join(outDir,'Replay.thy'),manifest=join(outDir,'lines.csv')
writeFileSync(manifest,entries.map(entry=>entry.line).join(','))
const bridge=process.env.STRICT_PROOF_BRIDGE||'Bridge.lean'
const log=execFileSync('lean',['--run',bridge,'--survey-strict-proof-terms',fixture,theory,manifest],
  {encoding:'utf8',maxBuffer:16*1024*1024})
writeFileSync(join(outDir,'bridge.log'),log)
const generated=readFileSync(theory,'utf8')
const markers=parseStrictProofMarkers(generated)
const plan=splitStrictProofTheory(generated)
const accepted=markers.accepted.map(({name})=>name).sort()
const certified=plan.certificates.map(({name,formula,proof})=>{
  assert.match(formula,/^SCStringEq /,`${name} must be checked as String equality`)
  assert.match(proof,/SCStringRefl \(SCStringLiteral \[/,`${name} must have a checked String reflexivity proof`)
  return name
}).sort()
assert.deepEqual(accepted,entries.map(({name})=>name).sort(),'all 16 source proofs must be accepted')
assert.deepEqual(certified,entries.map(({name})=>name).sort(),'all 16 must carry exact source certificates')

writeFileSync(join(outDir,'ROOT'),'session StringReflexivity = HOL +\n  theories\n    Replay\n')
const replay=execFileSync('isabelle',['build','-o','quick_and_dirty=false','-D',outDir],
  {encoding:'utf8',maxBuffer:16*1024*1024})
writeFileSync(join(outDir,'isabelle.log'),replay)
console.log(`Checked ${certified.length} exact String reflexivity certificates with Lean and Isabelle`)
