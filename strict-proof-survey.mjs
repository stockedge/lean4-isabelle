import assert from 'node:assert/strict'
import {existsSync,readFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {resolve} from 'node:path'

const upstream=process.argv[2]
if(!upstream)throw Error('usage: node strict-proof-survey.mjs UPSTREAM [focused-file ...]')
const focusedFiles=process.argv.slice(3)
assert.equal(new Set(focusedFiles).size,focusedFiles.length,'duplicate focused file')
const inventory=JSON.parse(readFileSync('build/inventory.json','utf8'))
for(const file of focusedFiles){
  assert.ok(inventory.rows.some(row=>row.file===file&&row.candidates.length),`not an inventory candidate: ${file}`)
}
const env={...process.env,STRICT_PROOF_TERMS:'1'}
if(focusedFiles.length)env.STRICT_PROOF_FILES=focusedFiles.join('\n')
else delete env.STRICT_PROOF_FILES
const run=spawnSync(process.execPath,[resolve('survey.mjs'),upstream],{stdio:'inherit',env})
if(run.error)throw run.error
const summary=resolve('build/proof-term-survey/survey/summary.json')
if(!existsSync(summary))throw Error(`strict survey produced no summary (exit ${run.status})`)
if(run.status!==0)console.error('strict translation coverage is incomplete; report rows remain uncredited')
