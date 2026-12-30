import test from 'node:test'
import assert from 'node:assert/strict'
import {mkdtempSync,writeFileSync,readFileSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join,resolve} from 'node:path'
import {spawnSync} from 'node:child_process'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'
import {buildParserCoverage} from './parser-coverage.mjs'

const commit='6be762c4573d467cf3159beda61a8e74cc269a36'
const runId='52730000001-1'
const legacyHash='1'.repeat(64), additionsHash='2'.repeat(64)
const parserHash='3'.repeat(64)
const baselineCandidate={id:'ParserAdd0',file:'tests/elab/a.lean',line:2,column:10,kind:'example',parserProvenance:'complete-parser-row'}
const partialCandidate={id:'ParserPartialAdd0',file:'tests/elab/b.lean',line:4,column:10,kind:'example',parserProvenance:'partial-parse-error-ast'}
const group=(line, status='oracle-checked')=>({line,parserCandidateCount:1,additiveCount:1,sourceCount:1,
  proofCount:status==='oracle-checked'?1:0,rejectedCount:status==='contains-rejected-source'?1:0,
  programCount:0,lineGroupStatus:status})
function report(cohort,candidate,{verified=true,status='batch-checked',lineGroupStatus='oracle-checked'}={}){
  return {commit,cohort,runId,inventorySha256:additionsHash,isabellePassed:true,
    totals:{additions:1,verifiedAdditions:verified?1:0},results:[{id:`${cohort}-${candidate.id}`,file:candidate.file,
      status,additions:[candidate],oracleChecked:true,oracleGuards:{ok:true,guarded:['l0']},statementCount:1,
      lineGroups:[group(candidate.line,lineGroupStatus)]}]}
}
function input(){
  const a={...baselineCandidate},p={...partialCandidate}
  return {legacyInventory:{summary:{commit},rows:[
    {file:a.file,candidates:[[1,'theorem']]},{file:p.file,candidates:[[1,'theorem']]}
  ]},additionsInventory:{commit,source:'additive-parser-inventory',runId,legacyInventorySha256:legacyHash,parserAuditSha256:parserHash,
    legacyDeclarations:2,totals:{additions:1,partialAdditions:1},additions:[a],partialAdditions:[p],parserFiles:[
      {file:a.file,sourceAudit:'parsed',candidates:[{line:a.line,column:a.column,kind:a.kind}]},
      {file:p.file,sourceAudit:'partial-unknown-tactic-error',candidates:[{line:p.line,column:p.column,kind:p.kind}]}
    ],unresolved:[],recoveredParseErrors:[],excludedNegative:[],unreachable:[],legacyUnmatched:[]},
    baselineReport:report('baseline',a),partialReport:report('partial',p),
    legacyInventorySha256:legacyHash,parserAuditSha256:parserHash,additionsSha256:additionsHash}
}

test('coverage binds both additive cohorts to one inventory and counts each source once',()=>{
  const coverage=buildParserCoverage(input())
  assert.equal(coverage.additive.total,2)
  assert.equal(coverage.additive.verified,2)
  assert.equal(coverage.gate.ok,true)
  assert.equal(coverage.runId,runId)
  assert.equal(coverage.parserAuditSha256,parserHash)
  assert.deepEqual(coverage.candidates.map(row=>row.id),['ParserAdd0','ParserPartialAdd0'])
  assert.equal(Object.hasOwn(coverage,'totalLegacyPlusAdditive'),false)
})

test('coverage keeps rejected sorry-like source lines unverified',()=>{
  const data=input()
  data.partialReport=report('partial',data.additionsInventory.partialAdditions[0],
    {verified:false,status:'partial-checked',lineGroupStatus:'contains-rejected-source'})
  const coverage=buildParserCoverage(data)
  assert.equal(coverage.additive.total,2)
  assert.equal(coverage.additive.verified,1)
  assert.equal(coverage.gate.ok,false)
  assert.equal(coverage.candidates[1].lineGroupStatus,'contains-rejected-source')
  assert.equal(coverage.candidates[1].oracleChecked,false)
})

test('coverage rejects stale inventories, duplicate sites, overlap, and forged oracle groups',()=>{
  const stale=input();stale.additionsSha256='3'.repeat(64)
  assert.throws(()=>buildParserCoverage(stale),/exact additive inventory/)
  const staleParser=input();staleParser.parserAuditSha256='4'.repeat(64)
  assert.throws(()=>buildParserCoverage(staleParser),/exact parser audit/)
  const duplicate=input();duplicate.additionsInventory.partialAdditions=[{...partialCandidate,file:baselineCandidate.file,line:baselineCandidate.line,column:baselineCandidate.column,kind:baselineCandidate.kind}]
  assert.throws(()=>buildParserCoverage(duplicate),/overlaps legacy source|baseline and partial candidates overlap/)
  const forged=input();forged.baselineReport.isabellePassed=false
  assert.throws(()=>buildParserCoverage(forged),/lacks whole-theory Isabelle oracle evidence/)
  const mixed=input();mixed.partialReport.runId='52730000002-1'
  assert.throws(()=>buildParserCoverage(mixed),/different survey executions/)
  const zero=input();zero.baselineReport.results[0].lineGroups[0].sourceCount=0
  assert.throws(()=>buildParserCoverage(zero),/oracle-checked line group is inconsistent/)
  const repeated=input();repeated.baselineReport.results[0].oracleGuards.guarded=['l0','l0']
  repeated.baselineReport.results[0].statementCount=2
  assert.throws(()=>buildParserCoverage(repeated),/lacks whole-theory Isabelle oracle evidence/)
})

test('coverage CLI accepts six file paths and writes a same-run report',t=>{
  const dir=mkdtempSync(join(tmpdir(),'parser-coverage-cli-'))
  t.after(()=>rmSync(dir,{recursive:true,force:true}))
  const data=input(),hash=bytes=>createHash('sha256').update(bytes).digest('hex')
  const legacyBytes=Buffer.from(JSON.stringify(data.legacyInventory)),auditBytes=Buffer.from(JSON.stringify({commit}))
  data.additionsInventory.legacyInventorySha256=hash(legacyBytes)
  data.additionsInventory.parserAuditSha256=hash(auditBytes)
  const additionsBytes=Buffer.from(JSON.stringify(data.additionsInventory))
  data.baselineReport.inventorySha256=hash(additionsBytes)
  data.partialReport.inventorySha256=hash(additionsBytes)
  const files=[['legacy.json',legacyBytes],['audit.json',auditBytes],['additions.json',additionsBytes],
    ['baseline.json',Buffer.from(JSON.stringify(data.baselineReport))],['partial.json',Buffer.from(JSON.stringify(data.partialReport))]]
  for(const [name,bytes] of files)writeFileSync(join(dir,name),bytes)
  const output=join(dir,'coverage.json')
  const cli=spawnSync(process.execPath,[fileURLToPath(new URL('./parser-coverage.mjs',import.meta.url)),
    ...files.map(([name])=>join(dir,name)),output],{encoding:'utf8'})
  assert.equal(cli.status,0,cli.stderr||cli.stdout)
  assert.equal(JSON.parse(readFileSync(output,'utf8')).additive.verified,2)
})
