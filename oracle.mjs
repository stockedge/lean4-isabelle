// Exercise the actual generated checks against a transitive oracle dependency.
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'

const dir='build/oracle-test'
mkdirSync(dir,{recursive:true})
const audit=readFileSync('build/indexed/Replay.thy','utf8').split('\n')
  .find(line=>line.includes('Thm_Deps.all_oracles @{thms l0 range_0_0}'))
assert.ok(audit,'missing grouped dependency audit')
writeFileSync(dir+'/ROOT','session OracleNegative = HOL + theories Replay\n')
// Both statements are true. Only the range proof depends on eval.
writeFileSync(dir+'/Replay.thy',[
  'theory Replay imports Main begin',
  'lemma helper: "(3::nat) + 4 = 7" by eval',
  'lemma l0: "True" by simp',
  'lemma range_0_0: "(3::nat) + 4 = 7" by (rule helper)',
  audit,'end',''
].join('\n'))
const p=spawnSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=90','-D',dir],
  {encoding:'utf8',shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
assert.ok(p.status && (p.stdout+p.stderr).includes('oracle dependency: l0'),p.stdout+p.stderr)
console.log('PASS: rejected indirect oracle dependency in range proof')
