import { readFileSync, writeFileSync, mkdirSync, statSync, rmSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import assert from 'node:assert/strict'

const dir='build/sharing'
mkdirSync(dir,{recursive:true})
const src=execFileSync('curl',['-fsSL','--retry','3','https://raw.githubusercontent.com/leanprover/lean4/v4.37.1/tests/elab/sym_dsimp_15938.lean'])
assert.equal(createHash('sha1').update('blob '+src.length+'\0').update(src).digest('hex'),'a68a1c8277ca3472ecff7e883a9859c0f89f6739')
const file=dir+'/Input.lean'
const thy=dir+'/Replay.thy'
rmSync(thy,{force:true})
writeFileSync(file,src)
execFileSync('lean',[file],{stdio:'inherit'})
writeFileSync(file,src.toString().replace(/^example\b/m,'theorem sharedGoal'))
execFileSync('lean',['--run','Bridge.lean',file,thy],{stdio:'inherit'})
assert.ok(statSync(thy).size < 16384,'sharing was lost in translated theory')
const text=readFileSync(thy,'utf8')
assert.equal((text.match(/^lemma l\d+:/gm)||[]).length,2)
assert.equal((text.match(/\(let /g)||[]).length,12)
writeFileSync(dir+'/ROOT','session SharingReplay = HOL + theories Replay\n')
execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=90','-D',dir],{stdio:'inherit',shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
console.log('PASS: #15938, two checked theorems, twelve preserved bindings')
