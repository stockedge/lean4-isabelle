import {copyFileSync, mkdirSync, rmSync, writeFileSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'

const file = 'implicitReducibilityForDSimprocs.lean'
const src = execFileSync('curl',['-fsSL','--retry','3',
  'https://raw.githubusercontent.com/leanprover/lean4/v4.37.1/tests/elab/'+file])
assert.equal(createHash('sha1').update('blob '+src.length+'\0').update(src).digest('hex'),
  '568837ec04bd5643454f11964ee635582dd7d849')
for (const [name,first,last,expected,dir,ref] of [
  ['Fin',154,183,26,'build/fins/','FinReference'],
  ['BitVec',71,128,53,'build/bv/','BVReference']
]) {
  mkdirSync(dir,{recursive:true})
  const lines = src.toString().split(/\r?\n/)
  // Retain upstream imports and reducibility settings, then the complete section.
  const section = lines.slice(first-1,last)
  assert.equal(section[0],'section '+name)
  assert.equal(section.at(-1),'end '+name)
  const input = [...lines.slice(0,62),...section].join('\n')
  writeFileSync(dir+'Original.lean',input)
  execFileSync('lean',[dir+'Original.lean'],{stdio:'inherit'})
  let count=0
  const named=input.replace(/^example\b/gm,()=> 'theorem t'+String(++count).padStart(2,'0'))
  assert.equal(count,expected)
  writeFileSync(dir+'Examples.lean',named)
  rmSync(dir+'Replay.thy',{force:true})
  const log=execFileSync('lean',['--run','Bridge.lean',dir+'Examples.lean',dir+'Replay.thy'],{encoding:'utf8'})
  const entries=[...log.matchAll(/^l(\d+) (t\d+) #\[.*\] true\r?$/gm)]
  assert.equal(entries.length,count)
  entries.forEach(([,id,name],i)=>{
    assert.equal(+id,i)
    assert.equal(name,'t'+String(i+1).padStart(2,'0'))
  })
  copyFileSync(ref+'.thy',dir+ref+'.thy')
  writeFileSync(dir+'ROOT','session Lean'+name+'Replay = HOL + theories '+ref+'\n')
  execFileSync('isabelle',['build','-o','threads=1','-o','quick_and_dirty=false','-o','timeout=100','-D',dir],
    {stdio:'inherit',shell:process.platform==='win32',env:{...process.env,_JAVA_OPTIONS:'-Xms64m -Xmx512m -XX:ActiveProcessorCount=2'}})
  console.log('PASS: all '+count+' '+name+' examples with guided scripts and reference propositions')
}
