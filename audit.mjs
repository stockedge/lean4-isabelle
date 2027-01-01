// Inventory only. Line matches are deliberately not counted as checked proofs.
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {writeFileSync,mkdirSync} from 'node:fs'
import {readPinnedFixturesBytes} from './fixture.mjs'
import {codeLines,exitLine} from './declaration-audit.mjs'
import {guardedDiagnosticCases} from './survey-provenance.mjs'
const root=process.argv[2]
if(!root) throw Error('usage: node audit.mjs /path/to/lean4')
const git=(...args)=>execFileSync('git',['-C',root,...args],{encoding:'utf8',maxBuffer:16*1024*1024})
const commit=git('rev-parse','HEAD').trim()
if(commit!=='6be762c4573d467cf3159beda61a8e74cc269a36') throw Error('expected Lean 4.37.1')
const files=git('ls-files','-z','tests','doc/examples').split('\0').filter(p=>p.endsWith('.lean'))
const pinnedSources=readPinnedFixturesBytes(root,files,commit)
const sha=bytes=>createHash('sha256').update(bytes).digest('hex')
const rows=[]
for(const file of files){
  const sourceBytes=pinnedSources.get(file)
  if(!sourceBytes)throw Error('missing pinned source bytes: '+file)
  const text=sourceBytes.toString('utf8')
  const lines=codeLines(text)
  const candidates=[]
  for(const [i,line] of lines.entries()){
    const match=line.match(/^\s*(?:@\[.*?\]\s*)?(?:(?:private|public|protected|noncomputable|local|unsafe)\s+)*(theorem|lemma|example)\b/)
    if(match) candidates.push([i+1,match[1]])
  }
  rows.push({file,sourceSha256:sha(sourceBytes),candidates,exitLine:exitLine(text),guardedDiagnostics:guardedDiagnosticCases(text,candidates),
    possibleHole:/\b(sorry|admit)\b/.test(text),possibleAxiom:/^\s*axiom\b/m.test(text)})
}
const count=rs=>({files:rs.length,withCandidates:rs.filter(r=>r.candidates.length).length,
  declarations:rs.reduce((n,r)=>n+r.candidates.length,0),
  possibleHoles:rs.filter(r=>r.candidates.length&&r.possibleHole).length,
  possibleAxioms:rs.filter(r=>r.candidates.length&&r.possibleAxiom).length})
const summary={commit,all:count(rows),elab:count(rows.filter(r=>r.file.startsWith('tests/elab/')))}
mkdirSync('build',{recursive:true})
writeFileSync('build/inventory.json',JSON.stringify({summary,rows}))
console.log(JSON.stringify(summary,null,2))
