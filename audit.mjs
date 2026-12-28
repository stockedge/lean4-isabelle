// Inventory only. Line matches are deliberately not counted as checked proofs.
import {execFileSync} from 'node:child_process'
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {join} from 'node:path'
const root=process.argv[2]
if(!root) throw Error('usage: node audit.mjs /path/to/lean4')
const git=(...args)=>execFileSync('git',['-C',root,...args],{encoding:'utf8',maxBuffer:16*1024*1024})
const commit=git('rev-parse','HEAD').trim()
if(commit!=='6be762c4573d467cf3159beda61a8e74cc269a36') throw Error('expected Lean 4.37.1')
const files=git('ls-files','-z','tests','doc/examples').split('\0').filter(p=>p.endsWith('.lean'))
// Skip nested Lean block comments while retaining original source positions.
// Strings and quoted identifiers can contain comment delimiters.
function codeLines(text) {
  let depth=0, quote='', hashes=''
  return text.split(/\r?\n/).map(line=>{
    let code=''
    for(let i=0;i<line.length;){
      const c=line[i], pair=line.slice(i,i+2)
      if(quote){
        if(quote==='"' && c==='\\'){i+=2;continue}
        if(line.startsWith(quote,i)){i+=quote.length;quote='';continue}
        i++;continue
      }
      if(pair==='/-'){depth++;i+=2;continue}
      if(depth){
        if(pair==='-/'){depth--;i+=2;code+=' '}
        else i++
        continue
      }
      if(pair==='--') break
      const raw=c==='r' && line.slice(i).match(/^r(#+)"/)
      if(raw){hashes=raw[1];quote='"'+hashes;i+=raw[0].length;code+='X';continue}
      if(c==='"'||c==='«'){quote=c==='«'?'»':'"';code+='X';i++;continue}
      if(c==="'" && line[i+2]==="'"){code+='X';i+=3;continue}
      code+=c;i++
    }
    return code
  })
}
const rows=[]
for(const file of files){
  const text=readFileSync(join(root,file),'utf8')
  const lines=codeLines(text)
  const candidates=[]
  for(const [i,line] of lines.entries()){
    const match=line.match(/^\s*(?:@\[.*?\]\s*)?(?:(?:private|public|protected|noncomputable|local|unsafe)\s+)*(theorem|lemma|example)\b/)
    if(match) candidates.push([i+1,match[1]])
  }
  rows.push({file,candidates,possibleHole:/\b(sorry|admit)\b/.test(text),possibleAxiom:/^\s*axiom\b/m.test(text)})
}
const count=rs=>({files:rs.length,withCandidates:rs.filter(r=>r.candidates.length).length,
  declarations:rs.reduce((n,r)=>n+r.candidates.length,0),
  possibleHoles:rs.filter(r=>r.candidates.length&&r.possibleHole).length,
  possibleAxioms:rs.filter(r=>r.candidates.length&&r.possibleAxiom).length})
const summary={commit,all:count(rows),elab:count(rows.filter(r=>r.file.startsWith('tests/elab/')))}
mkdirSync('build',{recursive:true})
writeFileSync('build/inventory.json',JSON.stringify({summary,rows}))
console.log(JSON.stringify(summary,null,2))
