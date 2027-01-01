import {lstatSync,readFileSync,readlinkSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {dirname,relative,resolve} from 'node:path'

// All three .lean symlinks tracked under tests and doc/examples at the
// pinned Lean commit. Git with core.symlinks=false writes the link text.
const links=new Map([
  ['tests/compile_bench/rbmap_checkpoint2.lean','rbmap_checkpoint.lean'],
  ['tests/elab_bench/big_omega_MT.lean','big_omega.lean'],
  ['tests/elab_bench/iterators.lean','../compile_bench/iterators.lean']
])
export function readFixtureBytes(root,file){
  const path=resolve(root,file)
  const target=links.get(file)
  if(!target)return readFileSync(path)
  const actual=lstatSync(path).isSymbolicLink()?readlinkSync(path):readFileSync(path,'utf8')
  if(actual.replaceAll('\\','/')!==target)throw Error('unexpected fixture link: '+file)
  return readFileSync(resolve(dirname(path),target))
}
export function readPinnedFixturesBytes(root,files,commit){
  if(typeof commit!=='string'||!/^([a-f0-9]{40}|[a-f0-9]{64})$/.test(commit))
    throw Error('invalid pinned fixture commit')
  const specs=files.map(file=>{
    const path=resolve(root,file)
    const target=links.get(file)
    const sourcePath=target?resolve(dirname(path),target):path
    const gitPath=relative(resolve(root),sourcePath).replaceAll('\\','/')
    if(!gitPath||gitPath==='..'||gitPath.startsWith('../')||gitPath.startsWith('/')||/[\x00-\x1f]/.test(gitPath))
      throw Error('invalid pinned fixture path: '+file)
    return {file,gitPath}
  })
  if(specs.length===0)return new Map()
  const tree=execFileSync('git',['-C',root,'ls-tree','-r','-z','--full-tree',commit],
    {maxBuffer:64*1024*1024})
  const blobs=new Map()
  for(const record of tree.toString('utf8').split('\0')){
    if(!record)continue
    const tab=record.indexOf('\t')
    if(tab<0)throw Error('malformed pinned Git tree record')
    const [mode,type,oid]=record.slice(0,tab).split(' ')
    if(type==='blob'&&/^[a-f0-9]{40,64}$/.test(oid))blobs.set(record.slice(tab+1),oid)
  }
  const oids=specs.map(({file,gitPath})=>{
    const oid=blobs.get(gitPath)
    if(!oid)throw Error('pinned fixture is missing from Git tree: '+file)
    return oid
  })
  const output=execFileSync('git',['-C',root,'cat-file','--batch'],
    {input:Buffer.from(oids.join('\n')+'\n','ascii'),maxBuffer:512*1024*1024})
  const result=new Map()
  let offset=0
  for(let index=0;index<files.length;index++){
    const headerEnd=output.indexOf(0x0a,offset)
    if(headerEnd<0)throw Error('truncated pinned fixture batch header')
    const header=output.subarray(offset,headerEnd).toString('utf8').split(' ')
    if(header.length!==3||header[1]!=='blob'||!/^\d+$/.test(header[2]))
      throw Error('pinned fixture is missing or is not a blob: '+files[index])
    const byteLength=Number(header[2])
    const contentStart=headerEnd+1,contentEnd=contentStart+byteLength
    if(!Number.isSafeInteger(byteLength)||contentEnd>=output.length||output[contentEnd]!==0x0a)
      throw Error('truncated pinned fixture content: '+files[index])
    result.set(files[index],Buffer.from(output.subarray(contentStart,contentEnd)))
    offset=contentEnd+1
  }
  if(offset!==output.length)throw Error('unexpected trailing pinned fixture batch data')
  return result
}
export function readPinnedFixtureBytes(root,file,commit){
  const bytes=readPinnedFixturesBytes(root,[file],commit).get(file)
  if(!bytes)throw Error('missing pinned fixture: '+file)
  return bytes
}
export function readFixture(root,file){
  return readFixtureBytes(root,file).toString('utf8')
}
