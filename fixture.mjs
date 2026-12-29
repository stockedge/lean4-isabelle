import {lstatSync,readFileSync,readlinkSync} from 'node:fs'
import {dirname,resolve} from 'node:path'

// All three .lean symlinks tracked under tests and doc/examples at the
// pinned Lean commit. Git with core.symlinks=false writes the link text.
const links=new Map([
  ['tests/compile_bench/rbmap_checkpoint2.lean','rbmap_checkpoint.lean'],
  ['tests/elab_bench/big_omega_MT.lean','big_omega.lean'],
  ['tests/elab_bench/iterators.lean','../compile_bench/iterators.lean']
])
export function readFixture(root,file){
  const path=resolve(root,file)
  const target=links.get(file)
  if(!target)return readFileSync(path,'utf8')
  const actual=lstatSync(path).isSymbolicLink()?readlinkSync(path):readFileSync(path,'utf8')
  if(actual.replaceAll('\\','/')!==target)throw Error('unexpected fixture link: '+file)
  return readFileSync(resolve(dirname(path),target),'utf8')
}
