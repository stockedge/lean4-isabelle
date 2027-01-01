import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {readFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {resolve} from 'node:path'

export const pinnedLeanPreludeSource={
  toolchain:'leanprover/lean4:v4.37.1',
  sourcePath:'src/lean/Init/Prelude.lean',
  sourceSha256:'c8102596290e511d31a472269b032fc8146d6523f2111e6bde5ff11942892841'
}

export function inspectInstalledLeanPrelude({lean=process.env.LEAN_BIN||'lean',projectRoot=process.cwd()}={}){
  const declaredToolchain=readFileSync(resolve(projectRoot,'lean-toolchain'),'utf8').trim()
  assert.equal(declaredToolchain,pinnedLeanPreludeSource.toolchain,'wrong project Lean toolchain pin')
  const versionResult=spawnSync(lean,['--version'],{encoding:'utf8',timeout:30000})
  if(versionResult.error)throw versionResult.error
  assert.equal(versionResult.status,0,`Lean --version failed: ${versionResult.stderr||''}`)
  const binaryVersion=(versionResult.stdout.match(/Lean \(version ([^,\s]+)/)||[])[1]
  assert.equal(binaryVersion,'4.37.1','installed Lean binary differs from the project toolchain pin')
  const prefixResult=spawnSync(lean,['--print-prefix'],{encoding:'utf8',timeout:30000})
  if(prefixResult.error)throw prefixResult.error
  assert.equal(prefixResult.status,0,`Lean --print-prefix failed: ${prefixResult.stderr||''}`)
  const prefix=prefixResult.stdout.trim()
  assert.ok(prefix,'Lean --print-prefix returned an empty path')
  const sourceFile=resolve(prefix,'src','lean','Init','Prelude.lean')
  const sourceBytes=readFileSync(sourceFile)
  const observedSha256=createHash('sha256').update(sourceBytes).digest('hex')
  assert.equal(observedSha256,pinnedLeanPreludeSource.sourceSha256,
    'installed Init/Prelude.lean bytes differ from the pinned source')
  return {
    schema:'installed-lean-source-v1',
    toolchain:declaredToolchain,
    binaryVersion,
    sourcePath:pinnedLeanPreludeSource.sourcePath,
    observedSha256,
    pinnedSha256:pinnedLeanPreludeSource.sourceSha256,
    byteLength:sourceBytes.length
  }
}

export function assertInstalledLeanPreludeProvenance(provenance){
  assert.deepEqual(provenance&&Object.keys(provenance).sort(),
    ['binaryVersion','byteLength','observedSha256','pinnedSha256','schema','sourcePath','toolchain'].sort(),
    'missing or malformed installed Lean source provenance')
  assert.equal(provenance.schema,'installed-lean-source-v1')
  assert.equal(provenance.toolchain,pinnedLeanPreludeSource.toolchain)
  assert.equal(provenance.binaryVersion,'4.37.1')
  assert.equal(provenance.sourcePath,pinnedLeanPreludeSource.sourcePath)
  assert.equal(provenance.pinnedSha256,pinnedLeanPreludeSource.sourceSha256)
  assert.equal(provenance.observedSha256,pinnedLeanPreludeSource.sourceSha256,
    'installed Lean source bytes do not match the pinned Prelude source')
  assert.ok(Number.isSafeInteger(provenance.byteLength)&&provenance.byteLength>0,
    'invalid installed Lean source byte length')
  return provenance
}
