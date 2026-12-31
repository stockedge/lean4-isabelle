import assert from 'node:assert/strict'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { execFileSync, spawnSync } from 'node:child_process'

const dir = 'build/category'
mkdirSync(dir, { recursive: true })
const source = readFileSync('CategoryRegression.lean', 'utf8')
const sourceLine = (text, name) => {
  const lines = text.split(/\r?\n/)
  const index = lines.findIndex(line => line.startsWith(`theorem ${name} `))
  assert.notEqual(index, -1, `missing fixture theorem ${name}`)
  return index + 1
}
const renameGeneratedTheory = (path, name) => {
  const generated = readFileSync(path, 'utf8')
  assert.match(generated, /^theory Replay imports /,
    `${path} must have the fixed Bridge theory header before renaming`)
  const renamed = generated.replace(/^theory Replay imports /, `theory ${name} imports `)
  assert.notEqual(renamed, generated, `${path} header replacement must be anchored and effective`)
  writeFileSync(path, renamed)
}
const manifest = [
  'category_id_left', 'category_object_refl', 'category_pair', 'category_interleaved', 'category_swapped'
].map(name => sourceLine(source, name)).join(',')
writeFileSync(`${dir}/manifest.txt`, manifest)

const bridgeLog = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryRegression.lean',
  `${dir}/Replay.thy`, `${dir}/manifest.txt`
], { encoding: 'utf8' })
assert.match(bridgeLog, new RegExp(`^SOURCE ${sourceLine(source, 'category_id_left')} category_id_left$`, 'm'))
assert.match(bridgeLog, new RegExp(`^l0 category_id_left `, 'm'))
assert.match(bridgeLog, new RegExp(`^SOURCE ${sourceLine(source, 'category_pair')} category_pair$`, 'm'))
for (const name of ['category_pair', 'category_interleaved', 'category_swapped']) {
  assert.match(bridgeLog, new RegExp(`^l\\d+ ${name} `, 'm'),
    `${name} must retain its distinct category law premises`)
}

const theory = readFileSync(`${dir}/Replay.thy`, 'utf8')
assert.equal((theory.match(/^lemma l\d+:/gm) ?? []).length, 5)
const reflId = bridgeLog.match(/^l(\d+) category_object_refl /m)?.[1]
assert.ok(reflId, 'theorem with one retained object binder must be emitted')
const reflStart = theory.indexOf(`lemma l${reflId}:`)
assert.notEqual(reflStart, -1, 'mapped object reflexivity lemma must exist in the theory')
const reflTail = theory.slice(reflStart)
const reflBoundary = reflTail.search(/\r?\n(?=^ML\s|^lemma l\d+:|^end$)/m)
const reflBlock = reflBoundary < 0 ? reflTail : reflTail.slice(0, reflBoundary)
assert.match(reflBlock, /^lemma l\d+:[^\r\n]*\r?\n  apply \(rule impI\)\+\r?\n  apply \(rule allI\)\r?\n  apply \(rule impI\)\r?\n  apply \(rule refl \| simp\)\r?\n  done$/,
  'category and carrier binders must be removed while the object binder remains')
assert.match(theory, /bridge_category_hom0 x2 x3/,
  'typed morphisms must retain an explicit Hom X Y set')
assert.match(theory, /fst x\d+\) = x2.*fst \(snd x\d+\)\) = x3/s,
  'morphisms must retain source and target tags')
assert.match(theory, /\(snd \(snd x\d+\)\) \\<in> bridge_category_hom0 x2 x3/,
  'an empty Hom fiber must make its typed quantifier vacuous')
assert.match(theory, /bridge_category_comp0 x2 x2 x3/)
assert.match(theory, /bridge_category_id0 x2/)
assert.match(theory, /bridge_category_comp0 w y z \(bridge_category_comp0 w x y f g\) h = bridge_category_comp0 w x z f \(bridge_category_comp0 x y z g h\)/,
  'direct Category classes must retain their verified associativity law')
assert.match(theory, /bridge_category_comp1 w y z \(bridge_category_comp1 w x y f g\) h = bridge_category_comp1 w x z f \(bridge_category_comp1 x y z g h\)/,
  'second direct Category dictionary must retain its own associativity law')
for (const id of [0, 1]) {
  assert.match(theory, new RegExp(`bridge_category_hom${id} `),
    `category dictionaries must preserve Hom tag ${id}`)
  assert.match(theory, new RegExp(`bridge_category_id${id} `),
    `category dictionaries must preserve identity tag ${id}`)
}
assert.match(theory, /by \(\(rule impI\)\+;/,
  'the generated category-law premise must be discharged before source-guided introductions')

const autoParamSource = readFileSync('CategoryAutoParamRegression.lean', 'utf8')
writeFileSync(`${dir}/autoParam-manifest.txt`, String(sourceLine(autoParamSource, 'category_autoParam_id_left')))
const autoParamLog = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryAutoParamRegression.lean',
  `${dir}/AutoParam.thy`, `${dir}/autoParam-manifest.txt`
], { encoding: 'utf8' })
renameGeneratedTheory(`${dir}/AutoParam.thy`, 'AutoParam')
assert.match(autoParamLog, /^l0 category_autoParam_id_left /m,
  'kernel-transparent autoParam law fields must retain the exact identity equation')
assert.doesNotMatch(autoParamLog, /unsupported CategoryTheory\.Category source shape/)
const autoParamTheory = readFileSync(`${dir}/AutoParam.thy`, 'utf8')
assert.match(autoParamTheory, /bridge_category_comp0 x2 x2 x3/)
assert.match(autoParamTheory, /bridge_category_id0 x2/)

const inheritedSource = readFileSync('CategoryInheritedRegression.lean', 'utf8')
writeFileSync(`${dir}/inherited-manifest.txt`, [
  'category_inherited_id_left', 'category_inherited_nested_comp_refl'
].map(name => sourceLine(inheritedSource, name)).join(','))
const inheritedLog = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryInheritedRegression.lean',
  `${dir}/Inherited.thy`, `${dir}/inherited-manifest.txt`
], { encoding: 'utf8' })
renameGeneratedTheory(`${dir}/Inherited.thy`, 'Inherited')
assert.match(inheritedLog, /^l0 category_inherited_id_left /m,
  'inherited Quiver and CategoryStruct projections must map to the guarded category model')
assert.match(inheritedLog, /^l1 category_inherited_nested_comp_refl /m,
  'nested inherited compositions without an assoc field must still translate when reflexive')
assert.doesNotMatch(inheritedLog, /unsupported CategoryTheory\.Category source shape/)
const inheritedTheory = readFileSync(`${dir}/Inherited.thy`, 'utf8')
assert.match(inheritedTheory, /bridge_category_comp0 x2 x2 x3/)
assert.match(inheritedTheory, /bridge_category_id0 x2/)
assert.doesNotMatch(inheritedTheory, /bridge_category_comp0 w y z \(bridge_category_comp0 w x y f g\) h = bridge_category_comp0 w x z f \(bridge_category_comp0 x y z g h\)/,
  'nested compositions in a three-field inherited class must not gain an unprovided assoc premise')

const inheritedAssocSource = readFileSync('CategoryInheritedAssocRegression.lean', 'utf8')
writeFileSync(`${dir}/inherited-assoc-manifest.txt`, String(sourceLine(inheritedAssocSource, 'category_inherited_assoc')))
const inheritedAssocLog = execFileSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryInheritedAssocRegression.lean',
  `${dir}/InheritedAssoc.thy`, `${dir}/inherited-assoc-manifest.txt`
], { encoding: 'utf8' })
renameGeneratedTheory(`${dir}/InheritedAssoc.thy`, 'InheritedAssoc')
assert.match(inheritedAssocLog, /^l0 category_inherited_assoc /m,
  'the verified four-field inherited Category shape must translate composition associativity')
assert.doesNotMatch(inheritedAssocLog, /unsupported CategoryTheory\.Category source shape/)
const inheritedAssocTheory = readFileSync(`${dir}/InheritedAssoc.thy`, 'utf8')
assert.match(inheritedAssocTheory,
  /bridge_category_comp0 w y z \(bridge_category_comp0 w x y f g\) h = bridge_category_comp0 w x z f \(bridge_category_comp0 x y z g h\)/,
  'nested compositions must carry the verified associativity premise')

const inheritedMalformedSource = readFileSync('CategoryInheritedMalformedRegression.lean', 'utf8')
writeFileSync(`${dir}/inherited-malformed-manifest.txt`, String(sourceLine(inheritedMalformedSource, 'malformed_inherited_category')))
const inheritedMalformed = spawnSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryInheritedMalformedRegression.lean',
  `${dir}/InheritedMalformed.thy`, `${dir}/inherited-malformed-manifest.txt`
], { encoding: 'utf8' })
const inheritedMalformedLog = `${inheritedMalformed.stdout ?? ''}${inheritedMalformed.stderr ?? ''}`
assert.notEqual(inheritedMalformed.status, 0,
  'an inherited Category with a weakened comp_id field must fail closed')
assert.match(inheritedMalformedLog,
  /^REJECT unsupported malformed_inherited_category unsupported CategoryTheory\.Category source shape/m,
  'the otherwise identical malformed inherited fixture must be rejected by the verified law-shape gate')

const inheritedAssocMalformedSource = readFileSync('CategoryInheritedAssocMalformedRegression.lean', 'utf8')
writeFileSync(`${dir}/inherited-assoc-malformed-manifest.txt`,
  String(sourceLine(inheritedAssocMalformedSource, 'malformed_inherited_assoc')))
const inheritedAssocMalformed = spawnSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryInheritedAssocMalformedRegression.lean',
  `${dir}/InheritedAssocMalformed.thy`, `${dir}/inherited-assoc-malformed-manifest.txt`
], { encoding: 'utf8' })
const inheritedAssocMalformedLog = `${inheritedAssocMalformed.stdout ?? ''}${inheritedAssocMalformed.stderr ?? ''}`
assert.notEqual(inheritedAssocMalformed.status, 0,
  'an inherited Category with a weakened assoc field must fail closed')
assert.match(inheritedAssocMalformedLog,
  /^REJECT unsupported malformed_inherited_assoc unsupported CategoryTheory\.Category source shape/m,
  'the inherited assoc law shape must be verified before translating a theorem')

const malformedSource = readFileSync('CategoryMalformedRegression.lean', 'utf8')
writeFileSync(`${dir}/malformed-manifest.txt`, String(sourceLine(malformedSource, 'malformed_category')))
const malformed = spawnSync('lean', [
  '--run', 'Bridge.lean', '--survey', 'CategoryMalformedRegression.lean',
  `${dir}/Malformed.thy`, `${dir}/malformed-manifest.txt`
], { encoding: 'utf8' })
const malformedLog = `${malformed.stdout ?? ''}${malformed.stderr ?? ''}`
assert.notEqual(malformed.status, 0, 'same-named Category with weakened comp_id must fail closed')
assert.match(malformedLog, /^REJECT .*malformed_category/m)

writeFileSync(`${dir}/ROOT`, 'session CategoryReplay = HOL +\n  theories\n    Replay\n    AutoParam\n    Inherited\n    InheritedAssoc\n')
for (const name of ['Replay', 'AutoParam', 'Inherited', 'InheritedAssoc']) {
  const generatedTheory = readFileSync(`${dir}/${name}.thy`, 'utf8')
  assert.match(generatedTheory, new RegExp(`^theory ${name} imports `, 'm'),
    `${name}.thy must declare the name referenced by the Isabelle session ROOT`)
}
execFileSync('isabelle', [
  'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=60', '-D', dir
], { encoding: 'utf8', stdio: 'inherit', shell: process.platform === 'win32' })
console.log('category encoding: direct, autoParam, inherited identity and associativity theories passed')
