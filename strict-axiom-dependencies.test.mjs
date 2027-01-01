import test from 'node:test'
import assert from 'node:assert/strict'
import {classifyStrictAxiomDependency,summarizeStrictAxiomDependencies} from './strict-axiom-dependencies.mjs'

test('axiom dependencies are classified from an exact fail-closed builtin list',()=>{
  assert.equal(classifyStrictAxiomDependency('sorryAx'),'sorryAx')
  assert.equal(classifyStrictAxiomDependency('propext'),'builtin')
  assert.equal(classifyStrictAxiomDependency('Classical.choice'),'builtin')
  assert.equal(classifyStrictAxiomDependency('Quot.sound'),'builtin')
  assert.equal(classifyStrictAxiomDependency('SurveyExample._native.bv_decide.ax_1'),'custom')
  assert.equal(classifyStrictAxiomDependency(''),'unknown')
  assert.equal(classifyStrictAxiomDependency('   '),'unknown')
  assert.equal(classifyStrictAxiomDependency(undefined),'unknown')
})

test('origin summary preserves each raw axiom name and rejects no marker kinds',()=>{
  const summary=summarizeStrictAxiomDependencies([
    {reason:'axiom-dependency',deps:['propext','Classical.choice','sorryAx','customAxiom']},
    {reason:'axiom-use-mismatch',deps:['propext']},
    {reason:'unsupported-proof',deps:['ignored']},
    {reason:'axiom-dependency',deps:null},
    {reason:'axiom-use-mismatch',deps:[]}
  ])
  assert.deepEqual(summary.markerCounts,{'axiom-dependency':2,'axiom-use-mismatch':2})
  assert.deepEqual(summary.categories.builtin,{references:3,
    byReason:{'axiom-dependency':2,'axiom-use-mismatch':1},names:{'Classical.choice':1,propext:2}})
  assert.deepEqual(summary.categories.sorryAx,{references:1,
    byReason:{'axiom-dependency':1,'axiom-use-mismatch':0},names:{sorryAx:1}})
  assert.deepEqual(summary.categories.custom,{references:1,
    byReason:{'axiom-dependency':1,'axiom-use-mismatch':0},names:{customAxiom:1}})
  assert.deepEqual(summary.categories.unknown,{references:2,
    byReason:{'axiom-dependency':1,'axiom-use-mismatch':1},
    names:{'<empty dependency list>':1,'<missing dependency list>':1}})
})

test('prototype property axiom names are counted as ordinary names',()=>{
  const summary=summarizeStrictAxiomDependencies([{reason:'axiom-dependency',
    deps:['constructor','__proto__','toString','   ']}])
  assert.deepEqual(summary.categories.custom.names,Object.fromEntries([
    ['constructor',1],['__proto__',1],['toString',1]]))
  assert.deepEqual(summary.categories.unknown.names,{'<invalid dependency name>':1})
  assert.equal(summary.categories.custom.references,3)
  assert.equal(summary.categories.unknown.references,1)
})
