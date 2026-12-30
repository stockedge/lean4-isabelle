import test from 'node:test'
import assert from 'node:assert/strict'
import { buildParserInventory, exitPosition, parserRowsFromText } from './parser-inventory.mjs'

const commit = '6be762c4573d467cf3159beda61a8e74cc269a36'

function fixtureInventory(rows) { return { summary: { commit }, rows } }
function parsed(file, candidates) { return { file, status: 'parsed', parseErrorCount: 0, parseErrors: [], parserCandidates: candidates } }

test('adds wrapped and same-line declarations by multiplicity without changing legacy candidates', () => {
  const inventory = fixtureInventory([{ file: 'tests/elab/a.lean', candidates: [[2, 'example']] }])
  const source = 'def x := 1\nexample : True := True.intro theorem wrapped : True := True.intro\n'
  const report = buildParserInventory({ inventory, parserRows: [parsed('tests/elab/a.lean', [
    { line: 2, column: 0, kind: 'example' }, { line: 2, column: 31, kind: 'theorem' }
  ])], readSource: () => source })
  assert.deepEqual(report.additions, [{ id: 'ParserAdd0', file: 'tests/elab/a.lean', line: 2, column: 31, kind: 'theorem' }])
  assert.deepEqual(inventory.rows[0].candidates, [[2, 'example']])
  assert.equal(report.legacyDeclarations, 1)
})

test('keeps parse errors, negative fixtures, and post-#exit declarations separate', () => {
  const rows = [
    { file: 'tests/elab/b.lean', candidates: [] },
    { file: 'tests/elab_fail/c.lean', candidates: [] },
    { file: 'tests/elab/d.lean', candidates: [[1, 'theorem'], [3, 'example']] }
  ]
  const parserRows = [
    { ...parsed(rows[0].file, [{ line: 2, column: 0, kind: 'theorem' }]), status: 'parse-error', parseErrorCount: 1,
      parseErrors: [{ line: 3, message: 'unsupported syntax' }] },
    parsed(rows[1].file, [{ line: 1, column: 0, kind: 'example' }]),
    parsed(rows[2].file, [{ line: 1, column: 0, kind: 'theorem' }, { line: 3, column: 0, kind: 'example' }])
  ]
  const sources = new Map([
    [rows[0].file, 'theorem before : True := True.intro\nunknown syntax'],
    [rows[1].file, 'example : False := by contradiction'],
    [rows[2].file, 'theorem before : True := True.intro\n#exit\nexample : True := True.intro']
  ])
  const report = buildParserInventory({ inventory: fixtureInventory(rows), parserRows, readSource: file => sources.get(file) })
  assert.equal(report.additions.length, 0)
  assert.equal(report.unresolved.length, 1)
  assert.equal(report.excludedNegative.length, 1)
  assert.equal(report.unreachable.length, 1)
  assert.equal(report.unreachable[0].reason, 'after-#exit')
  assert.equal(report.unreachable[0].origin, 'legacy-inventory')
  assert.deepEqual(report.unreachable[0].parserCandidate, { line: 3, column: 0, kind: 'example' })
})

test('does not collapse same-line duplicates and reports unmatched legacy inventory separately', () => {
  const inventory = fixtureInventory([{ file: 'tests/elab/a.lean', candidates: [[1, 'theorem'], [1, 'theorem'], [2, 'example']] }])
  const report = buildParserInventory({ inventory, parserRows: [parsed('tests/elab/a.lean', [
    { line: 1, column: 0, kind: 'theorem' }
  ])], readSource: () => 'theorem only : True := True.intro\n' })
  assert.equal(report.additions.length, 0)
  assert.deepEqual(report.legacyUnmatched, [
    { file: 'tests/elab/a.lean', line: 1, kind: 'theorem', count: 1, reason: 'legacy-regex-candidate-not-found-by-parser' },
    { file: 'tests/elab/a.lean', line: 2, kind: 'example', count: 1, reason: 'legacy-regex-candidate-not-found-by-parser' }
  ])
})

test('recognizes #exit only in uncommented source and reads full report or JSONL', () => {
  assert.equal(exitPosition('/- #exit -/\ntheorem x : True := True.intro'), null)
  assert.deepEqual(exitPosition('-- #exit\n#exit'), { line: 2, column: 0 })
  const row = parsed('tests/elab/a.lean', [])
  assert.deepEqual(parserRowsFromText(JSON.stringify(row) + '\n'), [row])
  assert.deepEqual(parserRowsFromText(JSON.stringify({ results: [row] })), [row])
  assert.deepEqual(parserRowsFromText(JSON.stringify({ results: [row] }, null, 2)), [row])
})

test('rejects incomplete or duplicate parser manifests', () => {
  const inventory = fixtureInventory([{ file: 'tests/elab/a.lean', candidates: [] }])
  assert.throws(() => buildParserInventory({ inventory, parserRows: [], readSource: () => '' }), /file counts differ/)
  assert.throws(() => buildParserInventory({ inventory, parserRows: [parsed('tests/elab/a.lean', []), parsed('tests/elab/a.lean', [])], readSource: () => '' }), /duplicate or invalid/)
})
