import test from 'node:test'
import assert from 'node:assert/strict'
import { mkdtempSync, mkdirSync, writeFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

const commit = '6be762c4573d467cf3159beda61a8e74cc269a36'
const rows = [
  { file: 'a.lean', candidates: [[4, 'theorem']] },
  { file: 'b.lean', candidates: [[7, 'example']] },
  { file: 'c.lean', candidates: [[8, 'theorem']] },
  { file: 'd.lean', candidates: [[2, 'theorem']] }
]

function setup(root, shards) {
  const inventory = JSON.stringify({ summary: { commit }, rows })
  for (let shard = 0; shard < shards; shard++) {
    const dir = join(root, `survey-${shard}`)
    mkdirSync(join(dir, 'survey'), { recursive: true })
    writeFileSync(join(dir, 'inventory.json'), inventory)
    const records = rows.filter((_, index) => index % shards === shard).map(row => ({
      file: row.file, status: 'unsupported', possibleDeclarations: row.candidates.length,
      mapping: [], missing: [], rejected: [], sources: [], programs: []
    }))
    writeFileSync(join(dir, 'survey', 'results.jsonl'), records.map(record => JSON.stringify(record)).join('\n') + (records.length ? '\n' : ''))
    writeFileSync(join(dir, 'survey', 'summary.json'), JSON.stringify(records.reduce((summary, record) => {
      summary[record.status] = (summary[record.status] ?? 0) + 1
      return summary
    }, {})))
  }
}

function runReport(root, cwd) {
  return spawnSync(process.execPath, [fileURLToPath(new URL('./report.mjs', import.meta.url)), root], { cwd, encoding: 'utf8' })
}

test('report accepts complete four, eight, and sixteen shard artifacts', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  for (const shards of [4, 8, 16]) {
    const root = join(dir, `run-${shards}`), cwd = join(dir, `out-${shards}`)
    mkdirSync(root); mkdirSync(cwd)
    setup(root, shards)
    const result = runReport(root, cwd)
    assert.equal(result.status, 0, result.stderr || result.stdout)
    assert.match(result.stdout, /unsupported: 4/)
  }
})

test('report rejects a missing shard and a mismatched shard summary', t => {
  const dir = mkdtempSync(join(tmpdir(), 'survey-report-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const missingRoot = join(dir, 'missing'), missingCwd = join(dir, 'missing-out')
  mkdirSync(missingRoot); mkdirSync(missingCwd)
  setup(missingRoot, 16)
  rmSync(join(missingRoot, 'survey-15'), { recursive: true })
  const missing = runReport(missingRoot, missingCwd)
  assert.notEqual(missing.status, 0)

  const summaryRoot = join(dir, 'summary'), summaryCwd = join(dir, 'summary-out')
  mkdirSync(summaryRoot); mkdirSync(summaryCwd)
  setup(summaryRoot, 16)
  writeFileSync(join(summaryRoot, 'survey-0', 'survey', 'summary.json'), '{}')
  const summary = runReport(summaryRoot, summaryCwd)
  assert.notEqual(summary.status, 0)
})
