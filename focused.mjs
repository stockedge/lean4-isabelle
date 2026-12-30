#!/usr/bin/env node
import { readFileSync, writeFileSync, mkdirSync, rmSync, cpSync, existsSync } from 'node:fs'
import { resolve, join, dirname } from 'node:path'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const pinnedCommit = '6be762c4573d467cf3159beda61a8e74cc269a36'

export function selectFixtures(input, inventory, limit = 10) {
  const paths = input.split(/\r?\n/).map(path => path.trim()).filter(Boolean)
  if (!paths.length) throw new Error('provide at least one exact fixture path')
  if (paths.length > limit) throw new Error(`at most ${limit} fixture paths are allowed`)
  if (new Set(paths).size !== paths.length) throw new Error('fixture paths must be unique')
  const byPath = new Map(inventory.rows.map(row => [row.file, row]))
  return paths.map(path => {
    if (path.includes('\\') || path.startsWith('/') || path.split('/').includes('..'))
      throw new Error(`invalid repository-relative fixture path: ${path}`)
    const row = byPath.get(path)
    if (!row) throw new Error(`fixture path is not in the pinned Lean inventory: ${path}`)
    if (!row.candidates?.length) throw new Error(`fixture has no theorem candidates: ${path}`)
    return row
  })
}

function writeFailure(root, message) {
  mkdirSync(root, { recursive: true })
  writeFileSync(join(root, 'failure.json'), JSON.stringify({ error: message }, null, 2) + '\n')
}

function run(command, args, cwd, env = process.env) {
  return spawnSync(command, args, { cwd, env, encoding: 'utf8', maxBuffer: 8_000_000 })
}

function resultCounts(resultsText) {
  const counts = {}
  for (const line of resultsText.split(/\r?\n/).filter(Boolean)) {
    try {
      const record = JSON.parse(line)
      counts[record.status] = (counts[record.status] ?? 0) + 1
    } catch { /* preserve malformed result evidence; report.mjs will reject it */ }
  }
  return counts
}

function copySurveyOutput(destination) {
  const source = join(here, 'build', 'survey')
  if (existsSync(source)) cpSync(source, join(destination, 'survey'), { recursive: true, force: true })
}

function validateFixtureArtifact(artifactDir, inventory) {
  const reportRoot = join(artifactDir, 'report-input')
  for (let shard = 0; shard < 4; shard++) {
    const dir = join(reportRoot, `survey-${shard}`)
    mkdirSync(join(dir, 'survey'), { recursive: true })
    writeFileSync(join(dir, 'inventory.json'), JSON.stringify(inventory))
    if (shard === 0) {
      const source = join(artifactDir, 'survey')
      if (existsSync(source)) cpSync(source, join(dir, 'survey'), { recursive: true, force: true })
    }
    const resultsPath = join(dir, 'survey', 'results.jsonl')
    if (!existsSync(resultsPath)) writeFileSync(resultsPath, '')
    if (!existsSync(join(dir, 'survey', 'summary.json')))
      writeFileSync(join(dir, 'survey', 'summary.json'), JSON.stringify(shard === 0 ? resultCounts(readFileSync(resultsPath, 'utf8')) : {}) + '\n')
  }
  const scratch = join(artifactDir, 'report-tmp')
  mkdirSync(scratch, { recursive: true })
  const reportPath = join(here, 'report.mjs')
  const check = run(process.execPath, [reportPath, reportRoot, '--require-oracles'], scratch)
  const log = (check.stdout ?? '') + '\n' + (check.stderr ?? '')
  writeFileSync(join(artifactDir, 'oracle-validation.log'), log)
  rmSync(scratch, { recursive: true, force: true })
  return { ok: check.status === 0, status: check.status, error: check.error?.message }
}

export function runFocused({ fixtureInput, repo = here, upstream = join(repo, 'upstream') }) {
  const outputRoot = join(repo, 'build', 'focused')
  rmSync(outputRoot, { recursive: true, force: true })
  mkdirSync(outputRoot, { recursive: true })
  const fullInventoryPath = join(repo, 'build', 'inventory.json')
  const audit = run(process.execPath, [join(repo, 'audit.mjs'), upstream], repo)
  writeFileSync(join(outputRoot, 'audit.log'), (audit.stdout ?? '') + '\n' + (audit.stderr ?? ''))
  if (audit.status !== 0) throw new Error(`inventory audit failed: ${audit.error?.message ?? audit.stderr ?? audit.stdout}`)

  const fullInventory = JSON.parse(readFileSync(fullInventoryPath, 'utf8'))
  if (fullInventory.summary?.commit !== pinnedCommit) throw new Error('inventory is not the pinned Lean upstream commit')
  const selected = selectFixtures(fixtureInput, fullInventory)
  writeFileSync(join(outputRoot, 'inventory.full.json'), JSON.stringify(fullInventory, null, 2) + '\n')
  const outcomes = []
  let failed = false
  for (const [index, row] of selected.entries()) {
    const id = `${String(index + 1).padStart(2, '0')}-${createHash('sha256').update(row.file).digest('hex').slice(0, 12)}`
    const artifactDir = join(outputRoot, id)
    mkdirSync(artifactDir, { recursive: true })
    const focusedInventory = { summary: fullInventory.summary, rows: [row] }
    writeFileSync(join(artifactDir, 'fixture.json'), JSON.stringify({ path: row.file, commit: fullInventory.summary.commit, candidates: row.candidates }, null, 2) + '\n')
    rmSync(join(repo, 'build', 'survey'), { recursive: true, force: true })
    writeFileSync(fullInventoryPath, JSON.stringify(focusedInventory))
    const survey = run(process.execPath, [join(repo, 'survey.mjs'), upstream], repo)
    writeFileSync(join(artifactDir, 'runner.log'), (survey.stdout ?? '') + '\n' + (survey.stderr ?? '') + (survey.error ? `\n${survey.error.message}\n` : ''))
    copySurveyOutput(artifactDir)
    let oracleValidation = { ok: false, status: null, error: 'survey did not run successfully' }
    if (existsSync(join(artifactDir, 'survey', 'results.jsonl')))
      oracleValidation = validateFixtureArtifact(artifactDir, focusedInventory)
    const ok = survey.status === 0 && oracleValidation.ok
    outcomes.push({ path: row.file, directory: id, surveyStatus: survey.status, oracleValidation, ok })
    if (!ok) failed = true
  }
  writeFileSync(join(outputRoot, 'summary.json'), JSON.stringify({ commit: pinnedCommit, outcomes }, null, 2) + '\n')
  writeFileSync(fullInventoryPath, JSON.stringify(fullInventory))
  rmSync(join(repo, 'build', 'survey'), { recursive: true, force: true })
  return { ok: !failed, outcomes }
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    const result = runFocused({ fixtureInput: process.env.FOCUSED_FIXTURE_PATHS ?? '' })
    if (!result.ok) process.exitCode = 1
  } catch (error) {
    writeFailure(join(here, 'build', 'focused'), error.message)
    process.stderr.write(`${error.message}\n`)
    process.exitCode = 1
  }
}
