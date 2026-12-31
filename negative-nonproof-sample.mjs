#!/usr/bin/env node
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { buildPinnedNegativeNonproofAudit, proofHoleDependenciesFromNegativeInventory,
  PINNED_COMMIT } from './pinned-negative-nonproof-audit.mjs'

const SAMPLE_FILE = 'tests/elab/4086.lean'
const SAMPLE_NAMES = new Map([
  ['natAbs_elim', 'theorem'],
  ['SurveyExample1', 'example'],
  ['SurveyExample2', 'example'],
  ['SurveyExample3', 'example']
])

function git(root, ...args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 }).trim()
}

export function buildPinned4086NegativeSample({ upstreamRoot, negativeInventory }) {
  const root = resolve(upstreamRoot)
  const commit = git(root, 'rev-parse', 'HEAD')
  if (commit !== PINNED_COMMIT) throw Error(`expected pinned Lean ${PINNED_COMMIT}, got ${commit}`)
  const source = readFileSync(resolve(root, SAMPLE_FILE), 'utf8')
  const dirty = git(root, 'status', '--porcelain', '--untracked-files=no', '--', SAMPLE_FILE)
  if (dirty) throw Error(`sample source is modified: ${dirty}`)

  const selected = negativeInventory.records.filter(row => row.file === SAMPLE_FILE && SAMPLE_NAMES.has(row.name))
  if (selected.length !== SAMPLE_NAMES.size || new Set(selected.map(row => row.name)).size !== SAMPLE_NAMES.size)
    throw Error('pinned negative inventory does not contain the complete exact sample set')
  const rows = selected.map(row => ({ line: row.line, kind: SAMPLE_NAMES.get(row.name) }))
    .sort((a, b) => a.line - b.line)
  const inventory = {
    summary: { commit, all: { files: 1, withCandidates: 1, declarations: rows.length } },
    rows: [{ file: SAMPLE_FILE, candidates: rows.map(row => [row.line, row.kind]) }]
  }
  const readSource = file => {
    if (file !== SAMPLE_FILE) throw Error(`sample source not in scope: ${file}`)
    return source
  }
  const proofHoleDependencies = proofHoleDependenciesFromNegativeInventory({
    inventory, negativeInventory, readSource
  })
  const report = buildPinnedNegativeNonproofAudit({ inventory, upstreamCommit: commit, readSource,
    proofHoleDependencies })
  return {
    ...report,
    sampleScope: 'four exact mapped declarations from tests/elab/4086.lean; this is not a full-inventory or coverage-gate input',
    evidenceGeneration: {
      sourcePath: SAMPLE_FILE,
      sourceSha256: createHash('sha256').update(source).digest('hex'),
      negativeInventoryRunId: negativeInventory.surveyRunId,
      negativeInventoryArtifactSha256: negativeInventory.surveyArtifactSha256,
      selectedDeclarations: selected.map(row => ({ name: row.name, line: row.line })).sort((a, b) => a.line - b.line),
      typedNonPropositionEvidenceUsed: false,
      fileLevelEvidenceUsed: false
    }
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, negativeInventoryPath, outputPath] = process.argv.slice(2)
    if (!upstreamRoot || !negativeInventoryPath || !outputPath)
      throw Error('usage: node negative-nonproof-sample.mjs <pinned-upstream-root> <negative-inventory.json> <output.json>')
    const negativeInventory = JSON.parse(readFileSync(resolve(negativeInventoryPath), 'utf8'))
    const report = buildPinned4086NegativeSample({ upstreamRoot, negativeInventory })
    writeFileSync(resolve(outputPath), JSON.stringify(report, null, 2) + '\n')
    console.log(JSON.stringify({ output: resolve(outputPath), sampleCandidates: report.candidateCount,
      counts: report.counts, proofCredit: report.proofCredit, coverageAdjustment: report.coverageAdjustment,
      classificationDigest: report.classificationDigest }, null, 2))
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error))
    process.exitCode = 1
  }
}
