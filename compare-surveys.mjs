#!/usr/bin/env node
import { readFileSync, existsSync, readdirSync, mkdtempSync, rmSync } from 'node:fs'
import { resolve, join, basename } from 'node:path'
import { tmpdir } from 'node:os'
import { spawnSync } from 'node:child_process'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { surveyShardAssignments, balancedSurveyLayout, balancedSurveyShardCount } from './survey-sharding.mjs'
import { verifyRecoveryEvidence } from './survey-recovery-report.mjs'

const checkedStatuses = new Set(['batch-checked', 'partial-checked', 'unreachable-batch-checked', 'unreachable-partial-checked',
  'manifest-recovery-checked', 'manifest-recovery-partial'])
const rejectedStatuses = new Set([
  'unsupported', 'frontend-or-driver-error', 'program-only', 'axiom-rejected',
  'count-mismatch', 'no-theorems', 'resource-error', 'negative-suite',
  'unexpected-acceptance', 'expected-hol-rejection', 'batch-unconfirmed',
  'lake-build-error', 'unreachable-after-exit', 'exit-not-honored'
])
const pinnedCommit = '6be762c4573d467cf3159beda61a8e74cc269a36'

function canonical(value) {
  if (Array.isArray(value)) return value.map(canonical)
  if (value && typeof value === 'object')
    return Object.fromEntries(Object.keys(value).sort().map(key => [key, canonical(value[key])]))
  return value
}

function readJson(path, issues, label) {
  try { return JSON.parse(readFileSync(path, 'utf8')) }
  catch (error) {
    issues.push(`${label}: ${error.code === 'ENOENT' ? 'missing' : `invalid JSON (${error.message})`}`)
    return undefined
  }
}

function inventoryIssue(inventory) {
  if (!inventory || typeof inventory !== 'object' || !inventory.summary || !Array.isArray(inventory.rows))
    return 'invalid inventory shape'
  const files = new Set()
  const metadataCounts = new Map([['exitLine', 0], ['guardedDiagnostics', 0]])
  for (const row of inventory.rows) {
    if (!row || typeof row.file !== 'string' || files.has(row.file) || !Array.isArray(row.candidates))
      return 'invalid or duplicate inventory row'
    files.add(row.file)
    for (const key of metadataCounts.keys()) if (Object.hasOwn(row, key)) metadataCounts.set(key, metadataCounts.get(key) + 1)
    const candidateKeys = new Set()
    for (const candidate of row.candidates) {
      if (!Array.isArray(candidate) || candidate.length !== 2 || !Number.isSafeInteger(candidate[0]) || candidate[0] < 1 ||
          !['theorem', 'lemma', 'example'].includes(candidate[1])) return `invalid candidate in ${row.file}`
      const key = `${candidate[0]}:${candidate[1]}`
      if (candidateKeys.has(key)) return `duplicate candidate in ${row.file}`
      candidateKeys.add(key)
    }
    if (Object.hasOwn(row, 'exitLine') && row.exitLine !== null && (!Number.isSafeInteger(row.exitLine) || row.exitLine < 1))
      return `invalid exitLine in ${row.file}`
    if (Object.hasOwn(row, 'guardedDiagnostics')) {
      if (!Array.isArray(row.guardedDiagnostics)) return `invalid guardedDiagnostics in ${row.file}`
      const candidateKeys = new Set(row.candidates.map(([line, kind]) => `${line}:${kind}`))
      const seen = new Set()
      for (const item of row.guardedDiagnostics) {
        if (!item || !candidateKeys.has(`${item.line}:${item.kind}`) || !Number.isSafeInteger(item.guardedBy) ||
            item.guardedBy < 1 || item.guardedBy > item.line ||
            !['expected-error', 'guarded-unverified', 'guarded-sibling-unverified'].includes(item.outcome))
          return `invalid guarded diagnostic in ${row.file}`
        const key = `${item.line}:${item.kind}`
        if (seen.has(key)) return `duplicate guarded diagnostic in ${row.file}`
        seen.add(key)
        if (item.outcome === 'expected-error' && typeof item.expectedError !== 'string')
          return `missing expected error text in ${row.file}`
        if (item.outcome === 'guarded-unverified' && typeof item.guardMode !== 'string')
          return `missing guard mode in ${row.file}`
        if (item.outcome === 'guarded-sibling-unverified' &&
            (typeof item.diagnosticTarget !== 'string' || typeof item.expectedError !== 'string'))
          return `missing sibling diagnostic evidence in ${row.file}`
      }
    }
  }
  for (const [key, count] of metadataCounts) {
    if (count !== 0 && count !== inventory.rows.length) return `partial ${key} metadata`
  }
}

function compatibleInventories(current, expected) {
  if (inventoryIssue(current) || inventoryIssue(expected)) return false
  if (JSON.stringify(canonical(current.summary)) !== JSON.stringify(canonical(expected.summary))) return false
  if (current.rows.length !== expected.rows.length) return false
  const additiveMetadata = new Set(['exitLine', 'guardedDiagnostics'])
  for (const [index, row] of current.rows.entries()) {
    const other = expected.rows[index]
    if (!other || row.file !== other.file) return false
    const currentBase = Object.fromEntries(Object.entries(row).filter(([key]) => !additiveMetadata.has(key)))
    const expectedBase = Object.fromEntries(Object.entries(other).filter(([key]) => !additiveMetadata.has(key)))
    if (JSON.stringify(canonical(currentBase)) !== JSON.stringify(canonical(expectedBase))) return false
    for (const key of additiveMetadata) {
      if (Object.hasOwn(row, key) && Object.hasOwn(other, key) &&
          JSON.stringify(canonical(row[key])) !== JSON.stringify(canonical(other[key]))) return false
    }
  }
  return true
}

function theoryBlocks(text) {
  const blocks = text.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
  const header = blocks.shift() ?? ''
  return { header, blocks }
}

function hasOracleGuard(block, id) {
  const ranges = Array.from(block.matchAll(/^lemma (range_\d+_\d+):/gm), match => match[1])
  const names = [id, ...ranges].join(' ')
  const audit = `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${names}}) then () else error "oracle dependency: ${id}"\\<close>`
  return block.trimEnd().endsWith('\n' + audit)
}

function validateCheckedRecord(record, expected, shardDir, { allowLegacyRecoverySource = false } = {}) {
  const fail = reason => ({ ok: false, reason })
  if (typeof record.status !== 'string') return fail('missing status')
  if (record.possibleDeclarations !== expected.candidates.length) return fail('declaration count differs from inventory')
  const unreachable = record.unreachable || []
  const candidates = expected.candidates.map(([line, kind]) => ({ line, kind }))
  const expectedUnreachable = expected.exitLine
    ? candidates.filter(row => row.line > expected.exitLine)
      .map(row => ({ line: row.line, kind: row.kind, reason: 'after-#exit', exitLine: expected.exitLine }))
    : []
  const key = row => `${row.line}:${row.kind}:${row.reason}:${row.exitLine}`
  if (!Array.isArray(unreachable) || JSON.stringify(unreachable.map(key).sort()) !==
      JSON.stringify(expectedUnreachable.map(key).sort()))
    return fail('post-#exit declarations do not match pinned inventory')
  if (record.status.startsWith('unreachable-') && unreachable.length === 0)
    return fail('unreachable status and declarations disagree')
  const expectedDiagnostics = expected.guardedDiagnostics
  const diagnostics = record.guardedDiagnostics || []
  if (expectedDiagnostics && JSON.stringify(canonical(diagnostics)) !== JSON.stringify(canonical(expectedDiagnostics)))
    return fail('guarded diagnostics differ from pinned inventory')
  const unresolvedDiagnostics = record.unresolvedDiagnostics || []
  if (unresolvedDiagnostics.some(row => !(expectedDiagnostics || []).some(expectedRow => JSON.stringify(canonical(row)) === JSON.stringify(canonical(expectedRow)))))
    return fail('unresolved diagnostic does not match pinned inventory')
  if (new Set(unresolvedDiagnostics.map(row => `${row.line}:${row.kind}`)).size !== unresolvedDiagnostics.length)
    return fail('duplicate unresolved diagnostic')
  for (const row of unreachable) {
    if (!row || row.reason !== 'after-#exit' || !Number.isSafeInteger(row.line) ||
        !Number.isSafeInteger(row.exitLine) || row.line <= row.exitLine)
      return fail('invalid post-#exit declaration record')
    if (row.name && record.status !== 'exit-not-honored') {
      const mappedNames = (record.mapping || []).map(item => item.match(/^l\d+ (.+?) #\[/)?.[1]).filter(Boolean)
      const rejectedNames = (record.rejected || []).map(item => item.trim().split(/\s+/)[2]).filter(Boolean)
      const programNames = (record.programs || []).map(item => item.slice('PROGRAM '.length).trim())
      const unmappedNames = (record.unmapped || []).map(item => item.slice('UNMAPPED '.length).trim())
      if ([...(record.sources || []).map(([, name]) => name), ...mappedNames, ...rejectedNames, ...programNames,
        ...unmappedNames].includes(row.name)) return fail('post-#exit declaration appeared in Lean output')
    }
  }
  if (!checkedStatuses.has(record.status)) return { ok: true, verified: 0, unconfirmed: 0 }
  if (record.theory !== `Survey${expected.index}`) return fail('wrong theory name')
  if (!Array.isArray(record.parts) || !record.parts.length) return fail('missing theory parts')
  if (!Array.isArray(record.mapping)) return fail('missing checked mapping')
  const recoveryStatus = record.status === 'manifest-recovery-checked' || record.status === 'manifest-recovery-partial'
  if (!Array.isArray(record.sources) || !Array.isArray(record.missing) || (!recoveryStatus && record.missing.length))
    return fail('source lines are incomplete')
  const reachableCandidates = candidates.filter(candidate =>
    !unreachable.some(row => row.line === candidate.line && row.kind === candidate.kind))
  if (record.status === 'manifest-recovery-checked' || record.status === 'manifest-recovery-partial') {
    const recoveryLines = [...(record.sources||[]).map(item=>item?.[0]),...(record.missing||[]),...unresolvedDiagnostics.map(row=>row.line)].sort((a,b)=>a-b)
    const expectedLines = reachableCandidates.map(candidate=>candidate.line).sort((a,b)=>a-b)
    if (JSON.stringify(recoveryLines)!==JSON.stringify(expectedLines)) return fail('recovery source, missing, and guarded lines do not match inventory')
    try {
      const evidence=verifyRecoveryEvidence({theory:record.theory,status:record.status,recovery:record.recovery,
        parts:record.parts||[],mapping:record.mapping||[],sources:record.sources||[],missing:record.missing||[],
        unresolvedDiagnostics,rejected:record.rejected||[],programs:record.programs||[],expectedLines,
        readTheory:name=>{if(basename(name)!==name)throw Error('invalid recovery theory path');return readFileSync(join(shardDir,'survey',`${name}.thy`),'utf8')},
        readArtifact:name=>{if(basename(name)!==name)throw Error('invalid recovery snapshot path');return readFileSync(join(shardDir,'survey',name),'utf8')},
        requireOracles:true,allowLegacyRecoverySource})
      const remaining=new Set((record.sources||[]).map(([,name])=>name))
      const names=evidence.mapRows.map(item=>item.match(/^l\d+ (.+) #\[/)?.[1]).filter(Boolean)
      for(const item of record.programs||[])names.push(item.slice('PROGRAM '.length))
      for(const name of names)if(!remaining.delete(name))return fail(`recovery mapping contains unknown source ${name}`)
      if(remaining.size!==(record.rejected||[]).length)return fail('recovery source status accounting mismatch')
      for(const name of remaining)if(!(record.rejected||[]).some(item=>item.startsWith('REJECT unsupported '+name+' ')||item.startsWith('REJECT axiom '+name+' ')))
        return fail(`recovery source has no rejection record: ${name}`)
      return {ok:true,verified:evidence.checkedRows.length,
        unconfirmed:evidence.mapRows.length-evidence.checkedRows.length+(record.missing||[]).length+unresolvedDiagnostics.length}
    } catch(error) { return fail(error instanceof Error?error.message:String(error)) }
  }
  const sourceLines = [...record.sources.map(item => item?.[0]), ...unresolvedDiagnostics.map(row => row.line)].sort((a, b) => a - b)
  const expectedLines = reachableCandidates.map(candidate => candidate.line).sort((a, b) => a - b)
  if (JSON.stringify(sourceLines) !== JSON.stringify(expectedLines)) return fail('source and guarded-diagnostic lines do not match inventory')
  if (unresolvedDiagnostics.length && ['batch-checked', 'unreachable-batch-checked'].includes(record.status))
    return fail('batch-checked status cannot omit guarded declarations')

  const originalPath = join(shardDir, 'survey', `${record.theory}.thy`)
  if (!existsSync(originalPath)) return fail(`missing ${record.theory}.thy`)
  let original
  try { original = readFileSync(originalPath, 'utf8') }
  catch (error) { return fail(`cannot read ${record.theory}.thy: ${error.message}`) }
  const { header, blocks } = theoryBlocks(original)
  if (!header.startsWith(`theory ${record.theory} imports `)) return fail('invalid original theory header')

  const all = []
  const verified = []
  for (const part of record.parts) {
    if (!part || typeof part.name !== 'string' || !Array.isArray(part.map)) return fail('invalid part metadata')
    if (!new RegExp(`^${record.theory}(P[0-9]+[LR]*)?$`).test(part.name)) return fail(`invalid part name ${part.name}`)
    const path = join(shardDir, 'survey', `${part.name}.thy`)
    if (!existsSync(path)) return fail(`missing ${part.name}.thy`)
    let text
    try { text = readFileSync(path, 'utf8') }
    catch (error) { return fail(`cannot read ${part.name}.thy: ${error.message}`) }
    const ids = Array.from(text.matchAll(/^lemma (l\d+):/gm), match => match[1])
    if (JSON.stringify(ids) !== JSON.stringify(part.map.map(item => item.split(' ')[0])))
      return fail(`${part.name} lemma IDs differ from part map`)
    const segment = blocks.slice(all.length, all.length + ids.length)
    const prefix = header.replace(`theory ${record.theory} `, `theory ${part.name} `)
    if (text !== prefix + segment.join('') + 'end\n') return fail(`${part.name} content differs from original theory`)
    if (part.status === 'batch-checked') {
      for (const [i, id] of ids.entries()) if (!hasOracleGuard(segment[i], id))
        return fail(`${part.name} ${id} is missing its oracle guard`)
      verified.push(...part.map)
    }
    else if (part.status !== 'batch-unconfirmed') return fail(`unknown part status ${part.status}`)
    all.push(...part.map)
  }
  if (all.length !== blocks.length) return fail('parts do not cover original theory')
  if (JSON.stringify(record.mapping) !== JSON.stringify(verified)) return fail('checked mapping differs from checked parts')
  if (!Array.isArray(record.rejected)) return fail('missing rejected declarations')
  if (['batch-checked', 'unreachable-batch-checked'].includes(record.status) && (verified.length !== all.length || record.rejected.length !== 0))
    return fail('record status differs from part verification')
  if (['partial-checked', 'unreachable-partial-checked'].includes(record.status) && verified.length === 0)
    return fail('partial result has no checked part')
  return { ok: true, verified: verified.length, unconfirmed: all.length - verified.length }
}

function loadRun(root, expectedInventory, shardCount, { allowTestInventory = false,
  allowLegacyRecoverySource = false } = {}) {
  const issues = []
  const shardDirs = new Map()
  const foundShards = readdirSync(root).filter(name => /^survey-[0-9]+$/.test(name))
    .map(name => Number(name.slice(7))).sort((a, b) => a - b)
  if (JSON.stringify(foundShards) !== JSON.stringify([...Array(shardCount).keys()]))
    issues.push(`survey shard directories: expected exactly ${shardCount} contiguous shards`)
  let inventory
  for (let shard = 0; shard < shardCount; shard++) {
    const dir = join(root, `survey-${shard}`)
    if (!existsSync(dir)) { issues.push(`survey-${shard}: missing shard directory`); continue }
    shardDirs.set(shard, dir)
    const parsed = readJson(join(dir, 'inventory.json'), issues, `survey-${shard}/inventory.json`)
    if (parsed !== undefined) {
      if (inventory === undefined) inventory = parsed
      else if (JSON.stringify(canonical(inventory)) !== JSON.stringify(canonical(parsed)))
        issues.push(`survey-${shard}/inventory.json: differs from other shards`)
    }
  }
  if (inventory === undefined) issues.push('no readable inventory')
  else {
    const validationIssue = inventoryIssue(inventory)
    if (validationIssue) issues.push(`inventory: ${validationIssue}`)
    if (expectedInventory !== undefined) {
      const expectedIssue = inventoryIssue(expectedInventory)
      if (expectedIssue) issues.push(`reference inventory: ${expectedIssue}`)
      if (!validationIssue && !expectedIssue && !compatibleInventories(inventory, expectedInventory))
        issues.push('inventory differs from the other run: candidate rows or non-additive metadata differ')
    }
  }
  if (inventory && !allowTestInventory && inventory.summary?.commit !== pinnedCommit)
    issues.push(`inventory commit is not pinned upstream commit ${pinnedCommit}`)

  const records = new Map()
  const expected = (inventory?.rows ?? []).filter(row => row.candidates?.length)
  const expectedByFile = new Map(expected.map((row, index) => [row.file, { ...row, index }]))
  const balanced = shardCount === balancedSurveyShardCount
  let assignments
  if (inventory && !inventoryIssue(inventory)) {
    try { assignments = surveyShardAssignments(expected, shardCount, balanced ? balancedSurveyLayout : 'modulo') }
    catch (error) { issues.push(`survey partition: ${error.message}`) }
  }
  for (let shard = 0; shard < shardCount; shard++) {
    const dir = shardDirs.get(shard)
    if (!dir) continue
    const partitionPath = join(dir, 'survey', 'partition.json')
    if (balanced) {
      const partition = readJson(partitionPath, issues, `survey-${shard}/partition.json`)
      if (partition && JSON.stringify(canonical(partition)) !== JSON.stringify(canonical({layout: balancedSurveyLayout, shardCount, shard})))
        issues.push(`survey-${shard}/partition.json: invalid balanced shard metadata`)
    } else if (existsSync(partitionPath)) issues.push(`survey-${shard}/partition.json: unexpected metadata in legacy modulo run`)
    const resultPath = join(dir, 'survey', 'results.jsonl')
    let data
    try { data = readFileSync(resultPath, 'utf8') }
    catch (error) { issues.push(`survey-${shard}/survey/results.jsonl: ${error.code === 'ENOENT' ? 'missing' : error.message}`); continue }
    const lines = data.split(/\r?\n/).filter(line => line.trim())
    for (const [lineIndex, line] of lines.entries()) {
      let record
      try { record = JSON.parse(line) }
      catch (error) { issues.push(`survey-${shard}/survey/results.jsonl:${lineIndex + 1}: invalid JSON (${error.message})`); continue }
      if (typeof record.file !== 'string') { issues.push(`survey-${shard}/survey/results.jsonl:${lineIndex + 1}: missing file name`); continue }
      const item = expectedByFile.get(record.file)
      if (!item) { issues.push(`survey-${shard}: unexpected input ${record.file}`); continue }
      const expectedShard = balanced ? assignments?.get(record.file) : item.index % shardCount
      if (expectedShard !== shard) { issues.push(`survey-${shard}: ${record.file} belongs to shard ${expectedShard}`); continue }
      if (records.has(record.file)) { issues.push(`${record.file}: duplicate result`); continue }
      records.set(record.file, { record, expected: item, shardDir: dir })
    }
    if (!existsSync(join(dir, 'survey', 'summary.json'))) issues.push(`survey-${shard}/survey/summary.json: missing`)
    else {
      const summary = readJson(join(dir, 'survey', 'summary.json'), issues, `survey-${shard}/survey/summary.json`)
      if (summary) {
        const actual = {}
        for (const { record } of records.values()) if ((balanced ? assignments?.get(record.file) : expectedByFile.get(record.file)?.index % shardCount) === shard)
          actual[record.status] = (actual[record.status] ?? 0) + 1
        // Validate summaries only when the shard has all its result records.
        const shardExpected = expected.filter(row => (balanced ? assignments?.get(row.file) : expectedByFile.get(row.file).index % shardCount) === shard).length
        const shardSeen = [...records.values()].filter(({ record }) => (balanced ? assignments?.get(record.file) : expectedByFile.get(record.file)?.index % shardCount) === shard).length
        if (shardSeen === shardExpected && JSON.stringify(canonical(summary)) !== JSON.stringify(canonical(actual)))
          issues.push(`survey-${shard}/survey/summary.json: totals do not match results`)
      }
    }
  }
  for (const [file] of expectedByFile) if (!records.has(file)) {
    issues.push(`${file}: missing result`)
  }

  const outcomes = new Map()
  for (const [file, value] of records) {
    const { record, expected: item, shardDir } = value
    let outcome
    const validation = validateCheckedRecord(record, item, shardDir, { allowLegacyRecoverySource })
    if (!validation.ok) {
      issues.push(`${file}: survey artifact invalid: ${validation.reason}`)
      outcome = { state: 'error', status: record.status, verified: 0, unconfirmed: 0, error: validation.reason }
    } else if (checkedStatuses.has(record.status)) {
        outcome = {
          state: validation.verified && validation.unconfirmed ? 'mixed' : validation.verified ? 'artifact-verified' : 'unconfirmed',
          status: record.status,
          verified: validation.verified,
          unconfirmed: validation.unconfirmed
        }
    } else if (rejectedStatuses.has(record.status) ||
        (record.status.startsWith('unreachable-') && rejectedStatuses.has(record.status.slice('unreachable-'.length)))) {
      outcome = { state: record.status === 'batch-unconfirmed' ? 'unconfirmed' : 'not-proved', status: record.status, verified: 0, unconfirmed: record.status === 'batch-unconfirmed' ? (record.parts ?? []).flatMap(part => part.map ?? []).length : 0 }
    } else {
      issues.push(`${file}: unknown result status ${record.status}`)
      outcome = { state: 'error', status: record.status, verified: 0, unconfirmed: 0, error: 'unknown result status' }
    }
    outcomes.set(file, outcome)
  }
  for (const file of expectedByFile.keys()) if (!outcomes.has(file))
    outcomes.set(file, { state: 'missing', status: null, verified: 0, unconfirmed: 0 })
  let reportVerified = null
  const completeArtifacts = inventory && expectedByFile.size === records.size &&
    [...Array(shardCount).keys()].every(shard => shardDirs.has(shard) &&
      existsSync(join(shardDirs.get(shard), 'survey', 'summary.json')) &&
      existsSync(join(shardDirs.get(shard), 'survey', 'results.jsonl')))
  if (completeArtifacts && inventory.summary?.commit === pinnedCommit && !allowTestInventory) {
    const scratch = mkdtempSync(join(tmpdir(), 'survey-report-'))
    try {
      const reportPath = resolve(fileURLToPath(new URL('./report.mjs', import.meta.url)))
      const reportArgs = [reportPath, root, '--require-oracles']
      if (allowLegacyRecoverySource) reportArgs.push('--allow-legacy-recovery-source')
      const checked = spawnSync(process.execPath, reportArgs, { cwd: scratch, encoding: 'utf8' })
      reportVerified = checked.status === 0
      if (!reportVerified) issues.push(`report.mjs validation failed: ${(checked.stderr || checked.stdout || `exit ${checked.status}`).trim().slice(-1000)}`)
    } finally { rmSync(scratch, { recursive: true, force: true }) }
  }
  return { root, inventory, expected: expectedByFile, outcomes, issues, reportVerified }
}

export function compareSurveyRuns(leftRoot, rightRoot, { shards, leftShards = shards ?? 4, rightShards = shards ?? 4,
  allowTestInventory = false, allowLegacyRecoverySource = false } = {}) {
  if (![4, 8, 16, balancedSurveyShardCount].includes(leftShards) || ![4, 8, 16, balancedSurveyShardCount].includes(rightShards)) throw new Error('leftShards and rightShards must be 4, 8, 16, or 20')
  const left = loadRun(resolve(leftRoot), undefined, leftShards, { allowTestInventory, allowLegacyRecoverySource })
  const right = loadRun(resolve(rightRoot), left.inventory, rightShards, { allowTestInventory, allowLegacyRecoverySource })
  const files = [...new Set([...left.expected.keys(), ...right.expected.keys()])].sort()
  const comparisons = files.map(file => {
    const a = left.outcomes.get(file) ?? { state: 'missing', status: null, verified: 0, unconfirmed: 0 }
    const b = right.outcomes.get(file) ?? { state: 'missing', status: null, verified: 0, unconfirmed: 0 }
    return { file, left: a, right: b, changed: a.state !== b.state || a.status !== b.status || a.verified !== b.verified || a.unconfirmed !== b.unconfirmed }
  })
  const summarize = run => {
    const counts = {}
    let verified = 0, unconfirmed = 0
    for (const outcome of run.outcomes.values()) {
      counts[outcome.state] = (counts[outcome.state] ?? 0) + 1
      verified += outcome.verified
      unconfirmed += outcome.unconfirmed
    }
    return { root: run.root, reportVerified: run.reportVerified, counts, verifiedDeclarations: verified, unconfirmedDeclarations: unconfirmed, issues: run.issues }
  }
  return { leftShards, rightShards, left: summarize(left), right: summarize(right), changes: comparisons.filter(item => item.changed), files: comparisons }
}

function main(args) {
  if (args.length < 2) throw new Error('usage: node compare-surveys.mjs <run-a-dir> <run-b-dir> [--shards=4|8|16|20 | --left-shards=4|8|16|20 --right-shards=4|8|16|20] [--allow-legacy-recovery-source]')
  const options = {}
  for (const option of args.slice(2)) {
    if (option === '--allow-legacy-recovery-source') {
      options.allowLegacyRecoverySource = true
      continue
    }
    const match = option.match(/^--(left-)?(right-)?shards=(4|8|16|20)$/)
    if (!match || (match[1] && match[2])) throw new Error(`invalid option: ${option}`)
    if (!match[1] && !match[2]) options.shards = Number(match[3])
    else if (match[1]) options.leftShards = Number(match[3])
    else options.rightShards = Number(match[3])
  }
  const result = compareSurveyRuns(args[0], args[1], options)
  process.stdout.write(JSON.stringify(result, null, 2) + '\n')
  if (result.left.issues.length || result.right.issues.length) process.exitCode = 2
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try { main(process.argv.slice(2)) }
  catch (error) { process.stderr.write(`${error.message}\n`); process.exitCode = 2 }
}
