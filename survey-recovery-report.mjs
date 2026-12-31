import { createHash } from 'node:crypto'
import { assertGeneratedDatatypeClosure } from './generated-datatype-closure.mjs'

function fail(message) { throw new Error(message) }

function theoryParts(text) {
  const pieces = text.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
  const header = pieces.shift()
  const blocks = new Map()
  for (const block of pieces) {
    const id = block.match(/^lemma (l\d+):/)?.[1]
    if (!id || blocks.has(id)) fail('recovery theory has missing or duplicate lemma ids')
    blocks.set(id, block)
  }
  return { header, blocks }
}

export function verifyRecoveryEvidence({ theory, status, recovery, parts = [], mapping = [],
  sources = [], missing = [], unresolvedDiagnostics = [], rejected = [], expectedLines,
  programs = [], readTheory, readArtifact, requireOracles = false,
  allowLegacyRecoverySource = false }) {
  if (!recovery || !Array.isArray(recovery.outcomes) || typeof readTheory !== 'function')
    fail('recovery report is missing replay evidence')
  const expected = [...expectedLines].sort((a, b) => a - b)
  const allLines = recovery.outcomes.flatMap(item => item.lines || []).sort((a, b) => a - b)
  if (expected.length !== allLines.length || expected.some((line, i) => line !== allLines[i]))
    fail('recovery outcomes do not partition the exact manifest')
  const successful = new Map()
  for (const outcome of recovery.outcomes) {
    if (outcome.status === 'ok') {
      if (outcome.theory) {
        if (!outcome.theory.startsWith(`${theory}Recovery`)) fail('invalid recovery namespace')
        if (successful.has(outcome.theory)) fail('duplicate recovery theory namespace')
        successful.set(outcome.theory, new Set(outcome.lines))
      }
    } else if (!['timeout', 'failed', 'retry-cap'].includes(outcome.status)) fail('invalid recovery outcome')
  }
  const mapRows = []
  const checkedRows = []
  const mappedNames = new Set()
  const sourceByName = new Map()
  for (const [line, name] of sources) {
    if (sourceByName.has(name)) fail('duplicate recovery source name')
    sourceByName.set(name, line)
  }
  const partNames = new Set()
  const unconfirmedLines = new Set(recovery.outcomes.filter(item => item.status !== 'ok').flatMap(item => item.lines))
  for (const part of parts) {
    if (!part || typeof part.name !== 'string' || partNames.has(part.name)) fail('duplicate recovery part')
    partNames.add(part.name)
    if (!part.name.startsWith(`${theory}Recovery`) && !part.name.startsWith(`${theory}Timeout`) &&
        !part.name.startsWith(`${theory}Missing`)) fail('invalid recovery part namespace')
    if (part.status === 'batch-unconfirmed') {
      if (!Array.isArray(part.manifestLines) || !part.manifestLines.length) fail('invalid unconfirmed recovery marker')
      if (!part.sourceTheory) {
        if (part.map.length || part.manifestLines.some(line => !unconfirmedLines.has(line)))
          fail('timeout marker has no failed manifest input')
        continue
      }
    }
    if (!['batch-checked', 'batch-unconfirmed'].includes(part.status) || !Array.isArray(part.map) || !part.map.length ||
        !part.sourceTheory || !successful.has(part.sourceTheory)) fail('invalid checked recovery part')
    const allowedLines = successful.get(part.sourceTheory)
    if (!Array.isArray(part.manifestLines) || part.manifestLines.length !== allowedLines.size ||
        part.manifestLines.some(line => !allowedLines.has(line)))
      fail('recovery part is outside its successful manifest chunk')
    const outcome = recovery.outcomes.find(item => item.theory === part.sourceTheory)
    if (!outcome || !part.sourceArtifact || part.sourceArtifact !== outcome.sourceArtifact ||
        part.sourceArtifact !== `${part.sourceTheory}.recovery-source` ||
        typeof part.sourceHash !== 'string' || part.sourceHash !== outcome.sourceHash || typeof readArtifact !== 'function')
      fail('recovery part lacks an independent original output snapshot')
    let sourceText
    try { sourceText = readArtifact(part.sourceArtifact) }
    catch (error) {
      if (!allowLegacyRecoverySource || error?.code !== 'ENOENT')
        fail(error?.code === 'ENOENT' ? 'missing independent recovery source snapshot' : `cannot read recovery source snapshot: ${error.message}`)
      if (typeof readTheory !== 'function') fail('legacy recovery source fallback has no theory reader')
      sourceText = readTheory(part.sourceTheory)
    }
    if (typeof sourceText !== 'string') fail('missing independent recovery source snapshot')
    if (createHash('sha256').update(sourceText).digest('hex') !== part.sourceHash)
      fail('recovery source snapshot hash mismatch')
    const source = theoryParts(sourceText)
    const actualText = readTheory(part.name)
    if (part.status === 'batch-checked') assertGeneratedDatatypeClosure(actualText, `${theory} ${part.name}`)
    const actual = theoryParts(actualText)
    const sourceHeader = source.header.replace(`theory ${part.sourceTheory} `, `theory ${part.name} `)
    const ids = part.map.map(row => row.match(/^(l\d+) /)?.[1])
    if (ids.some(id => !id) || new Set(ids).size !== ids.length) fail('invalid checked recovery map')
    const blocks = ids.map(id => source.blocks.get(id))
    if (blocks.some(block => !block)) fail('recovery part references a missing source lemma')
    const expectedText = sourceHeader + blocks.join('') + 'end\n'
    if (actualText !== expectedText) fail('recovery part differs from its source theory')
    if (actual.blocks.size !== ids.length || ids.some(id => !actual.blocks.has(id))) fail('recovery part lemma set mismatch')
    for (const item of part.map) {
      const sourceName = item.match(/^l\d+ (.+) #\[/)?.[1]
      if (!sourceName || mappedNames.has(sourceName) || !sourceByName.has(sourceName) ||
          !allowedLines.has(sourceByName.get(sourceName))) fail('recovery lemma does not match a unique source in its manifest chunk')
      mappedNames.add(sourceName)
    }
    if (requireOracles) for (const [i, block] of blocks.entries()) {
      const ranges = [...block.matchAll(/^lemma (range_\d+_\d+):/gm)].map(match => match[1])
      const names = [ids[i], ...ranges].join(' ')
      const audit = `ML \\<open>if null (Thm_Deps.all_oracles @{thms ${names}}) then () else error "oracle dependency: ${ids[i]}"\\<close>`
      if (!block.trimEnd().endsWith('\n' + audit)) fail('missing recovery oracle audit')
    }
    mapRows.push(...part.map)
    if (part.status === 'batch-checked') checkedRows.push(...part.map)
  }
  if (JSON.stringify(mapping) !== JSON.stringify(checkedRows)) fail('recovery mapping differs from checked parts')
  if (status === 'manifest-recovery-checked' && checkedRows.length === 0) fail('fully checked recovery has no verified theorem')
  const categories = [...mappedNames, ...programs.map(item => item.slice('PROGRAM '.length)),
    ...rejected.map(item => item.trim().split(/\s+/)[2]).filter(Boolean)]
  if (new Set(categories).size !== categories.length) fail('duplicate recovery source outcome')
  if (categories.length !== sourceByName.size || [...sourceByName.keys()].some(name => !categories.includes(name)))
    fail('recovery source has no unique map, program, or rejection outcome')
  const sourceCount = new Map()
  for (const [line] of sources) sourceCount.set(line, (sourceCount.get(line) || 0) + 1)
  const missingCount = new Map()
  for (const line of missing) missingCount.set(line, (missingCount.get(line) || 0) + 1)
  const diagnosticCount = new Map()
  for (const row of unresolvedDiagnostics) diagnosticCount.set(row.line, (diagnosticCount.get(row.line) || 0) + 1)
  const expectedCount = new Map()
  for (const line of expectedLines) expectedCount.set(line, (expectedCount.get(line) || 0) + 1)
  for (const [line, count] of expectedCount) {
    if ((sourceCount.get(line) || 0) + (missingCount.get(line) || 0) + (diagnosticCount.get(line) || 0) !== count)
      fail('recovery source accounting mismatch')
  }
  if (status === 'manifest-recovery-checked' &&
      (missing.length || unresolvedDiagnostics.length || rejected.length ||
       recovery.outcomes.some(item => item.status !== 'ok') ||
       parts.some(part => part.status !== 'batch-checked'))) fail('partial recovery labeled fully checked')
  if (status === 'manifest-recovery-partial' &&
      !missing.length && !unresolvedDiagnostics.length && !rejected.length &&
      recovery.outcomes.every(item => item.status === 'ok') && parts.every(part => part.status === 'batch-checked'))
    fail('complete recovery labeled partial')
  if (status === 'manifest-recovery-partial' && checkedRows.length === 0)
    fail('partial recovery has no checked theorem')
  return { mapRows, checkedRows }
}
