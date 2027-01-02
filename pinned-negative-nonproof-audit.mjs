import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { PINNED_COMMIT } from './parser-inventory.mjs'
import { rewriteSurveyExamples } from './survey-provenance.mjs'
import { isUnambiguousFixtureCandidateLine } from './official-negative-fixture-evidence.mjs'

export { PINNED_COMMIT }

const UNCLASSIFIED_REASON = 'no explicit independent negative or non-proposition evidence; unsupported and missing proofs are not evidence'
const SOURCE_TYPE_RECONSTRUCTION_SCHEMA = 'pinned-explicit-example-result-v1'
const NONPROP_TYPE_NAMES = new Set(['Nat', 'Int', 'Bool', 'String'])
const SORT_ONE_JSON = stableJson({ kind: 'sort', level: { kind: 'succ', of: { kind: 'zero' } } })

function rawConstJson(name) {
  return stableJson({ kind: 'const', name, levels: [] })
}

function explicitExampleType(source, candidate, inventoryRow) {
  const prefix = source.split(/\r?\n/).slice(0, candidate.line - 1).join('\n')
  if (candidate.kind !== 'example' || inventoryRow?.guardedDiagnostics?.some(row => row.line === candidate.line) ||
      /^\s*(?:namespace|section|open|export|(?:local\s+)?notation|(?:local\s+)?syntax|macro)\b/m.test(prefix)) return null
  const sourceLine = source.split(/\r?\n/)[candidate.line - 1]
  const match = sourceLine?.match(/^\s*(?:(?:#guard_msgs|set_option)\b.*?\bin\s*)*(?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)*example\s*:\s*(Nat|Int|Bool|String)\s*:=/)
  if (!match || !NONPROP_TYPE_NAMES.has(match[1])) return null
  let rewritten
  try { rewritten = rewriteSurveyExamples(source, inventoryRow.candidates) } catch { return null }
  const rewrittenLine = rewritten.split(/\r?\n/)[candidate.line - 1] || ''
  const generated = rewrittenLine.match(/\bdef\s+(SurveyExample[1-9][0-9]*)\s*:\s*(Nat|Int|Bool|String)\s*:=/)
  if (!generated || generated[2] !== match[1]) return null
  return { declarationName: generated[1], typeName: match[1] }
}

function reconstructedTypeBinding(candidate, inventoryRow, source, upstreamCommit) {
  if (upstreamCommit !== PINNED_COMMIT || !shaIsValid(inventoryRow?.sourceSha256) ||
      inventoryRow.sourceSha256.toLowerCase() !== sha256(source)) return null
  const reconstructed = explicitExampleType(source, candidate, inventoryRow)
  if (!reconstructed) return null
  const raw = rawConstJson(reconstructed.typeName)
  return { schema: SOURCE_TYPE_RECONSTRUCTION_SCHEMA, file: candidate.file, line: candidate.line,
    candidateKind: candidate.kind, declarationName: reconstructed.declarationName,
    sourceTypeName: reconstructed.typeName, sourceTypeExpressionRawJson: raw,
    sourceTypeExpressionSha256: sha256(raw), sourceTypeSignatureRawJson: SORT_ONE_JSON,
    sourceTypeSignatureSha256: sha256(SORT_ONE_JSON), upstreamCommit, candidateSourceSha256: sha256(source) }
}

function identifierPart(char) {
  return char !== undefined && /[\p{L}\p{N}_?!']/u.test(char)
}

function newlineCount(source, start, end) {
  let count = 0
  for (let i = start; i < end; i++) if (source[i] === '\n') count++
  return count
}

function skipSyntaxQuote(source, start) {
  const closers = [')']
  let blockDepth = 0, lineComment = false, string = false, tripleString = false, escape = false
  for (let i = start + 2; i < source.length; i++) {
    const char = source[i], next = source[i + 1]
    if (lineComment) { if (char === '\n') lineComment = false; continue }
    if (tripleString) {
      if (source.startsWith('"""', i)) { tripleString = false; i += 2 }
      continue
    }
    if (string) {
      if (escape) escape = false
      else if (char === '\\') escape = true
      else if (char === '"') string = false
      continue
    }
    if (blockDepth > 0) {
      if (char === '/' && next === '-') { blockDepth++; i++ }
      else if (char === '-' && next === '/') { blockDepth--; i++ }
      continue
    }
    if (char === '-' && next === '-') { lineComment = true; i++; continue }
    if (char === '/' && next === '-') { blockDepth = 1; i++; continue }
    if (char === '"' && source.startsWith('"""', i)) { tripleString = true; i += 2; continue }
    if (char === '"') { string = true; continue }
    if (char === '`' && next === '(') { closers.push(')'); i++; continue }
    if (char === '(') closers.push(')')
    else if (char === '[') closers.push(']')
    else if (char === '{') closers.push('}')
    else if (char === closers.at(-1)) {
      closers.pop()
      if (closers.length === 0) return i + 1
    }
  }
  return source.length
}

export function explicitSorryTokenLines(source) {
  const lines = new Set()
  let line = 1, blockDepth = 0, lineComment = false, string = false, tripleString = false, escape = false
  for (let i = 0; i < source.length; i++) {
    const char = source[i], next = source[i + 1]
    if (char === '\n') { line++; lineComment = false; if (string && !escape) string = false; escape = false; continue }
    if (lineComment) continue
    if (tripleString) {
      if (source.startsWith('"""', i)) { tripleString = false; i += 2 }
      continue
    }
    if (string) {
      if (escape) escape = false
      else if (char === '\\') escape = true
      else if (char === '"') string = false
      continue
    }
    if (blockDepth > 0) {
      if (char === '/' && next === '-') { blockDepth++; i++ }
      else if (char === '-' && next === '/') { blockDepth--; i++ }
      continue
    }
    if (char === '-' && next === '-') { lineComment = true; i++; continue }
    if (char === '/' && next === '-') { blockDepth = 1; i++; continue }
    if (char === '"' && source.startsWith('"""', i)) { tripleString = true; i += 2; continue }
    if (char === '"') { string = true; continue }
    if (char === '`' && next === '(') {
      const end = skipSyntaxQuote(source, i)
      line += newlineCount(source, i, end)
      i = end - 1
      continue
    }
    if (source.startsWith('sorry', i) && !identifierPart(source[i - 1]) && !identifierPart(source[i + 5])) {
      lines.add(line)
      i += 4
    }
  }
  return lines
}

export function proofHoleDependenciesFromNegativeInventory({ inventory, negativeInventory, readSource }) {
  if (inventory?.summary?.commit !== PINNED_COMMIT || negativeInventory?.upstreamCommit !== PINNED_COMMIT)
    throw Error('proof-hole report and candidate inventory must match the pinned Lean commit')
  if (typeof readSource !== 'function' || !Array.isArray(inventory?.rows) || !Array.isArray(negativeInventory?.records) ||
      typeof negativeInventory.surveyRunId !== 'string' || !/^\d+$/.test(negativeInventory.surveyRunId) ||
      !/^[0-9a-f]{64}$/i.test(negativeInventory.surveyArtifactSha256 || ''))
    throw Error('proof-hole report lacks pinned source, run ID, or artifact evidence')

  const candidatesByLine = new Map()
  for (const row of inventory.rows) for (const [line, kind] of row.candidates || []) {
    const key = `${row.file}\0${line}`
    candidatesByLine.set(key, [...(candidatesByLine.get(key) || []), { file: row.file, line, kind }])
  }
  const dependencies = []
  for (const rejection of negativeInventory.records) {
    if (rejection?.sourceMappingCount !== 1 || !Number.isSafeInteger(rejection.line) || rejection.line < 1 ||
        typeof rejection.name !== 'string' || !rejection.name ||
        rejection.rejection !== `REJECT axiom ${rejection.name} forbidden axiom sorryAx`)
      continue
    const candidates = candidatesByLine.get(`${rejection.file}\0${rejection.line}`) || []
    if (candidates.length !== 1) continue
    const candidate = candidates[0]
    let source
    try { source = readSource(candidate.file) } catch { continue }
    if (typeof source !== 'string') continue
    dependencies.push({ ...candidate, upstreamCommit: PINNED_COMMIT,
      candidateSourceSha256: sha256(source), status: 'rejected', axiom: 'sorryAx',
      sourceLine: rejection.line, sourceMappingCount: 1, declarationName: rejection.name,
      rejection: rejection.rejection, surveyRunId: negativeInventory.surveyRunId,
      surveyArtifactSha256: negativeInventory.surveyArtifactSha256.toLowerCase() })
  }
  return dependencies
}

function sha256(text) {
  return createHash('sha256').update(text).digest('hex')
}

function stableJson(value) {
  if (Array.isArray(value)) return `[${value.map(stableJson).join(',')}]`
  if (value && typeof value === 'object') {
    return `{${Object.keys(value).sort().map(key => `${JSON.stringify(key)}:${stableJson(value[key])}`).join(',')}}`
  }
  return JSON.stringify(value)
}

function safeRepoPath(file) {
  return typeof file === 'string' && file.length > 0 && !file.startsWith('/') &&
    !file.includes('\\') && !file.includes(':') &&
    !file.split('/').some(part => part === '' || part === '.' || part === '..')
}

function candidateKey(file, line, kind) {
  return `${file}\0${line}\0${kind}`
}

function compareText(left, right) {
  return left < right ? -1 : left > right ? 1 : 0
}

function shaIsValid(value) {
  return typeof value === 'string' && /^[0-9a-f]{64}$/i.test(value)
}

function gitOutput(root, args) {
  return execFileSync('git', ['-C', root, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 }).trim()
}

function verifyCleanSources(root, files) {
  const paths = [...new Set(files)].sort()
  for (let i = 0; i < paths.length; i += 100) {
    const changed = gitOutput(root, ['status', '--porcelain', '--untracked-files=no', '--', ...paths.slice(i, i + 100)])
    if (changed) throw Error(`pinned source files are modified: ${changed}`)
  }
}

function fixtureEvidenceStatus(evidence, candidate, candidateSource, upstreamCommit, readSource) {
  if (!evidence || evidence.file !== candidate.file || evidence.line !== candidate.line || evidence.kind !== candidate.kind)
    return 'candidate key does not match exactly'
  if (evidence.upstreamCommit !== upstreamCommit || upstreamCommit !== PINNED_COMMIT)
    return 'fixture evidence is not tied to the pinned upstream commit'
  if (!safeRepoPath(evidence.fixturePath) || !evidence.fixturePath.startsWith('tests/elab_fail/'))
    return 'fixture path is not an official elab_fail source path'
  if (!Number.isSafeInteger(evidence.fixtureLine) || evidence.fixtureLine < 1)
    return 'fixture source line is missing'
  // A whole-file expected failure cannot be attributed to each declaration in
  // that file. Require the pinned expected-output snapshot to point at this
  // exact candidate line, and bind the diagnostic bytes to that snapshot.
  if (evidence.fixturePath !== candidate.file || evidence.fixtureLine !== candidate.line ||
      evidence.failureSourceLine !== candidate.line)
    return 'expected-failure evidence is not mapped to this exact candidate source line'
  const fixtureBasename = candidate.file.slice(candidate.file.lastIndexOf('/') + 1)
  const candidateSourceLine = candidateSource.split(/\r?\n/)[candidate.line - 1]
  if (!isUnambiguousFixtureCandidateLine(candidateSource, candidate.line, candidate.kind))
    return 'candidate source line is not an unambiguous declaration start'
  if (evidence.failureSourceFile !== fixtureBasename || typeof evidence.failureDiagnostic !== 'string' ||
      !evidence.failureDiagnostic.startsWith(`${fixtureBasename}:${candidate.line}:`) ||
      !/:[0-9]+(?:-[0-9]+:[0-9]+)?: error(?:\([^)]+\))?:/.test(evidence.failureDiagnostic))
    return 'expected-failure evidence lacks a compiler diagnostic for this candidate source line'
  if (!Number.isSafeInteger(evidence.failureDiagnosticStartColumn) || evidence.failureDiagnosticStartColumn < 1 ||
      !Number.isSafeInteger(evidence.failureDiagnosticEndColumn) ||
      evidence.failureDiagnosticEndColumn < evidence.failureDiagnosticStartColumn ||
      typeof candidateSourceLine !== 'string' || evidence.failureDiagnosticEndColumn > candidateSourceLine.length + 1 ||
      !shaIsValid(evidence.candidateSourceLineSha256) ||
      evidence.candidateSourceLineSha256.toLowerCase() !== sha256(candidateSourceLine))
    return 'expected-failure diagnostic does not map within the exact pinned candidate source line'
  if (!evidence.failureDiagnostic.startsWith(`${fixtureBasename}:${candidate.line}:${evidence.failureDiagnosticStartColumn}`))
    return 'expected-failure diagnostic column does not match its parsed source location'
  if (!shaIsValid(evidence.failureDiagnosticSha256) ||
      evidence.failureDiagnosticSha256.toLowerCase() !== sha256(evidence.failureDiagnostic))
    return 'expected-failure diagnostic hash does not match its output'
  const expectedOutputPath = `${candidate.file}.out.expected`
  if (evidence.expectedOutputPath !== expectedOutputPath || !shaIsValid(evidence.expectedOutputSha256))
    return 'expected-failure evidence is not bound to the official expected-output snapshot'
  let expectedOutput
  try { expectedOutput = readSource(expectedOutputPath) } catch { return 'official expected-output snapshot is unavailable' }
  if (typeof expectedOutput !== 'string' || sha256(expectedOutput) !== evidence.expectedOutputSha256.toLowerCase() ||
      !expectedOutput.includes(evidence.failureDiagnostic))
    return 'expected-failure diagnostic does not match the pinned expected-output snapshot'
  if (evidence.status !== 'passed' || evidence.fixtureTestStatus !== 'passed' ||
      evidence.expectedOutcome !== 'failed' || evidence.oracle !== 'official-ctest' ||
      evidence.fixtureTestName !== evidence.fixturePath.slice('tests/'.length))
    return 'fixture lacks a passed official expected-failure oracle'
  if (typeof evidence.ctestRunId !== 'string' || !/^\d+$/.test(evidence.ctestRunId) ||
      !shaIsValid(evidence.ctestReportSha256) || !shaIsValid(evidence.ctestResultsXmlSha256) ||
      !shaIsValid(evidence.fixtureTestOutputSha256))
    return 'fixture lacks CTest JSON/JUnit run and report provenance'
  if (!shaIsValid(evidence.candidateSourceSha256) || evidence.candidateSourceSha256.toLowerCase() !== sha256(candidateSource))
    return 'candidate source hash does not match pinned source'
  if (!shaIsValid(evidence.fixtureSha256)) return 'fixture source hash is missing or malformed'
  let source
  try { source = readSource(evidence.fixturePath) } catch { return 'fixture source is unavailable' }
  if (typeof source !== 'string') return 'fixture source is unavailable'
  if (sha256(source) !== evidence.fixtureSha256.toLowerCase()) return 'fixture source hash does not match pinned source'
  if (evidence.fixtureLine > source.split(/\r?\n/).length) return 'fixture source line is outside the file'
  return null
}

function typedEvidenceStatus(evidence, candidate, candidateSource, upstreamCommit, inventoryRow) {
  if (!evidence || evidence.file !== candidate.file || evidence.line !== candidate.line || evidence.kind !== candidate.kind)
    return 'candidate key does not match exactly'
  if (evidence.upstreamCommit !== upstreamCommit || upstreamCommit !== PINNED_COMMIT)
    return 'typed evidence is not tied to the pinned upstream commit'
  if (!shaIsValid(evidence.candidateSourceSha256) || evidence.candidateSourceSha256.toLowerCase() !== sha256(candidateSource))
    return 'candidate source hash does not match pinned source'
  const expected = reconstructedTypeBinding(candidate, inventoryRow, candidateSource, upstreamCommit)
  if (!expected) return 'candidate does not match the exact supported source type syntax'
  if (evidence.schema !== expected.schema || evidence.declarationName !== expected.declarationName ||
      evidence.sourceTypeName !== expected.sourceTypeName || evidence.exprSchema !== 'strict-raw-expr-v1')
    return 'typed evidence does not bind the exact source declaration name and annotation'
  let declarationType, constantType
  try {
    declarationType = JSON.parse(evidence.declarationTypeRawJson)
    constantType = JSON.parse(evidence.constantTypeRawJson)
  } catch { return 'Bridge raw declaration type evidence is malformed' }
  if (stableJson(declarationType) !== expected.sourceTypeExpressionRawJson ||
      stableJson(constantType) !== expected.sourceTypeSignatureRawJson ||
      evidence.constantName !== expected.sourceTypeName)
    return 'Bridge raw declaration type or pinned global constant signature differs from source reconstruction'
  return null
}

function proofHoleEvidenceStatus(evidence, candidate, candidateSource, upstreamCommit) {
  if (!evidence || evidence.file !== candidate.file || evidence.line !== candidate.line || evidence.kind !== candidate.kind)
    return 'candidate key does not match exactly'
  if (evidence.upstreamCommit !== upstreamCommit || upstreamCommit !== PINNED_COMMIT)
    return 'proof-hole evidence is not tied to the pinned upstream commit'
  if (!shaIsValid(evidence.candidateSourceSha256) || evidence.candidateSourceSha256.toLowerCase() !== sha256(candidateSource))
    return 'candidate source hash does not match pinned source'
  if (evidence.status !== 'rejected' || evidence.axiom !== 'sorryAx' ||
      evidence.sourceLine !== candidate.line || evidence.sourceMappingCount !== 1)
    return 'proof-hole rejection lacks an exact unique source mapping'
  if (typeof evidence.declarationName !== 'string' || !evidence.declarationName ||
      evidence.rejection !== `REJECT axiom ${evidence.declarationName} forbidden axiom sorryAx`)
    return 'proof-hole rejection text does not name the mapped declaration'
  if (typeof evidence.surveyRunId !== 'string' || !/^\d+$/.test(evidence.surveyRunId) ||
      !shaIsValid(evidence.surveyArtifactSha256))
    return 'proof-hole record lacks pinned survey artifact provenance'
  return null
}

export function buildPinnedNegativeNonproofAudit({
  inventory,
  upstreamCommit,
  readSource,
  negativeFixtures = [],
  typedNonPropositions = [],
  proofHoleDependencies = []
}) {
  if (typeof readSource !== 'function') throw Error('readSource callback is required')
  if (upstreamCommit !== PINNED_COMMIT) throw Error(`upstream commit ${upstreamCommit} does not match ${PINNED_COMMIT}`)
  if (inventory?.summary?.commit !== PINNED_COMMIT) throw Error('official inventory is not pinned to Lean 4.37.1')
  if (!Number.isSafeInteger(inventory?.summary?.all?.declarations) || !Array.isArray(inventory.rows))
    throw Error('official inventory summary and rows are required')
  if (Number.isSafeInteger(inventory.summary.all.files) && inventory.rows.length !== inventory.summary.all.files)
    throw Error(`official inventory row count ${inventory.rows.length} does not match summary ${inventory.summary.all.files}`)
  if (Number.isSafeInteger(inventory.summary.all.withCandidates) &&
      inventory.rows.filter(row => row?.candidates?.length > 0).length !== inventory.summary.all.withCandidates)
    throw Error('official inventory with-candidates row count does not match summary')
  if (!Array.isArray(negativeFixtures) || !Array.isArray(typedNonPropositions) || !Array.isArray(proofHoleDependencies))
    throw Error('negative fixture, typed non-proposition, and proof-hole evidence must be arrays')

  const rowFiles = new Set()
  const rowByFile = new Map()
  const candidates = []
  const keys = new Set()
  for (const row of inventory.rows) {
    if (!row || !safeRepoPath(row.file) || rowFiles.has(row.file) || !Array.isArray(row.candidates))
      throw Error(`invalid or duplicate official inventory row: ${row?.file}`)
    rowFiles.add(row.file)
    rowByFile.set(row.file, row)
    for (const item of row.candidates) {
      if (!Array.isArray(item) || item.length < 2 || !Number.isSafeInteger(item[0]) || item[0] < 1 ||
          typeof item[1] !== 'string' || !item[1])
        throw Error(`invalid candidate in official inventory row ${row.file}`)
      const candidate = { file: row.file, line: item[0], kind: item[1] }
      const key = candidateKey(candidate.file, candidate.line, candidate.kind)
      if (keys.has(key)) throw Error(`duplicate official candidate ${candidate.file}:${candidate.line}:${candidate.kind}`)
      keys.add(key)
      candidates.push(candidate)
    }
  }
  if (candidates.length !== inventory.summary.all.declarations)
    throw Error(`official inventory candidate count ${candidates.length} does not match summary ${inventory.summary.all.declarations}`)

  const fixtureByKey = new Map()
  for (const evidence of negativeFixtures) {
    const key = candidateKey(evidence?.file, evidence?.line, evidence?.kind)
    fixtureByKey.set(key, [...(fixtureByKey.get(key) || []), evidence])
  }
  const typedByKey = new Map()
  for (const evidence of typedNonPropositions) {
    const key = candidateKey(evidence?.file, evidence?.line, evidence?.kind)
    typedByKey.set(key, [...(typedByKey.get(key) || []), evidence])
  }
  const proofHoleByKey = new Map()
  for (const evidence of proofHoleDependencies) {
    const key = candidateKey(evidence?.file, evidence?.line, evidence?.kind)
    proofHoleByKey.set(key, [...(proofHoleByKey.get(key) || []), evidence])
  }
  for (const key of [...fixtureByKey.keys(), ...typedByKey.keys(), ...proofHoleByKey.keys()])
    if (!keys.has(key)) throw Error('evidence does not match an exact official candidate key')

  const sourceCache = new Map()
  const sorryLineCache = new Map()
  const records = candidates.map(candidate => {
    const key = candidateKey(candidate.file, candidate.line, candidate.kind)
    const evidence = []
    const invalidReasons = []
    let source = sourceCache.get(candidate.file)
    if (source === undefined) {
      try { source = readSource(candidate.file) } catch { source = null }
      if (typeof source !== 'string') source = null
      sourceCache.set(candidate.file, source)
    }
    if (source === null) invalidReasons.push('candidate source is unavailable')

    const fixtures = fixtureByKey.get(key) || []
    if (source !== null && fixtures.length === 1) {
      const invalid = fixtureEvidenceStatus(fixtures[0], candidate, source, upstreamCommit, readSource)
      if (invalid) invalidReasons.push(`fixture evidence rejected: ${invalid}`)
      else evidence.push({
        kind: 'official-negative-fixture',
        candidateSourceSha256: fixtures[0].candidateSourceSha256.toLowerCase(),
        fixturePath: fixtures[0].fixturePath,
        fixtureLine: fixtures[0].fixtureLine,
        fixtureSha256: fixtures[0].fixtureSha256.toLowerCase(),
        fixtureTestName: fixtures[0].fixtureTestName,
        fixtureTestStatus: fixtures[0].fixtureTestStatus,
        ctestRunId: fixtures[0].ctestRunId,
        ctestReportSha256: fixtures[0].ctestReportSha256.toLowerCase(),
        status: fixtures[0].status,
        expectedOutcome: fixtures[0].expectedOutcome,
        oracle: fixtures[0].oracle
      })
    } else if (source !== null && fixtures.length > 1) invalidReasons.push('multiple fixture records match this candidate')

    let sorryLines = sorryLineCache.get(candidate.file)
    if (sorryLines === undefined) {
      sorryLines = source === null ? new Set() : explicitSorryTokenLines(source)
      sorryLineCache.set(candidate.file, sorryLines)
    }
    const sourceSorryOnLine = sorryLines.has(candidate.line)
    if (sourceSorryOnLine)
      evidence.push({ kind: 'source-sorry-token', sourceLine: candidate.line, token: 'sorry',
        candidateSourceSha256: sha256(source) })

    const proofHoles = proofHoleByKey.get(key) || []
    if (source !== null && proofHoles.length === 1) {
      const invalid = proofHoleEvidenceStatus(proofHoles[0], candidate, source, upstreamCommit)
      if (invalid) invalidReasons.push(`proof-hole evidence rejected: ${invalid}`)
      else evidence.push({ kind: 'kernel-proof-hole-dependency', candidateSourceSha256: proofHoles[0].candidateSourceSha256.toLowerCase(),
        declarationName: proofHoles[0].declarationName, sourceLine: proofHoles[0].sourceLine,
        rejection: proofHoles[0].rejection, surveyRunId: proofHoles[0].surveyRunId,
        surveyArtifactSha256: proofHoles[0].surveyArtifactSha256.toLowerCase() })
    } else if (source !== null && proofHoles.length > 1) invalidReasons.push('multiple proof-hole records match this candidate')

    const typed = typedByKey.get(key) || []
    if (source !== null && typed.length === 1) {
      const invalid = typedEvidenceStatus(typed[0], candidate, source, upstreamCommit, rowByFile.get(candidate.file))
      if (invalid) invalidReasons.push(`typed evidence rejected: ${invalid}`)
      else evidence.push({ kind: 'typed-non-proposition',
        ...reconstructedTypeBinding(candidate, rowByFile.get(candidate.file), source, upstreamCommit),
        type: typed[0].sourceTypeName, sort: 'Type',
        exprSchema: typed[0].exprSchema,
        declarationTypeRawJson: typed[0].declarationTypeRawJson,
        constantName: typed[0].constantName,
        constantTypeRawJson: typed[0].constantTypeRawJson })
    } else if (source !== null && typed.length > 1) invalidReasons.push('multiple typed records match this candidate')

    const selected = evidence.find(item => item.kind === 'official-negative-fixture') ||
      evidence.find(item => item.kind === 'kernel-proof-hole-dependency') ||
      evidence.find(item => item.kind === 'typed-non-proposition')
    if (!selected && sourceSorryOnLine)
      invalidReasons.push('source sorry token alone is lexical evidence and does not confirm an actual proof-hole dependency')
    return {
      ...candidate,
      classification: selected?.kind || 'unclassified',
      independentReason: selected
        ? selected.kind === 'official-negative-fixture'
            ? `pinned official fixture ${selected.fixturePath}:${selected.fixtureLine} passed its expected-failure CTest oracle for this exact candidate key`
            : selected.kind === 'kernel-proof-hole-dependency'
              ? `pinned survey rejection for ${selected.declarationName} records a sorryAx dependency mapped to this exact source line`
              : `Bridge raw ConstantInfo.type and pinned global ${selected.sourceTypeName} signature match the exact source annotation for ${selected.declarationName}`
        : invalidReasons[0] || UNCLASSIFIED_REASON,
      evidence,
      rejectedEvidence: invalidReasons
    }
  }).sort((a, b) => compareText(a.file, b.file) || a.line - b.line || compareText(a.kind, b.kind))

  if (records.length !== candidates.length) throw Error('classification output does not preserve one record per candidate')
  const counts = Object.fromEntries(['kernel-proof-hole-dependency', 'official-negative-fixture',
    'typed-non-proposition', 'unclassified'].map(classification => [classification,
    records.filter(record => record.classification === classification).length]))
  const inventoryDigest = sha256(stableJson(inventory))
  const classificationDigest = sha256(stableJson(records))
  return {
    schemaVersion: 1,
    upstreamCommit,
    inventoryDigest,
    candidateCount: candidates.length,
    outputRecordCount: records.length,
    counts,
    fullyClassified: counts.unclassified === 0,
    proofCredit: 0,
    coverageAdjustment: 0,
    classificationDigest,
    records
  }
}

export function auditPinnedNegativeNonproofFromFiles({ upstreamRoot, inventoryPath, outputPath,
  fixtureEvidencePath = null, typedEvidencePath = null, proofHoleEvidencePath = null }) {
  const root = resolve(upstreamRoot)
  const output = resolve(outputPath)
  const inventoryText = readFileSync(resolve(inventoryPath), 'utf8')
  const inventory = JSON.parse(inventoryText)
  const negativeFixtures = fixtureEvidencePath ? JSON.parse(readFileSync(resolve(fixtureEvidencePath), 'utf8')) : []
  const typedNonPropositions = typedEvidencePath ? JSON.parse(readFileSync(resolve(typedEvidencePath), 'utf8')) : []
  const proofHoleDependencies = proofHoleEvidencePath ? JSON.parse(readFileSync(resolve(proofHoleEvidencePath), 'utf8')) : []
  if (!Array.isArray(inventory?.rows) || !Array.isArray(negativeFixtures) || !Array.isArray(typedNonPropositions) ||
      !Array.isArray(proofHoleDependencies))
    throw Error('inventory rows and evidence files must contain JSON arrays')
  const upstreamCommit = gitOutput(root, ['rev-parse', 'HEAD'])
  const checkedPaths = [
    ...inventory.rows.flatMap(row => [row.file]),
    ...negativeFixtures.map(evidence => evidence.fixturePath)
  ].filter(safeRepoPath)
  verifyCleanSources(root, checkedPaths)
  const report = buildPinnedNegativeNonproofAudit({ inventory, upstreamCommit,
    readSource: file => readFileSync(resolve(root, file), 'utf8'), negativeFixtures, typedNonPropositions,
    proofHoleDependencies })
  report.inventoryFileSha256 = sha256(inventoryText)
  writeFileSync(output, JSON.stringify(report, null, 2) + '\n')
  return report
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [upstreamRoot, inventoryPath, outputPath, fixtureEvidencePath = null,
      typedEvidencePath = null, proofHoleEvidencePath = null] = process.argv.slice(2)
    if (!upstreamRoot || !inventoryPath || !outputPath)
      throw Error('usage: node pinned-negative-nonproof-audit.mjs <pinned-upstream-root> <inventory.json> <output.json> [negative-fixtures.json] [typed-nonpropositions.json] [proof-hole-dependencies.json]')
    const report = auditPinnedNegativeNonproofFromFiles({ upstreamRoot, inventoryPath, outputPath,
      fixtureEvidencePath, typedEvidencePath, proofHoleEvidencePath })
    console.log(JSON.stringify({ output: resolve(outputPath), candidates: report.candidateCount,
      counts: report.counts, fullyClassified: report.fullyClassified,
      classificationDigest: report.classificationDigest, proofCredit: 0, coverageAdjustment: 0 }))
  } catch (error) {
    console.error(error.stack || error)
    process.exitCode = 1
  }
}
