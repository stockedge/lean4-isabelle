// Bounded, deterministic bisection for a translator process that times out on
// an exact manifest. Every leaf retains its original source line numbers.
export async function recoverTimedOutManifest(lines, runAttempt, {
  maxAttempts = 9,
  maxDurationMs = 180_000,
  perAttemptTimeoutMs = 45_000,
  initialTimedOut = true,
  now = () => Date.now()
} = {}) {
  if (!Array.isArray(lines) || !lines.length ||
      lines.some(line => !Number.isSafeInteger(line) || line < 1) ||
      new Set(lines).size !== lines.length) throw new RangeError('manifest lines must be unique positive integers')
  if (typeof runAttempt !== 'function' || !Number.isSafeInteger(maxAttempts) || maxAttempts < 1 ||
      !Number.isSafeInteger(maxDurationMs) || maxDurationMs < 1 ||
      !Number.isSafeInteger(perAttemptTimeoutMs) || perAttemptTimeoutMs < 1)
    throw new RangeError('invalid manifest recovery limits')

  const started = now()
  const queue = []
  if (initialTimedOut && lines.length > 1) {
    const mid = Math.floor(lines.length / 2)
    queue.push(lines.slice(0, mid), lines.slice(mid))
  } else if (initialTimedOut) queue.push([...lines])
  else queue.push([...lines])
  const outcomes = []
  let attempts = initialTimedOut ? 1 : 0 // the original whole-manifest attempt may already have timed out

  while (queue.length) {
    const subset = queue.shift()
    const remainingMs = maxDurationMs - (now() - started)
    if (attempts >= maxAttempts || remainingMs <= 0) {
      outcomes.push({ lines: subset, status: 'retry-cap' })
      while (queue.length) outcomes.push({ lines: queue.shift(), status: 'retry-cap' })
      break
    }
    const timeoutMs = Math.min(perAttemptTimeoutMs, remainingMs)
    let result
    try { result = await runAttempt([...subset], timeoutMs) }
    catch (error) { result = { status: 'failed', error: String(error) } }
    attempts++
    if (result?.ok) {
      outcomes.push({ lines: subset, status: 'ok', value: result.value })
    } else if (result?.timedOut && subset.length > 1) {
      const mid = Math.floor(subset.length / 2)
      queue.unshift(subset.slice(mid))
      queue.unshift(subset.slice(0, mid))
    } else {
      outcomes.push({ lines: subset, status: result?.timedOut ? 'timeout' : 'failed',
        ...(result?.error ? { error: String(result.error) } : {}),
        ...(result?.value !== undefined ? { value: result.value } : {}) })
    }
  }
  return { attempts, outcomes }
}

// Give large manifests that visibly contain many WP proof steps a larger,
// still finite recovery window. This is based only on source structure, so it
// applies equally to any fixture with the same workload shape.
export function manifestRecoveryLimits({ lineCount, source, platform = process.platform }) {
  if (!Number.isSafeInteger(lineCount) || lineCount < 0 || typeof source !== 'string')
    throw new RangeError('invalid manifest recovery workload')
  const defaultAttemptTimeoutMs = platform === 'win32' ? 300_000 : 45_000
  const wpSteps = source.match(/\b(?:vcgen|spec)\b/g)?.length ?? 0
  const hasWpImport = /\bimport\s+Std\.WP\b/.test(source)
  if (lineCount < 32 || !hasWpImport || wpSteps < 8) {
    return { maxAttempts: 9, maxDurationMs: 180_000,
      perAttemptTimeoutMs: defaultAttemptTimeoutMs }
  }
  return {
    maxAttempts: Math.min(25, Math.max(13, 9 + Math.ceil(lineCount / 4))),
    maxDurationMs: Math.min(720_000, Math.max(360_000, lineCount * 9_000)),
    perAttemptTimeoutMs: 90_000
  }
}

export function manifestRecoveryAccounting(lines, outcomes) {
  const expected = [...lines].sort((a, b) => a - b)
  const seen = outcomes.flatMap(outcome => outcome.lines).sort((a, b) => a - b)
  const unique = new Set(seen)
  return { exact: expected.length === seen.length && expected.every((line, i) => line === seen[i]) && unique.size === seen.length,
    recovered: outcomes.filter(outcome => outcome.status === 'ok').flatMap(outcome => outcome.lines),
    unresolved: outcomes.filter(outcome => outcome.status !== 'ok').flatMap(outcome => outcome.lines) }
}

export function manifestSourceAccounting(expectedCounts, chunks) {
  const actual = new Map()
  const names = new Set()
  let invalid = false
  for (const chunk of chunks) for (const row of chunk.sources) {
    if (!chunk.lines.includes(row.line) || names.has(row.name)) invalid = true
    names.add(row.name)
    actual.set(row.line, (actual.get(row.line) || 0) + 1)
  }
  const missing = []
  for (const [line, count] of expectedCounts) {
    if ((actual.get(line) || 0) < count) missing.push(line)
    else if ((actual.get(line) || 0) > count) invalid = true
  }
  for (const line of actual.keys()) if (!expectedCounts.has(line)) invalid = true
  return { exact: !invalid && missing.length === 0, invalid, missing,
    actual: [...actual].sort(([a], [b]) => a - b) }
}

// Source provenance belongs to the logical recovery part, so every later
// bisection or per-lemma split must carry it to each child unchanged.
export function inheritedManifestPartMetadata(part) {
  return {
    ...(part.sourceTheory ? { sourceTheory: part.sourceTheory } : {}),
    ...(part.sourceArtifact ? { sourceArtifact: part.sourceArtifact } : {}),
    ...(part.sourceHash ? { sourceHash: part.sourceHash } : {}),
    ...(part.manifestLines ? { manifestLines: [...part.manifestLines] } : {})
  }
}

export function explicitNoTheoremCoverage(lines, log, spawnError = false) {
  if (spawnError || !log.includes('uncaught exception: no named theorems')) return false
  const sources = [...log.matchAll(/^SOURCE (\d+) (.+)$/gm)].map(match => ({ line: Number(match[1]), name: match[2] }))
  const rejected = log.split(/\r?\n/).filter(line => line.startsWith('REJECT '))
    .map(line => line.trim().split(/\s+/)[2]).filter(Boolean)
  const programs = log.split(/\r?\n/).filter(line => line.startsWith('PROGRAM '))
    .map(line => line.slice('PROGRAM '.length).trim())
  const mapped = log.split(/\r?\n/).filter(line => /^l\d+ .* (true|false)$/.test(line))
  return mapped.length === 0 && sources.length === lines.length &&
    new Set(sources.map(row => row.line)).size === lines.length && lines.every(line => sources.some(row => row.line === line)) &&
    new Set(sources.map(row => row.name)).size === sources.length &&
    sources.every(row => [...rejected, ...programs].filter(name => name === row.name).length === 1)
}
