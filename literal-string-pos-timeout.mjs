// Keep the ordinary survey timeout for every fixture except a command that
// visibly asks Lean to reduce a literal string position lookup.
export function hasLiteralStringPosGetCandidate(source, candidateLines) {
  if (typeof source !== 'string' || !Array.isArray(candidateLines) || candidateLines.length === 0) return false
  const lines = source.split(/\r?\n/)
  const starts = [...new Set(candidateLines)].filter(line => Number.isSafeInteger(line) && line > 0 && line <= lines.length)
  for (const line of starts) {
    const start = line - 1
    const next = starts.filter(other => other > line).sort((a, b) => a - b)[0]
    const end = next ? next - 1 : Math.min(lines.length, start + 24)
    const command = lines.slice(start, end).join('\n')
    // Require a quoted literal, a numeral position, and the `.get` projection
    // in the same candidate command. This only changes runtime allowance.
    if (/(?:"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*')\s*\.pos\s*⟨\s*\d+\s*⟩[\s\S]*?\)\s*\.get\b/.test(command)) return true
  }
  return false
}
