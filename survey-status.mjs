export function surveyFailureStatus({ candidateCount, programs, missing, sources, log, error }) {
  const seen = new Set(sources.map(([line]) => line))
  if (programs.length === candidateCount && missing.length === 0 && seen.size === sources.length &&
      log.includes('no named theorems')) return 'program-only'
  if (error) return 'resource-error'
  if (log.includes('forbidden axiom')) return 'axiom-rejected'
  // Lean parser/elaborator diagnostics can mention an "unsupported" source
  // expression while failing to compile the bridge itself. Such a process
  // never reached the translation rejection path.
  if (/^.*\.lean:\d+:\d+:\s*error:/m.test(log)) return 'frontend-or-driver-error'
  if (log.includes('unsupported')) return 'unsupported'
  if (log.includes('no named theorems')) return 'no-theorems'
  return 'frontend-or-driver-error'
}
