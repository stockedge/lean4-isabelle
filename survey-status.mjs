export function surveyFailureStatus({ candidateCount, programs, missing, sources, log, error }) {
  const sourceNames = sources.map(([, name]) => name)
  const programNames = programs.map(line => line.slice('PROGRAM '.length).trim())
  const fullyAccountedPrograms = programs.length === candidateCount && missing.length === 0 &&
    sources.length === candidateCount && new Set(sourceNames).size === sourceNames.length &&
    new Set(programNames).size === programNames.length &&
    [...sourceNames].sort().join('\n') === [...programNames].sort().join('\n')
  if (fullyAccountedPrograms &&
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
