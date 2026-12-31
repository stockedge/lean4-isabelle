import { resolve } from 'node:path'

export function usesVerifLakeProject(file) {
  return file === 'tests/verif' || file.startsWith('tests/verif/')
}

export function verifProjectRoot(upstreamRoot) {
  return resolve(upstreamRoot, 'tests/verif')
}

export function verifBuildCommand(lake = 'lake') {
  return { command: lake, args: ['build', '--wfail'] }
}

export function verifBuildFailure(result) {
  if (!result.error && result.status === 0) return undefined
  const log = `${result.stdout || ''}\n${result.stderr || ''}`.trim()
  return (result.error?.message || log || `lake build exited with status ${result.status}`).slice(-2000)
}

export function surveyInvocation({ file, root, bridge, input, output, manifest, base, lean = 'lean', lake = 'lake', officialElab = false, strictProofTerms = false }) {
  if (officialElab && strictProofTerms) throw Error('strict proof-term mode is not yet combined with official elab mode')
  if (officialElab && usesVerifLakeProject(file)) throw Error('official elab mode is not available for Verif Lake files')
  const mode = strictProofTerms ? '--survey-strict-proof-terms' : officialElab ? '--survey-official' : '--survey'
  const args = ['--run', bridge, mode, input, output, manifest]
  if (usesVerifLakeProject(file)) {
    return { command: lake, args: ['env', 'lean', ...args], cwd: verifProjectRoot(root) }
  }
  return { command: lean, args, cwd: base }
}
