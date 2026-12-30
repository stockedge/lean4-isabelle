import assert from 'node:assert/strict'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {resolve} from 'node:path'

const input = resolve('build/modular-cancel/Replay.thy')
const lines = readFileSync(input, 'utf8').split(/\r?\n/)
const l0 = lines.findIndex(line => /^lemma l0:/.test(line))
assert.ok(l0 > 0, 'generated modular theory must contain helper lemmas before l0')
const helpers = [...lines.slice(0, l0), 'end', ''].join('\n')

function theoremBlock(name) {
  const start = lines.findIndex(line => line.startsWith(`lemma ${name}:`))
  assert.ok(start >= 0, `missing generated ${name}`)
  let end = lines.findIndex((line, index) => index > start && (/^lemma l\d+:/.test(line) || line === 'end'))
  if (end < 0) end = lines.length
  return [...lines.slice(0, l0), ...lines.slice(start, end), 'end', ''].join('\n')
}

const stages = [
  ['helpers', helpers],
  ...['l2', 'l3', 'l4', 'l5'].map(name => [name, theoremBlock(name)]),
  ['full', null]
]
const timeoutMs = 120_000
const failures = []

for (const [name, theory] of stages) {
  const directory = name === 'full' ? resolve('build/modular-cancel') : resolve(`build/modular-cancel-diagnostics/${name}`)
  if (theory !== null) {
    mkdirSync(directory, {recursive: true})
    writeFileSync(resolve(directory, 'Replay.thy'), theory, 'utf8')
    writeFileSync(resolve(directory, 'ROOT'), `session ModularCancel${name.toUpperCase()} = HOL + theories Replay\n`, 'utf8')
  }

  const started = Date.now()
  console.log(`Starting modular-cancel stage ${name} (timeout ${timeoutMs}ms)`)
  const result = spawnSync('timeout', ['--signal=TERM', '--kill-after=5s', `${timeoutMs / 1000}s`,
    'isabelle', 'build', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-D', directory], {
    encoding: 'utf8', timeout: timeoutMs + 10_000, maxBuffer: 4_000_000
  })
  const elapsed = Date.now() - started
  if (result.stdout) process.stdout.write(result.stdout)
  if (result.stderr) process.stderr.write(result.stderr)
  if (result.error || result.status !== 0) {
    const session = name === 'full' ? 'ModularCancel' : `ModularCancel${name.toUpperCase()}`
    const log = spawnSync('isabelle', ['build_log', '-H', 'Error', session], {
      encoding: 'utf8', timeout: 15_000, maxBuffer: 1_000_000
    })
    if (log.stdout) process.stdout.write(log.stdout)
    if (log.stderr) process.stderr.write(log.stderr)
    const detail = result.error ? result.error.message : result.status === 124 ? `timeout after ${timeoutMs}ms` : `exit status ${result.status}`
    failures.push(`${name}: ${detail} after ${elapsed}ms`)
    console.error(`modular-cancel stage ${failures.at(-1)}`)
    continue
  }
  console.log(`Finished modular-cancel stage ${name} in ${elapsed}ms`)
}

if (failures.length) {
  console.error(`modular-cancel diagnostics failed: ${failures.join('; ')}`)
  process.exitCode = 1
}
