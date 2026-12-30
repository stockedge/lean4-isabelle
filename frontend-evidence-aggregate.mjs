#!/usr/bin/env node
import { readFileSync, writeFileSync, readdirSync, statSync } from 'node:fs'
import { resolve, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { aggregateFrontendEvidenceReports } from './frontend-evidence.mjs'

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const [manifestPath, artifactsRoot, outputPath, ...options] = process.argv.slice(2)
    if (!manifestPath || !artifactsRoot || !outputPath)
      throw Error('usage: node frontend-evidence-aggregate.mjs <manifest.json> <downloaded-shards-dir> <report.json> [--shards N]')
    let shardCount = 8
    if (options.length) {
      if (options.length !== 2 || options[0] !== '--shards' || !/^\d+$/.test(options[1]))
        throw Error('expected --shards N')
      shardCount = Number(options[1])
    }
    const manifest = JSON.parse(readFileSync(manifestPath, 'utf8'))
    const root = resolve(artifactsRoot)
    const shards = readdirSync(root).filter(name => name.startsWith('frontend-evidence-shard-') &&
      statSync(join(root, name)).isDirectory()).map(name => ({
        report: JSON.parse(readFileSync(join(root, name, 'frontend-evidence-report.json'), 'utf8')),
        artifactRoot: join(root, name, 'recovery')
      }))
    const report = aggregateFrontendEvidenceReports({ manifest, shards, shardCount })
    writeFileSync(resolve(outputPath), JSON.stringify(report, null, 2) + '\n')
    console.log(JSON.stringify(report.totals, null, 2))
  } catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode = 1 }
}
