import {readFileSync} from 'node:fs'
import {assertCompleteCoverage} from './strict-proof-evidence.mjs'

const path=process.argv[2]
if(!path)throw Error('usage: node strict-proof-coverage-gate.mjs REPORT.json')
const report=JSON.parse(readFileSync(path,'utf8'))
assertCompleteCoverage(report)
console.log(`Full strict accounting coverage: ${report.inventoryCandidates} candidates classified; `+
  `${report.exactProofTermsAccepted} accepted and Isabelle checked, ${report.exactProofTermsRejected} explicitly rejected; `+
  `${report.acceptedReplaysWithoutSourceCertificates} accepted replays without source certificates.`)
