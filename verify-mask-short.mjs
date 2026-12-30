import assert from 'node:assert/strict'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'

const source = readFileSync('Bridge.lean', 'utf8')
const marker = 'let natMask := r#"'
const start = source.indexOf(marker)
assert.ok(start >= 0, 'natural mask prelude missing from Bridge.lean')
const bodyStart = start + marker.length
const end = source.indexOf('\nmethod_setup bridge_nat_mask', bodyStart)
assert.ok(end > bodyStart, 'natural mask helper boundary missing')
const helpers = source.slice(bodyStart, end)
assert.match(helpers, /bit \(\(2::nat\)\^m - Suc 0\)/)
assert.match(helpers, /One_nat_def\[symmetric\]/)
assert.ok(helpers.includes('cases "n \\<le> i"'))
assert.match(helpers, /have index_eq: "n \+ \(i - n\) = i"/)
assert.match(helpers, /add_diff_inverse_nat/)

const directory = 'build/mask-short'
mkdirSync(directory, {recursive: true})
writeFileSync(`${directory}/MaskShort.thy`,
  `theory MaskShort imports Main "HOL.Rat" begin\nunbundle bit_operations_syntax\n${helpers}\nend\n`)
