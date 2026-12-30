# Full survey evidence: 20 shards

## Latest complete artifact set

The latest downloaded 20-shard artifact set is [run 52786144099](https://github.com/stockedge/lean4-isabelle/actions/runs/52786144099), from translator commit `179017e67d1afaf2a692739847ecd55c8c9ba23a` and pinned Lean source commit `6be762c4573d467cf3159beda61a8e74cc269a36`. It is evidence for that tested commit. It does not include changes made later on this branch or add any focused-run results. All 20 shard directories were compared against the earlier [run 52734356523](https://github.com/stockedge/lean4-isabelle/actions/runs/52734356523). The comparison reports both runs verified with no issues. Verified declarations rose from 11,326 to 11,435 while unconfirmed declarations fell from 1,515 to 1,511. Mixed files rose from 160 to 164, not-proved files fell from 1,304 to 1,284, unconfirmed files stayed at 72, and artifact-verified files rose from 994 to 1,010.

The latest report credits 11,435 of 23,039 candidates, with 1,840 proof-guided and 9,595 independently reproved. The sum is `1,840 + 9,595 = 11,435`. Compared with run 52734356523, 36 files gained 125 verified declarations and five files lost 16, for a net gain of 109. The file-level losses were `simp_arith1` (1), `grind_ctorIdx` (5), `simprocSInt` (4), `simprocUInt` (4), and `sym_simp_2` (2). Later targeted runs addressed some of these losses, including runs [52816381213](https://github.com/stockedge/lean4-isabelle/actions/runs/52816381213), [52804056668](https://github.com/stockedge/lean4-isabelle/actions/runs/52804056668), and [52805105340](https://github.com/stockedge/lean4-isabelle/actions/runs/52805105340). Those separate results are not added to this full-run aggregate.

This run still failed the workflow's full-coverage gate. The report validates the downloaded evidence and oracle guards; it does not turn incomplete coverage into a passing survey. As with the earlier run below, survey inventory is heuristic and the HOL check proves the translated proposition, not general semantic preservation from Lean.

Reproduce the report and comparison from separate artifact directories.

```sh
gh run download 52786144099 -D survey21
gh run download 52734356523 -D survey20
node report.mjs survey21 --require-oracles --allow-legacy-recovery-source
node compare-surveys.mjs survey20 survey21 --shards=20 --allow-legacy-recovery-source
```

`--allow-legacy-recovery-source` is an explicit compatibility mode for older recovery artifacts that omitted `.recovery-source` files. The reporter accepts a missing snapshot only when the recorded SHA-256 matches the named original unsplit recovery theory byte-for-byte; missing or mismatched evidence remains an error. The report generated from run 52786144099 is checked in as `coverage.json` (SHA-256 `dc2e99a5e6e9e1d243564a94aa0d350bad917db6a94fcb2db7d8dd17809d8406`).

## Earlier complete artifact set

The [20-shard full survey run 52734356523](https://github.com/stockedge/lean4-isabelle/actions/runs/52734356523) used workflow commit `4ee485283d09cd87eba73188c26112240dec10cf` and the pinned Lean source commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shard artifacts were downloaded and `node report.mjs survey20 --require-oracles` completed successfully.

The report covers 23,039 declaration candidates in 2,530 files from the pinned `tests/` and `doc/examples/` trees. Isabelle independently checked 11,326 translated statements: 1,840 proof-guided and 9,486 reproved. Another 11,713 candidates did not receive verified credit. The report classifies files as follows:

| File result | Count |
| --- | ---: |
| Batch checked | 633 |
| Partial checked | 520 |
| Unsupported | 399 |
| Frontend or driver error | 177 |
| Batch unconfirmed | 72 |
| Axiom rejected | 479 |
| Resource error | 7 |
| Program only | 99 |
| Negative suite | 125 |
| No theorems | 11 |
| Unreachable partial checked | 1 |
| Unreachable after `#exit` | 5 |
| Expected HOL rejection | 2 |

Compared with the `coverage.json` at the branch base before run 52734356523, the verified total rose from 7,449 to 11,326, an increase of 3,877. Proof-guided results increased by 760 and reproved results by 3,117. File statuses changed from 543 to 633 batch checked, 344 to 520 partial checked, 218 to 72 batch unconfirmed, and 487 to 399 unsupported. The earlier report had 13 count mismatches. This report had none. These totals came from the complete run 52734356523 artifact set only and did not combine declarations across runs.

GitHub marked the workflow run as failed at the survey step. The standalone reporter accepted the downloaded artifacts and passed `--require-oracles`, which checks that credited generated statements have their expected oracle guards. The failure status and remaining unverified candidates mean this is partial translation coverage, not a successful full-suite proof translation. The survey uses a heuristic declaration inventory and does not compare every translated proposition with an independent source statement oracle. Isabelle checks the translated HOL statement, not the original Lean proof certificate or general semantic preservation.

To reproduce the historical report from Actions run 52734356523:

```sh
gh run download 52734356523 -D survey20
node report.mjs survey20 --require-oracles
```

The reporter validates the pinned inventory, all 20 balanced-shard assignments, and the proof and oracle evidence before writing `coverage.json`.
