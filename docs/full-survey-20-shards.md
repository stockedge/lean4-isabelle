# Full survey evidence: 20 shards

## Latest complete artifact set

The latest downloaded 20-shard artifact set is [run 52831410259](https://github.com/stockedge/lean4-isabelle/actions/runs/52831410259), from translator commit `8751c34ea35650f189ec6e26ca1b85ca2964f9d9` and pinned Lean source commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Shard 12 came from attempt 2. The other shards came from attempt 1. This is evidence for that tested commit and does not include later branch changes or focused-run results. All 20 shard directories were compared against [run 52786144099](https://github.com/stockedge/lean4-isabelle/actions/runs/52786144099). Both reports verified with no issues. Verified declarations rose from 11,435 to 11,457, a net gain of 22. The newer run added 34 verified declarations and lost 12 relative to the earlier run.

The latest report credits 11,457 of 23,039 candidates, with 1,840 proof-guided and 9,617 independently reproved. The sum is `1,840 + 9,617 = 11,457`. An independent focused run, [52828219048](https://github.com/stockedge/lean4-isabelle/actions/runs/52828219048), checked 274 of 2,056 declarations across 177 files and no whole files. Those focused results are not included in the full-run total. It used translator commit `e943a639004f248de64119c82d61320ed13dd50d`.

To reproduce its aggregate, check out that translator revision, download the eight shard artifacts, and rerun the aggregator.

```sh
git worktree add ../frontend-evidence-52828219048 e943a639004f248de64119c82d61320ed13dd50d
cd ../frontend-evidence-52828219048
gh run download 52828219048 --pattern 'frontend-evidence-shard-*' --dir build/frontend-evidence/shards
node frontend-evidence-aggregate.mjs frontend-evidence-manifest.json build/frontend-evidence/shards build/frontend-evidence/aggregate.json
```

This run still failed the workflow's full-coverage gate. The report validates the downloaded evidence and oracle guards; it does not turn incomplete coverage into a passing survey. As with the earlier run below, survey inventory is heuristic and the HOL check proves the translated proposition, not general semantic preservation from Lean.

Reproduce the report and comparison from separate artifact directories.

```sh
gh run download 52831410259 -D survey22
gh run download 52786144099 -D survey21
node report.mjs survey22 --require-oracles
node compare-surveys.mjs survey21 survey22 --shards=20 --allow-legacy-recovery-source
```

`--allow-legacy-recovery-source` is an explicit compatibility mode for older recovery artifacts that omitted `.recovery-source` files. The reporter accepts a missing snapshot only when the recorded SHA-256 matches the named original unsplit recovery theory byte-for-byte; missing or mismatched evidence remains an error. The report generated from run 52831410259 is checked in as `coverage.json` (SHA-256 `a65a71d4ec7e8d50ea11cc3dd23a5cf785bb54c3be65d49a2f4d38a08aca79b8`). The strict report and comparison both passed with `reportVerified` true and no issues.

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
