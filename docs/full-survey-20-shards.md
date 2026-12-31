# Full survey evidence: 20 shards

## Latest complete artifact set

The latest downloaded 20-shard artifact set is [run 52898217231](https://github.com/stockedge/lean4-isabelle/actions/runs/52898217231), from translator commit `3f0635fc99acb203b0a592a7210b5502b310520f` and pinned Lean source commit `6be762c4573d467cf3159beda61a8e74cc269a36`. This is evidence for that tested commit and does not include focused-run results. Its strict report and comparison with [run 52871565445](https://github.com/stockedge/lean4-isabelle/actions/runs/52871565445) both passed with `reportVerified` true and no issues. By theorem name, the newer run gained 107 verified declarations and lost three. The report checked 11,611 of 23,039 candidates, with 1,918 guided and 9,693 reproved. Partial-file status remains metadata about the file result; it does not mean every declaration in that file was verified. The Actions run ended in failure because full translation coverage remains incomplete.

The report generated from run 52898217231 is `coverage.json` (SHA-256 `155caef09e2b35f05b8c15bb7888b573e4387cfe4da14dc9e1d698b886f83ae5`). Focused-run results are not included in this full-run total.

The previous complete run, 52871565445, credited 11,507 of 23,039 candidates, with 1,846 proof-guided and 9,661 independently reproved. The sum is `1,846 + 9,661 = 11,507`. Its separate focused results from runs 52881942898 and 52894483641 were not included in that full-run total.

The earlier independent focused run, [52828219048](https://github.com/stockedge/lean4-isabelle/actions/runs/52828219048), checked 274 of 2,056 declarations across 177 files and no whole files. It used translator commit `e943a639004f248de64119c82d61320ed13dd50d` and is not included in either full-run total.

To reproduce that earlier focused aggregate, check out its translator revision, download the eight shard artifacts, and rerun the aggregator.

```sh
git worktree add ../frontend-evidence-52828219048 e943a639004f248de64119c82d61320ed13dd50d
cd ../frontend-evidence-52828219048
gh run download 52828219048 --pattern 'frontend-evidence-shard-*' --dir build/frontend-evidence/shards
node frontend-evidence-aggregate.mjs frontend-evidence-manifest.json build/frontend-evidence/shards build/frontend-evidence/aggregate.json
```

This run still failed the workflow's full-coverage gate. The report validates the downloaded evidence and oracle guards; it does not turn incomplete coverage into a passing survey. As with the earlier run below, survey inventory is heuristic and the HOL check proves the translated proposition, not general semantic preservation from Lean.

Reproduce the latest report and comparison from separate artifact directories.

```sh
gh run download 52898217231 -D survey25
gh run download 52871565445 -D survey24
node report.mjs survey25 --require-oracles
node compare-surveys.mjs survey24 survey25 --shards=20
```

The report generated from run 52898217231 is checked in as `coverage.json`. The strict report and comparison both passed with `reportVerified` true and no issues.

## Previous complete artifact set

Run 52871565445 was tested at translator commit `3d25fbc8f0f7093053cc0de65a498bd22b56c6fa`. It checked 11,507 of 23,039 candidates, with 1,846 guided and 9,661 reproved. Its aggregate is retained in the history of this report but is not the current `coverage.json`.

Run 52849232608 was tested at translator commit `df7304cc8647b517b83ef0e5d78dda78f436d0b5`. It checked 11,476 of 23,039 candidates, with 1,841 guided and 9,635 reproved. Its aggregate is retained in the history of this report but is not the current `coverage.json`.

Run 52831410259 was tested at translator commit `8751c34ea35650f189ec6e26ca1b85ca2964f9d9`. Shard 12 came from attempt 2 and the other shards from attempt 1. It checked 11,457 of 23,039 candidates, with 1,840 guided and 9,617 reproved. Its aggregate is retained in the history of this report but is not the current `coverage.json`.

## Older baseline artifact set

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
