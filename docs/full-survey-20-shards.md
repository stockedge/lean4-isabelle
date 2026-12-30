# Full survey evidence: 20 shards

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

Compared with the checked-in `coverage.json` at the branch base, the verified total rose from 7,449 to 11,326 (+3,877): proof-guided results increased by 760 and reproved results by 3,117. File statuses changed from 543 to 633 batch checked, 344 to 520 partial checked, 218 to 72 batch unconfirmed, and 487 to 399 unsupported. The previous report had 13 count mismatches; this report has none. These totals come from the full current artifact set only; they do not combine declarations across runs.

GitHub marked the workflow run as failed at the survey step. The standalone reporter accepted the downloaded artifacts and passed `--require-oracles`, which checks that credited generated statements have their expected oracle guards. The failure status and remaining unverified candidates mean this is partial translation coverage, not a successful full-suite proof translation. The survey uses a heuristic declaration inventory and does not compare every translated proposition with an independent source statement oracle. Isabelle checks the translated HOL statement, not the original Lean proof certificate or general semantic preservation.

To reproduce the checked-in coverage artifact from the Actions run:

```sh
gh run download 52734356523 -D survey20
node report.mjs survey20 --require-oracles
```

The reporter validates the pinned inventory, all 20 balanced-shard assignments, and the proof and oracle evidence before writing `coverage.json`.
