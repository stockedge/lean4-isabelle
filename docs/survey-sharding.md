# Full survey sharding

The manual full survey uses the opt-in `balanced-v1` partition with 20 shards. It assigns inventory rows by candidate count using deterministic largest-first scheduling. Files with more than 800 candidates receive an exclusive shard; the remaining files are assigned to the least-loaded remaining shard. Ties use inventory order and then shard number. Empty files are not survey inputs.

The assignment changes only which job runs a file. Candidate order and the `SurveyN` theory ID still come from the original candidate index, so result identities remain stable. `survey.mjs` writes `survey/partition.json` for each new-layout shard. The reporter and comparator recompute the assignment from the pinned inventory and reject missing, malformed, inconsistent, or misplaced partition artifacts.

The 4-, 8-, and 16-shard modulo layouts remain available for prior and specialized campaigns. They do not use partition metadata and retain the old `index % shardCount` assignment. The full workflow selects `balanced-v1`; focused campaigns continue to use their previous execution paths.

For a 20-shard artifact directory, run:

```sh
node report.mjs path/to/run --require-oracles
node compare-surveys.mjs path/to/run-a path/to/run-b --shards=20
```

The current pinned inventory assigns 23,039 candidates in 2,530 files. The 875-candidate `tests/elab_bench/grind_bitvec2.lean` and 855-candidate `tests/lean/grind/experiments/bitvec.lean` files each have their own shard. The other 21,309 candidates are distributed across the remaining 18 shards at 1,183–1,184 candidates per shard. No candidate file is omitted.

See [the 20-shard run 52734356523](full-survey-20-shards.md) for a report generated from all 20 downloaded artifacts, its partial-coverage failure status, and a reproducible command sequence.
