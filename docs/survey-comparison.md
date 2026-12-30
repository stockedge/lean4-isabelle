# Comparing survey artifacts

Run the read-only comparator with two artifact roots. The shard counts can differ, for example when comparing a historical four-shard survey to a current eight-shard survey:

```sh
node compare-surveys.mjs ../survey15 ../survey16 --left-shards=4 --right-shards=8
```

The command writes a JSON comparison to stdout and exits with status 2 if either run has missing or malformed evidence. It does not write `coverage.json` or alter the artifact directories.

Each run must use the pinned upstream Lean inventory, and both inventories must match. The comparator checks each shard's result records, reports missing inputs and summaries, validates checked theory text and oracle guards against its recorded mappings, and checks unconfirmed parts separately. For a complete run, it also runs `report.mjs --require-oracles` from a temporary directory so that the existing strict report checks do not overwrite a workspace file.

`artifact-verified` counts only declarations whose result identifies a checked part, whose theory artifact matches the recorded source mapping, and whose theorem has an oracle guard. `unconfirmed` counts declarations recorded in unconfirmed parts. A file can be `mixed` when it contains both kinds. Files with no result are `missing`; malformed or inconsistent checked artifacts are `error`. A missing summary or input keeps the run incomplete even when other artifacts verify.

The pinned inventory records declarations directly associated with `#guard_msgs`
and an exact expected error. The source extraction still processes every
candidate. Only a candidate with no emitted Lean source is classified as an
unresolved guarded declaration; a source that Lean did emit remains eligible
for translation and oracle-checked proof credit. `guarded-unverified` and
mutual-command siblings stay separate from exact expected errors, and an
unresolved guarded declaration prevents a file from being called
`batch-checked`.
