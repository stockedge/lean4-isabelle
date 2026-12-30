# Comparing survey artifacts

Run the read-only comparator with two artifact roots:

```sh
node compare-surveys.mjs ../survey15 ../survey16 --shards=4
```

The command writes a JSON comparison to stdout and exits with status 2 if either run has missing or malformed evidence. It does not write `coverage.json` or alter the artifact directories.

Each run must have the same Lean inventory. The comparator checks each shard's result records, reports missing inputs and summaries, and validates checked theory text against its recorded mappings. For a complete run using the pinned inventory commit, it also runs `report.mjs` from a temporary directory so that the existing strict report checks do not overwrite a workspace file.

`artifact-verified` counts only declarations whose result identifies a checked part and whose theory artifact matches the recorded source mapping. `unconfirmed` counts declarations recorded in unconfirmed parts. A file can be `mixed` when it contains both kinds. Files with no result are `missing`; malformed or inconsistent checked artifacts are `error`. A missing summary or input keeps the run incomplete even when other artifacts verify.
