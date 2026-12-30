# Joint survey and frontend recovery coverage

`frontend-joint-coverage.mjs` joins the ordinary complete 20-shard survey with frontend recovery evidence. The ordinary survey remains the source of the official candidate denominator and retains every original file status, source, rejection, program, unmapped declaration, and missing line. Recovery contributes verified declarations only for files whose ordinary result from the selected run is `frontend-or-driver-error` and contains no mapped source.

The join fails closed unless both artifact sets agree on the pinned Lean commit, the exact inventory SHA-256, the `Bridge.lean` SHA-256, and the source commit used by their workflows. The integrated workflow also checks the supplied normal run ID against shard metadata and the GitHub Actions API (`survey.yml`, completed status, matching `head_sha`); a failed proof conclusion is allowed when all artifacts are present. It requires all ordinary shards and their shared run ID, candidate multiplicity equality, and independent Isabelle/oracle evidence. Each ordinary Isabelle batch records its own immutable `ROOT` snapshot, theory hashes, log hash, and `Finished LeanSurvey` marker. The join checks every credited batch against that exact evidence, so the last overwritten `ROOT` cannot stand in for earlier batches. Re-run attempts may differ by shard; the report retains every shard attempt. Frontend results remain marked as partial-file evidence; they never change an ordinary failure into a full-file check. The combined total is the ordinary verified count plus supplemental frontend declarations, with the ordinary error and recovery accounting attached to each file.

## Reproduce

Use `.github/workflows/frontend-joint-evidence.yml` after the ordinary survey artifacts are available. Enter the normal survey run ID even when its proof gate failed. The workflow downloads all 20 shards, selects current frontend errors with zero mappings from the complete ordinary results, and creates recovery jobs only for those files. It derives the recovery manifest from every current inventory row, so new frontend errors enter the recovery set and formerly failing files drop out automatically. If the current error set is empty, the workflow emits zero supplemental credit. A shard may be re-run within the same GitHub run; shards with a different run ID, source commit, inventory hash, or Bridge hash are rejected.

For an offline local reproduction, download the complete normal run and run the selection before any recovery. Supply the expected run ID and source commit when you know them; omitting these flags still requires internally consistent per-shard identity metadata.

```sh
gh run download NORMAL_RUN_ID --repo stockedge/lean4-isabelle --dir build/normal --pattern 'survey-*'
node frontend-joint-coverage.mjs --select build/normal frontend-evidence-manifest.json build/frontend-active-manifest.json \
  --expect-run-id NORMAL_RUN_ID --expect-source-commit SOURCE_COMMIT
```

Run `frontend-evidence.mjs` on `build/frontend-active-manifest.json` using the shard count `min(8, number of selected files)`, aggregate the shard artifacts, then run the join. When the selected manifest is empty, do not start recovery jobs; the join accepts an empty recovery artifact directory and reports zero supplemental credit. `.github/workflows/frontend-joint-evidence.yml` performs these steps automatically. Runs without `survey/run-metadata.json` or `survey/session-evidence.jsonl` in each ordinary shard are rejected; older artifacts cannot be used to claim joint totals.

This ordering avoids a second recovery attempt for a file that succeeded in the ordinary run, including `tests/lean/grind/experiments/bitvec.lean`. If bitvec still fails, the dynamic partition isolates it once.

Run the lightweight regression suite with:

```sh
node --test frontend-joint-coverage.test.mjs frontend-evidence.test.mjs
```
