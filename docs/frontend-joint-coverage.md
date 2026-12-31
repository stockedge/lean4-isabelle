# Joint survey and frontend recovery coverage

`frontend-joint-coverage.mjs` joins the ordinary complete 20-shard survey with frontend recovery evidence. The ordinary survey remains the source of the official candidate denominator and retains every original file status, source, rejection, program, unmapped declaration, and missing line. Recovery contributes verified declarations only for files whose ordinary result from the selected run is `frontend-or-driver-error` and contains no mapped source.

The join fails closed unless both artifact sets agree on the pinned Lean commit, the exact inventory SHA-256, the `Bridge.lean` SHA-256, and the source commit used by their workflows. The integrated workflow also checks the supplied normal run ID against shard metadata and the GitHub Actions API (`survey.yml`, completed status, matching `head_sha`); a failed proof conclusion is allowed when all artifacts are present. It requires all ordinary shards and their shared run ID, candidate multiplicity equality, and independent Isabelle/oracle evidence. Each ordinary Isabelle batch records its own immutable `ROOT` snapshot, theory hashes, log hash, and `Finished LeanSurvey` marker. The join checks every credited batch against that exact evidence, so the last overwritten `ROOT` cannot stand in for earlier batches. Re-run attempts may differ by shard; the report retains every shard attempt. Frontend results remain marked as partial-file evidence; they never change an ordinary failure into a full-file check. The combined total is the ordinary verified count plus supplemental frontend declarations, with the ordinary error and recovery accounting attached to each file.

## Latest same-commit joint result

This join combines ordinary survey run [52898217231](https://github.com/stockedge/lean4-isabelle/actions/runs/52898217231) with frontend evidence run [52922927563](https://github.com/stockedge/lean4-isabelle/actions/runs/52922927563). Both used translator commit `3f0635fc99acb203b0a592a7210b5502b310520f` against pinned Lean source `6be762c4573d467cf3159beda61a8e74cc269a36`. The joined report is 12.4 MB and has SHA-256 `de9338271394a62278cfc060faef2c9069ec8300e4b6315a102d036c1d0bd937`. The compact machine-readable summary is in [joint-coverage-evidence.json](joint-coverage-evidence.json).

The ordinary report verified 11,611 declarations. Frontend recovery adds 283 checked declarations, for 11,894 of 23,039, with 11,145 unverified. Recovery examined 170 files and recorded 992 attempts; 13 files had Isabelle attempts and 11 had checked lemma IDs. No recovered file was fully checked. The combined total is declaration-level coverage only; it does not change the ordinary `coverage.json` or turn any recovered file into a full-file check.

To reproduce this join from its Actions runs, download the ordinary shards, frontend manifest, and frontend evidence shards into separate directories, then run the join with the recorded ordinary run and source commit:

```sh
gh run download 52898217231 --repo stockedge/lean4-isabelle --dir build/joint25/normal --pattern 'survey-*'
gh run download 52922927563 --repo stockedge/lean4-isabelle --dir build/joint25/frontend --name frontend-active-manifest
gh run download 52922927563 --repo stockedge/lean4-isabelle --dir build/joint25/shards --pattern 'frontend-evidence-shard-*'
node frontend-joint-coverage.mjs build/joint25/normal build/joint25/shards build/joint25/frontend/frontend-active-manifest.json build/joint25/joined.json \
  --expect-run-id 52898217231 --expect-source-commit 3f0635fc99acb203b0a592a7210b5502b310520f
sha256sum build/joint25/joined.json
```

The generated report should match the SHA-256 above.

## Previous same-commit joint result (survey24)

This join uses ordinary survey run [52871565445](https://github.com/stockedge/lean4-isabelle/actions/runs/52871565445) and frontend evidence run [52893895387](https://github.com/stockedge/lean4-isabelle/actions/runs/52893895387). Both used translator commit `3d25fbc8f0f7093053cc0de65a498bd22b56c6fa` against pinned Lean source `6be762c4573d467cf3159beda61a8e74cc269a36`. The full joined report is 12.5 MB and has SHA-256 `fc9513033467f29c43f3353f19ada39ba28b2ed370ab742292f80e5a013e3674`. A compact machine-readable summary is in [joint-coverage-evidence.json](joint-coverage-evidence.json).

The ordinary report verified 11,507 declarations. The join adds 286 verified declarations, for 11,793 of 23,039, with 11,246 unverified. Frontend recovery examined 177 files, ran Isabelle for 16 and produced checked lemma IDs for 13. No recovered file was fully verified. This is a same-commit join for the survey24 translator. It does not combine survey25 results and does not change the ordinary `coverage.json`.

To reproduce the joined report from these Actions runs, use a repository checkout containing the compatible verifier. Download the ordinary shards, active frontend manifest and all frontend shards into separate directories, then run the join with the recorded run and source commit:

```sh
gh run download 52871565445 --repo stockedge/lean4-isabelle --dir build/joint/normal --pattern 'survey-*'
gh run download 52893895387 --repo stockedge/lean4-isabelle --dir build/joint/frontend --name frontend-active-manifest
gh run download 52893895387 --repo stockedge/lean4-isabelle --dir build/joint/shards --pattern 'frontend-evidence-shard-*'
node frontend-joint-coverage.mjs build/joint/normal build/joint/shards build/joint/frontend/frontend-active-manifest.json build/joint/joined.json \
  --expect-run-id 52871565445 --expect-source-commit 3d25fbc8f0f7093053cc0de65a498bd22b56c6fa
sha256sum build/joint/joined.json
```

The generated report should match the recorded SHA-256 above.

## Earlier historical same-commit joint result (survey23)

The first strictly validated joint report used ordinary survey run [52849232608](https://github.com/stockedge/lean4-isabelle/actions/runs/52849232608) and frontend evidence run [52883414418](https://github.com/stockedge/lean4-isabelle/actions/runs/52883414418). Both ran the translator at `df7304cc8647b517b83ef0e5d78dda78f436d0b5` against pinned Lean source `6be762c4573d467cf3159beda61a8e74cc269a36`. The full joined report is 12.5 MB and has SHA-256 `5cf3e13d5d2f55703ee3b4659b4535026063dccaab47e62590d2df4c4da8e2da`. A compact machine-readable summary is [joint-coverage-evidence.json](joint-coverage-evidence.json).

The ordinary run verified 11,476 declarations. The join adds 286 verified declarations from frontend recovery, for 11,762 verified out of 23,039, with 11,277 unverified. Supplemental evidence applies only to the recovered declarations that passed the checks; it makes no claim that their files were fully checked. These totals come from this same-commit pair only. They do not combine results from survey24 or survey25, which used later translator commits, and they do not change `coverage.json`.

To reproduce the joined report from the two Actions runs, start from a repository checkout containing the compatible verifier, such as commit `7bc087d`. Download all ordinary shards, the selected frontend manifest, and every frontend evidence shard into separate directories. Then run the join with the recorded normal run and source commit:

```sh
gh run download 52849232608 --repo stockedge/lean4-isabelle --dir build/joint/normal --pattern 'survey-*'
gh run download 52883414418 --repo stockedge/lean4-isabelle --dir build/joint/frontend --name frontend-active-manifest
gh run download 52883414418 --repo stockedge/lean4-isabelle --dir build/joint/shards --pattern 'frontend-evidence-shard-*'
node frontend-joint-coverage.mjs build/joint/normal build/joint/shards build/joint/frontend/frontend-active-manifest.json build/joint/joined.json \
  --expect-run-id 52849232608 --expect-source-commit df7304cc8647b517b83ef0e5d78dda78f436d0b5
sha256sum build/joint/joined.json
```

The generated joined report should match the recorded SHA-256 above. Its verified count is separate from the later complete ordinary survey report.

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
