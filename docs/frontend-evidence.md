# Pinned frontend-error recovery evidence

`frontend-evidence-manifest.json` records the 177 files (2,056 source candidates) reported as `frontend-or-driver-error` by the pinned 20-shard survey, run [52734356523](https://github.com/stockedge/lean4-isabelle/actions/runs/52734356523), attempt 1. Every baseline row had zero mapped source declarations. The manifest retains each original candidate's line, kind, and occurrence and binds the cohort to the inventory SHA-256.

The workflow first runs the two early fixtures, then partitions the full unchanged-source survey into eight deterministic jobs. Shard 0 contains only the 855-candidate experimental `bitvec.lean`; the other 176 files are balanced across seven shards at 171–172 candidates each. Each shard audits its own source set with Lean 4.37.1 and writes per-file checkpoints. The aggregator requires all eight reports, checks their exact disjoint union and shared compiler, bridge, and baseline identity, then independently reads every credited Isabelle theory and build log. It checks lemma counts, per-lemma oracle guards, and successful session completion before including proof credit.

Candidate matching uses baseline file, line, kind, and multiplicity. Unmatched baseline candidates remain unresolved; parser-only candidates are reported separately and cannot receive this campaign's proof credit. The runner checks the original Git blob, saved environment status, exact declaration mapping, Isabelle oracle guards, and each emitted proof independently. Expected diagnostics, parser overlaps, ambiguous same-line declarations, failures, and timeouts remain uncredited. The report keeps verified declarations separate from the original suite totals and never marks a full file checked. Shard artifacts upload even after runner failure; the aggregate then fails closed if any shard report is missing or inconsistent.

The early job targets `tests/lean/grind/experiments/list.lean` and `tests/elab/grind_mon_order.lean`; both also remain in the 177-file cohort, and early evidence is not added to aggregate totals. The full campaign permits up to 350 minutes per shard and uploads the parser report, per-file source and replay evidence, progress checkpoints, Isabelle theories and logs, and the final report.

To reproduce locally with the pinned Lean and Isabelle tools:

```sh
node --test frontend-evidence.test.mjs frontend-recovery.test.mjs
node frontend-evidence.mjs ../upstream frontend-evidence-manifest.json build/frontend-evidence/full
```

The expected baseline totals are 177 files and 2,056 candidates. Verified recovery counts depend on the independent Lean and Isabelle run; parse failures and runner errors remain visible in the artifact and do not count as proof evidence.
