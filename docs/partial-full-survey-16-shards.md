# Partial full-survey evidence: 16 shards

The [16-shard run 52690903622](https://github.com/stockedge/lean4-isabelle/actions/runs/52690903622) was launched from commit `337df29`. It is compared with [the earlier 4-shard run 52573609487](https://github.com/stockedge/lean4-isabelle/actions/runs/52573609487).

The 16-shard artifact set has results for 2,528 of 2,530 candidate files. It records 630 `batch-checked` and 507 `partial-checked` files, with 10,518 Isabelle-verified declarations: 1,668 proof-guided and 8,850 reproved. Another 1,037 emitted declarations remain unconfirmed. The official `upstream-results.csv` contains `elab/bitvec.lean` but no `tests/lean/grind/experiments/bitvec.lean` entry. The CTest registration block in upstream `tests/CMakeLists.txt` lines 330–348 lists `elab`, `elab_bench`, and other piles, but no `tests/lean/grind/experiments` pile. That 855-candidate experiment file is included in the broad source scan, but is not a registered separate CTest.

This run is incomplete. `survey-1/survey/summary.json` is missing, as are results for `tests/elab_bench/grind_bitvec2.lean` and `tests/elab_bench/sym_arith_small.lean`. The comparator reports these three issues and exits with status 2. The 10,518 verified declarations are useful partial evidence, not a complete suite total. Keep this comparison separate from `coverage.json` and do not combine its declarations with another run's results.

To reproduce after downloading both workflow artifacts into sibling directories named `survey15` and `survey19`:

```powershell
gh run download 52573609487 -D ..\survey15
gh run download 52690903622 -D ..\survey19
node compare-surveys.mjs ..\survey15 ..\survey19 --left-shards=4 --right-shards=16 > ..\compare-19.json
$LASTEXITCODE
```

The command redirects stdout only to a file in the existing parent directory. The expected exit code is `2`, because the 16-shard run has the missing artifacts listed above. The JSON output should retain both run summaries and the exact incomplete-artifact issues.

The experimental bit-vector file's frontend failure is source-level. Running the untouched file with pinned Lean 4.37.1 exits 1 with an unsolved goal at line 80, another at line 236, `Fin.val_ofNat` unresolved at line 1015, further unsolved goals, and several declarations using `sorry`. The 5336 unused-simp-argument warning is only the end of the truncated survey detail, not the cause. Because it is not a registered CTest and its source does not elaborate cleanly, it remains unproved and receives no translation credit; it is not reclassified as an official expected-negative fixture.
