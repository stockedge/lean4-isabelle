# Trusted official Lean elaboration parity

Seven pinned upstream fixtures use elaboration options from Lean's official test runner because the default command-line frontend reports `Invalid meta definition _eval` for them. The survey runner can pass `Elab.inServer=true` and `compiler.postponeCompile=false` for these fixtures so its frontend sees the same declarations.

This mode is opt-in through `OFFICIAL_ELAB_PARITY=1`. The runner still requires the pinned Lean revision, a clean upstream checkout, an exact fixture path and its pinned source SHA-256. The normal survey and recovery paths leave the options disabled. The survey and focused workflows set the opt-in explicitly, while the allowlist keeps other inputs on the default path.

The allowlist is in [official-elab.mjs](../official-elab.mjs):

* `tests/elab/library_suggestions_sine_qua_non.lean`
* `tests/elab/errorExplanationElab.lean`
* `tests/elab/grind_mon_order.lean`
* `tests/elab/symbolFrequency_foldRelevantConsts.lean`
* `tests/elab/treeMapIteratorLoop.lean`
* `tests/elab/hasExposedBody.lean`
* `tests/elab/grind_9825.lean`

A local probe against pinned Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36` accounted for all 101 inventory candidates. It emitted nine translation mappings, classified five candidates as programs and rejected 87 declarations. Three internal generated declarations were unmapped. These frontend results do not count as checked proofs; only the existing Isabelle gate can credit a translated statement.

For `grind_mon_order.lean`, the frontend represented all 80 candidates and the translator rejected all 80. The rejection at source line 18 reports unsupported type `Lean.Grind.CommRing.Power`. The other 79 report unsupported expressions involving `Lean.Grind.CommRing.Mon.revlex`. There were no missing source candidates or unmapped entries for that file.

To run one allowlisted fixture locally, use the pinned upstream checkout and set the opt-in explicitly.

```sh
OFFICIAL_ELAB_PARITY=1 node survey.mjs upstream tests/elab/grind_mon_order.lean
```

On Windows PowerShell:

```powershell
$env:OFFICIAL_ELAB_PARITY = '1'
node survey.mjs upstream tests/elab/grind_mon_order.lean
```

The exact-fixture focused workflow can also be dispatched with these paths, one per line. Its full-coverage requirement remains in force, so unsupported statements still fail that proof gate and stay uncredited.
