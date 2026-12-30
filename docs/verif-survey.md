# Verif proof survey

`survey.mjs` uses the original `tests/verif` Lake project for files under
`tests/verif/`. It first runs `lake build --wfail` from that project root, then
invokes the existing bridge through `lake env lean`. The fixture text is read
from the upstream checkout and is not rewritten except for the survey's
existing anonymous-example naming pass.

If the Lake build fails, the candidate file is reported as `lake-build-error`
with all candidate declaration lines still listed as missing. A failed build
cannot produce checked proof coverage. Non-Verif files retain the existing
standalone Lean invocation. The official Lean CTest suite remains a separate
check and is not run or counted as proof translation by this survey.

Run the focused case after `node audit.mjs upstream`:

```sh
node survey.mjs upstream tests/verif/Verif/Lean/ConstTrie/Lookup.lean
```

The manual `Verif proof survey` workflow pins Lean and Isabelle, audits the
candidate inventory, runs this one fixture, checks its expected 117 mapped
declarations, and uploads the raw results and generated theories.

The initial run [52675503470](https://github.com/stockedge/lean4-isabelle/actions/runs/52675503470)
found 117 source declarations: 3 verified, 111 rejected, and 3 unconfirmed.
The corrected candidate run [52693882635](https://github.com/stockedge/lean4-isabelle/actions/runs/52693882635)
verified 6 of 117 declarations (2 guided and 4 re-proved); 111 remain unsupported.
The generated proofs passed Isabelle's replay and oracle checks. This result is
partial translation coverage for this fixture, not complete proof translation.
