# Lean 4 → Isabelle/HOL

Experimental proof replay. **Partial implementation.** A successful translation requires an Isabelle session build. No full upstream suite pass is claimed.

## Reproduce

Install Lean 4.37.1 via elan, Isabelle2025-2 (command `isabelle`), Node.js 24 and curl. Run from the repository root:

```sh
node test.mjs
```

The test downloads four pinned [Lean upstream fixtures](https://github.com/leanprover/lean4/tree/v4.37.1/tests/elab), verifies Git blob IDs, runs Lean on the originals, then gives their anonymous examples names to retain proof terms. Only use trusted Lean input: elaboration can execute code.

| Input | Count | Method |
|---|---:|---|
| [and_intros](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/and_intros.lean) | 1 | proof-directed replay |
| [impLambdaTac](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/impLambdaTac.lean) | 9 | proof-directed replay |
| [16108](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/16108.lean) | 3 | independent bounded arithmetic reproof |
| [omega_examples](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/omega_examples.lean) | 13 | independent integer and natural arithmetic reproof |
| Demo.lean | 12 | conjunction replay and independent arithmetic reproof |
| Local rejection checks | 5 | sorry, foreign axiom, unsupported type, custom addition, no theorems |

These passed locally on Windows. See [sample output](sample/Replay.thy). The upstream [test runner](https://github.com/leanprover/lean4/blob/v4.37.1/tests/README.md) also tests diagnostics, runtime and other features. The four fixtures are a smoke test only.

## Translate trusted named theorems

After running the tests to create build/ROOT:

```sh
lean --run Bridge.lean Demo.lean build/Replay.thy && isabelle build -o quick_and_dirty=false -D build
```

The output log lists the generated name, source name, Lean axiom dependencies and a flag indicating whether the source proof guided the script. False means independent reproof. Check exit codes to avoid using stale output.

## Trust boundary

The translator reads non-internal local theorem declarations from Lean's elaborator. It handles a fragment of propositions and arithmetic (Nat, Int, bounded Fin quantifiers, positive constant integer divisors), rejects unknown expressions, and permits only propext, Quot.sound and Classical.choice as source axioms. HOL proofs use Main with no generated axioms. Lean definitions are not exported. Anonymous examples require naming. General dependent types, arbitrary inductives, universes and Mathlib are unsupported.

The rule generator uses the structure of the proof term but Isabelle may select a different matching hypothesis. Reproof checks the generated statement. Neither method certifies the translation itself. Inspect the statement correspondence independently. The independently installed Isabelle kernel checks derivability in HOL.



