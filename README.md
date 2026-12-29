# Lean 4 → Isabelle/HOL

Experimental proof replay. **Partial implementation.** A successful translation requires an Isabelle session build. The Lean upstream suite and the translation tests are separate.

* [Lean 4.37.1 stage1 CTest](https://github.com/stockedge/lean4-isabelle/actions/runs/52316484008) passed all 4,957 registered tests on Linux with zero skips. [Individual results](upstream-results.csv) were exported from the JUnit artifact. This run tests Lean itself.
* [HOL regression tests](https://github.com/stockedge/lean4-isabelle/actions/runs/52564220789) passed 455 translated statement checks (244 main, 26 Fin, 53 BitVec, 28 cases/recursion, 23 word operations, 70 list, array, option and composition checks and 11 proof-rule checks), eleven additional typed range obligations, ten rejection cases, a mutation test and two additional let-sharing proofs from issue 15938.
* [Rules.lean](Rules.lean) covers natural-number order, associativity, both directions of logical equivalence and a nested transitivity derivation. The test checks the ordered HOL rule applications in the generated theory. Isabelle checks each proof and compares its typed statement with [RulesReference.thy](RulesReference.thy). The translator still uses HOL assumption matching or simplification to discharge leaves, so these checks do not establish exact preservation of the Lean proof term.
* [Widened machine integer replay](sample/Survey1107.thy) checked all three examples in [grind_hom_sharing.lean](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/grind_hom_sharing.lean) in the same regression run. Keeping all 27 local bindings reduced the generated theory from 33,220 to 3,044 bytes relative to the measured survey. Isabelle proves the repeated-doubling simplification and checks each resulting theorem for oracle dependencies. This focused result is separate from the survey totals.
* [Slice regression](slices.mjs) checks all 117 examples from [slice.lean](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/slice.lean) and compares eight typed HOL statements to independent references. Run `node slices.mjs upstream` with the pinned Lean checkout. Standard list and array slices are observed through their elements or size. Nested slices take positions relative to the preceding slice. A constant map over a literal slice of types uses only its length. Raw slice equality is unsupported.
* [Polymorphic range replay](sample/Survey1693.thy) checks all 77 propositions in [rangePolymorphic.lean](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/rangePolymorphic.lean). Five program examples are recorded separately. Isabelle reproves the statements without using Lean native certificates. Signed ranges use ordinal positions starting at the minimum representable value and convert back to bit patterns after enumeration. Platform-sized cases require both 32-bit and 64-bit results. Run `node survey.mjs upstream /rangePolymorphic.lean` after inventory generation.
* [Hexadecimal digit replay](sample/Survey1837.thy) covers all 49 examples in [simprocDigitChar.lean](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/simprocDigitChar.lean). HOL uses natural character codes for decimal digits, lowercase hex letters and the fallback asterisk. Reproduce the two Isabelle builds after inventory generation with `node survey.mjs upstream /simprocDigitChar.lean`. These are HOL reproofs.
* [Array update replay](sample/Survey954.thy) checked all five [upstream array update chains](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/grind_array_set_chain.lean), including function arguments indexed by the length of an updated array. Run `node survey.mjs upstream /grind_array_set_chain.lean` after inventory generation. Array.set! follows the logical setIfInBounds definition, including unchanged arrays for out-of-range updates. The regression also rejects natural list sums with custom addition or zero.
* Structural recursion with trailing parameters, nested list recursion and Boolean matches passed all 15 statements in [1020](sample/Survey73.thy), [def12](sample/Survey639.thy) and [where1](sample/Survey2098.thy). The last example uses an Isabelle induction on the list with an arbitrary accumulator. To run a single fixture after inventory generation, use `node survey.mjs upstream /where1.lean`.
* [Translation coverage](coverage.json) remains incomplete.

A targeted replay of [Certora2022/ex24.lean](https://github.com/leanprover/lean4/blob/v4.37.1/doc/examples/Certora2022/ex24.lean) checked both examples after adding List.concat. HOL reproves the length equation for appending a singleton under the list and element membership guards. The two Lean induction scripts are not replayed step by step. Run `node survey.mjs ../upstream /Certora2022/ex24.lean` after inventory generation. This result is separate from the earlier full survey.

The [literal match regression](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/16313.lean) has 13 named theorems. The compiler specializes local recursors at visible constructors using their computation rules, applies branch continuations, and removes equality transport for constant families. The [generated theory](sample/Survey168.thy) retains the literal comparisons and branches for HOL to reprove. Run `node survey.mjs ../upstream /16313.lean` after inventory generation. These 13 checks are separate from the general regression counts.

The [Boolean regression](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/grind_bool_prop.lean) checked all 29 examples on Windows and Linux with `node survey.mjs ../upstream /grind_bool_prop.lean`. The [HOL output](sample/Survey970.thy) includes equality transport after identifying two universally quantified types under an explicit equality premise. A BEq binder followed by LawfulBEq for the same dictionary permits ordinary equality. Structural comparisons require equality on each component. A bare BEq parameter becomes a universally quantified comparator. List.contains and List.elem compare the query against each list item in that order. List comparison with a parameterized element comparator uses HOL list_all2. The regression checks asymmetric comparisons in both directions. Explicit BEq.mk functions are applied directly, including a constant-false comparator in Cases.lean. These targeted checks are separate from the measured baseline.

The [bit-vector simplification fixture](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/bitvec_simproc.lean) passed all 70 checks on Windows and Linux. The local mapping records 32 proof-guided scripts and 38 propositions reproved in HOL. BitVec.cast preserves the represented natural number under equal widths. Standard unsigned comparisons use natural order. The HOL simplifier combines nested shifts with mod_mult_left_eq and div_mult2_eq before arithmetic search. Run `node survey.mjs ../upstream /bitvec_simproc.lean` after inventory generation. Both theory parts must pass. Lean frontend timeouts are 180 seconds on Windows and 45 seconds on Linux.

[WordOps.lean](WordOps.lean) and [WordOpsReference.thy](WordOpsReference.thy) check 23 translations covering reversal, construction, extraction, shifts, saturation and overflow. The signed overflow checks compare the unwrapped integer result against the signed range. Boundary cases include zero width and multiplication exactly at the lower limit. The [upstream clamping fixture](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/bitvec_ofNatClamp.lean) separately passed all four proposition checks on Windows and Linux. Run `node survey.mjs ../upstream /bitvec_ofNatClamp.lean` after inventory generation.

The [wide zero-count](https://github.com/leanprover/lean4/blob/v4.37.1/tests/compile/bitvec_zero_counts.lean) and [trailing-zero](https://github.com/leanprover/lean4/blob/v4.37.1/tests/compile/trailingZeros.lean) fixtures passed 9 and 26 proposition checks respectively on Windows and Linux. The local runs used one proof-guided script and 34 HOL reproofs. The checks cover the example declarations, excluding the executable main functions. The generated theories define the binary logarithm and trailing-zero count using least exponents. HOL proves divisibility lemmas for shifted values so even large powers can remain symbolic. Reproduce after inventory generation with `node survey.mjs ../upstream /bitvec_zero_counts.lean` and `node survey.mjs ../upstream /trailingZeros.lean`.

[ListOps.lean](ListOps.lean) and [ListOpsReference.thy](ListOpsReference.thy) check 70 list, array, option and composition translations, including fold direction, filtering, failed searches, empty lists and out-of-range updates. Both [upstream countP monotonicity theorems](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/grind_countP.lean) were separately reproved in HOL on Windows and Linux. The compiler represents countP as the length of a filtered list. The strict inequality proof uses a witness retained by only the second predicate. Run `node survey.mjs ../upstream /grind_countP.lean` after inventory generation.

## Proof dependency audit

Starting with b94ad9f, every generated theorem block ends with an Isabelle/ML check of `Thm_Deps.all_oracles` over the translated theorem and all its range lemmas. A nonempty result fails the build, including dependencies reached through other lemmas. Keeping this check with the source lemma preserves it when survey theories are split. The [negative regression](oracle.mjs) takes the actual generated check from the indexed fixture and requires a specific failure when only the range lemma relies on a helper proved by `eval`. Run `node oracle.mjs` after `node cases.mjs`.

The audit checks Isabelle proof dependencies. It cannot establish that a translated proposition means the same thing as its Lean source. The measured coverage baseline below includes this audit.

## Reproduce

Install Lean 4.37.1 via elan, Isabelle2025-2 (command `isabelle`), Node.js 24 and curl. Run from the repository root:

```sh
node test.mjs
node sharing.mjs
node fin.mjs
node cases.mjs
```

The test downloads thirteen pinned [Lean upstream fixtures](https://github.com/leanprover/lean4/tree/v4.37.1/tests/elab), verifies Git blob IDs, runs Lean on the originals (only lines 178–179 for omega.lean and 17–32 for grind_fin_issues.lean), then gives their anonymous examples names to retain proof terms. The combined regression file omits the standalone module header of array_map_module after checking the unchanged original. Only use trusted Lean input: elaboration can execute code.

| Input | Count | Method |
|---|---:|---|
| [and_intros](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/and_intros.lean) | 1 | proof-directed replay |
| [impLambdaTac](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/impLambdaTac.lean) | 9 | proof-directed replay |
| [16108](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/16108.lean) | 3 | independent bounded arithmetic reproof |
| [omega_examples](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/omega_examples.lean) | 13 | independent integer and natural arithmetic reproof |
| [grind_11539](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/grind_11539.lean) | 2 | mixed integer and natural inequalities |
| [grind_15867](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/grind_15867.lean) | 5 | independent rational arithmetic reproof |
| [array_map_module](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/array_map_module.lean) | 3 | array and fixed-length vector maps |
| [StringLit](https://github.com/leanprover/lean4/blob/v4.37.1/tests/pkg/leanchecker/LeanCheckerTests/StringLit.lean) | 2 | literal concatenation and local theorem use in a namespace |
| [omega.lean lines 178–179](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/omega.lean#L178-L179) | 2 | inconsistent subtype bounds |
| [grind_fin_issues lines 17–32](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/grind_fin_issues.lean#L17-L32) | 5 | functions on bounded inputs and proof-dependent branches |
| [sint-abs](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/sint-abs.lean) | 4 | absolute value overflow at the signed minimum for widths 8, 16, 32 and 64 |
| [sint_conversions](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/sint_conversions.lean) | 33 | all examples including 20 direct native decisions and conversions involving ISize |
| [trivial_uint](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/trivial_uint.lean) | 30 | Fin and BitVec conversions, modular negation and USize |
| Demo.lean | 132 | shifts, truncating division and remainder, platform widths, fixed-width arithmetic and conversions, list and array membership, nested bounded elements, bitwise operations, mixed-width shifts, integer conversions, modular arithmetic, pairs, proof rules, structure projections, recursive datatypes, enumerations, abstract carriers, local definitions, lists, options, booleans, logic, higher-order functions and arithmetic |
| Local rejection checks | 7 | sorry, foreign axiom, unsupported type, custom addition, custom membership, disguised axiom, no theorems |

Machine integers use natural-number bit patterns with a width bound. Machine shift counts wrap modulo the word width. Signed right shift uses floor division by a power of two, while signed quotient rounds toward zero and the remainder follows the dividend sign. BitVec shifts retain the full shift amount. Signed comparisons and widening interpret the sign bit before conversion. For supported ISize and USize operations, the generated HOL statement conjoins both platform cases permitted by System.Platform.numBits_eq (32 and 64 bits). The Windows run of `node survey.mjs ../upstream /sint_conversions.lean` at c15a68f checked 33 of 33 candidates, up from 12 at cd21e9c. This targeted run is separate from the measured baseline below.

These passed locally on Windows. See [sample output](sample/Replay.thy). The upstream [test runner](https://github.com/leanprover/lean4/blob/v4.37.1/tests/README.md) also tests diagnostics, runtime and other features. The thirteen fixtures are a smoke test only.

## Translate trusted named theorems

For a standalone theory:

```sh
mkdir -p standalone
echo "session Standalone = HOL + theories Replay" > standalone/ROOT
lean --run Bridge.lean Demo.lean standalone/Replay.thy && isabelle build -o quick_and_dirty=false -D standalone
```

The output log lists the generated name, source name, Lean axiom dependencies and a flag indicating whether the source proof guided the script. False means independent reproof. Check exit codes to avoid using stale output.

## Trust boundary

The translator reads non-internal local theorem declarations from Lean's elaborator. It handles a fragment of propositions, simple functions, existentials and arithmetic (Nat, Int, Rat, bounded Fin quantifiers, integer powers with natural exponents, Euclidean, truncating and floor division, minima, maxima and absolute values), rejects unknown expressions, and normally permits only propext, Quot.sound and Classical.choice as source axioms. A direct native_decide proof using of_decide_eq_true can also be processed when the generated axiom belongs to this declaration and asserts exactly its decision with the same instance. The bridge discards that certificate, reports its name, and requires a fresh HOL proof of the proposition. This checks the translated statement independently of the native evaluation. The native computation itself is not certified. HOL proofs use Main and import HOL.Rat for rational arithmetic with no generated axioms. Safe local definitions can be inlined for up to 12 rounds. Separate HOL definitions are not emitted. Anonymous examples require naming. Simple Type binders are represented by universally quantified sets in HOL. Element quantifiers are restricted to those sets so empty carriers remain possible. Strings are lists of Unicode scalar values. Quantifiers exclude surrogate code points and values beyond U+10FFFF. Length counts scalar values without normalization. Lists and arrays use the induced list set. Array operations on ordinary values use HOL lists, including optional indexing and immutable updates. Vector quantifiers also require the list length to equal the Lean length index. Subtype quantifiers retain their predicates as implications or conjunctions. Nested refinements keep the underlying domain guards. Subtype equality compares underlying values. Function binders can restrict their results by input-dependent bounds such as `(i : Nat) → Fin (i + 1)`. Bounded-domain abstractions use the same fixed value outside their domain as the quantifier guards. This covers selected indexed types only. Functions map domain members into the codomain and take a fixed value outside the domain. Nullary enumeration constructors map to their ordinal in a bounded natural domain. Generated enum size metadata is reported separately. First-order local monomorphic inductives with a nonrecursive constructor and supported fields can generate native HOL datatype declarations. Single-constructor types expose HOL field selectors. Constructor order determines the generated names. Automatic constructor and recursion metadata is reported separately. BitVec values use natural-number bounds and modular addition, subtraction and multiplication. Bit access, slicing, signed conversion, resizing, zero extension and sign extension use bounded natural representatives. Signed conversion compares twice the value with the modulus so width zero also maps to zero. Simple product types and conditional expressions are supported. General dependent types, arbitrary inductives, universes and Mathlib are unsupported.

The separate [Fin regression](fin.mjs) checks all 26 examples from [the Fin section of implicitReducibilityForDSimprocs.lean](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/implicitReducibilityForDSimprocs.lean#L154-L183). It verifies the full source blob, retains the original imports and reducibility settings (lines 1–62), and checks the section before naming its examples. Isabelle compares each proof-guided result to [FinReference.thy](FinReference.thy). The same command also checks all 53 examples in the [BitVec section](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/implicitReducibilityForDSimprocs.lean#L71-L128) against [BVReference.thy](BVReference.thy). This includes signed and unsigned division, SMT division, rotations, concatenation, replication, leading zeros and population counts. For the two count operations, widths given by literals up to 64 use explicit index lists. Other widths use HOL ranges. The same run separately processes the entire file with all imports and attributes retained. It checks source locations and names for 239 anonymous examples given stable names and one existing theorem. Isabelle checked 232 of 240 statements. The eight statements at lines 287–290 and 367–370 use sorry in the source and are rejected. Eleven generated auxiliaries are tracked by name outside the source count. This remains a partial file result. The Fin and BitVec checks overlap these 232 statements, so do not add the totals. Only the two indicated sections have separate typed reference checks in this fixture.

The [cases and recursion checks](cases.mjs) verify both theorems from [269.lean](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/269.lean) and the theorem from [def3.lean](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/def3.lean), plus nine [local examples](Cases.lean), against [typed reference terms](CasesReference.thy). Eleven scripts use proof guidance. Bare universe parameters use guarded sets. Constructor cases cover Nat, List, Option and Bool. Selected Nat and List recursors map to HOL rec_nat and rec_list. Immediate predecessor or tail lookups use the previous result directly. Nested splits can also use a list of prior results in reverse chronological order. This supports selected nondependent course-of-values definitions. The same test runs the upstream [alternating list split](https://github.com/leanprover/lean4/blob/v4.37.1/tests/elab/def18.lean) and two [local recurrence tests](History.lean) against [three more reference terms](HistoryReference.thy). The weighted recurrence distinguishes the last three positions, while Fibonacci uses the last two.

The [indexed recursion examples](Indexed.lean) cover natural-number recursion returning Fin (n+1), Fin (n+2), Fin (m+n+1) and Fin (m+k+n+1). For this fragment the bridge emits a separate HOL range theorem for each distinct dependent Nat.brecOn call pattern in a source theorem. Isabelle proves the bound for all input indices by induction, even for an application to a numeral. [IndexedReference.thy](IndexedReference.thy) checks the ten translations and eleven range propositions separately. The range proofs do not increase the source declaration count. The bridge checks each captured binder in its original scope and quantifies the captured parameters with their HOL types separately from the recursion index. A regression case uses a parameter in the result bound alone. Examples include a Boolean condition and the length of a list of natural numbers. For a captured m : Fin k the range theorem quantifies k even when only the type of m uses it. The proof assumes m < k. A fixed-bound example needs m < 4 in the base case. For USize captures, Isabelle proves separate 32-bit and 64-bit range theorems. The negative test rejects an unverified axiom used only in the proof of the initial value’s range.

In the 244-case regression set, 97 scripts follow Lean proof constructors or named rules and 147 use statement reproof. The guided scripts include existential introduction, disjunction exchange, and natural-number arithmetic rules. For guarded existentials with a reflexive equality, the generated proof first fixes the witness by solving the equality, then proves membership in its carrier. Isabelle can infer the witness for existential introduction by unification. Reflexivity scripts can use simplification when Lean relies on definitional equality.

The rule generator uses the structure of the proof term but Isabelle may select a different matching hypothesis. Reproof checks the generated statement. Neither method certifies the translation itself. Inspect the statement correspondence independently. The independently installed Isabelle kernel checks derivability in HOL.

## Checking statement fidelity

[Reference.thy](Reference.thy) contains separately written expected propositions for the 244 regression cases. Isabelle compares their typed terms with the actual theorem propositions after unfreezing schematic type variables and up to renaming bound variables. The test changes a bound from 100 to 99 in a provable formula and requires that comparison to reject it, then restores the original and rebuilds. This is a finite regression check. No general proof of semantic preservation is claimed.

## Coverage

Three manual Actions workflows separate different questions.

* [Upstream suite](.github/workflows/upstream.yml) configures the pinned Lean source tree with the matching official Linux release binaries and runs the registered stage1 CTest suite under its default configuration without a test-name filter. It does not exercise the translator.
* [Replay](.github/workflows/replay.yml) runs the regression set and compares the generated theory with the checked-in sample.
* [Survey](.github/workflows/survey.yml) scans the pinned tests and doc/examples directories, names anonymous examples, and attempts translation in isolation. Run only in a disposable environment without secrets. Use `node audit.mjs upstream`, then `node survey.mjs upstream`. Add a filename substring as a final argument to limit the survey. Reports appear under build/survey. CI splits the files into four shards.

Inventory matches are heuristic. Comments, diagnostics, custom commands, modules, implicit imports and expected failures can affect counts. Only matching file-level counts and successful HOL session builds receive batch-checked status. The survey separates reported failures from other files and bisects groups on timeout. A nonzero survey exit flags incomplete coverage. Survey files lack the independent statement oracles used for the regression set.

The current line scanner skips nested block comments, including expected diagnostic text. It remains a heuristic. Large theories are partitioned into groups of up to 48 declarations with the same preamble. Large guarded-list theories with over 30 statements now use one theory per statement. Run `gh workflow run survey.yml -f scope=lists` for the focused grind_list2 survey. Each part retains the original lemma IDs. Only successful Isabelle builds contribute entries to the checked mapping. The JSONL results include each part and its status. A file needs every part and no rejected declarations to pass.

Use `gh workflow run survey.yml -f scope=division` to test the 125 examples in `tests/elab/grind_lia_search_vars.lean`. [Run 6d8745c](https://github.com/stockedge/lean4-isabelle/actions/runs/52542498939) verified all 125 statements in eleven groups with transitive oracle checks. All were reproved. To check the extracted artifact, run `node division.mjs path/to/division-0`. This focused result is separate from the full survey. For small common divisors the translator generates residue cases. For selected mixed divisors it derives bounds in HOL and invokes SMT with proof reconstruction on the resulting linear constraints. Both routes reprove statements. A timeout leaves the corresponding translation unverified.

Use `gh workflow run survey.yml -f scope=arithmetic` for the four numbered `tests/bench/lia_oss_verify_*.lean` benchmark files alone. In this mode a failed group is recursively split down to individual declarations as needed. The results list each final part in source mapping order. These artifacts have the prefix `arithmetic-` and cannot substitute for a full coverage report. The default `all` also includes the separate failing benchmark.

[Arithmetic run 52542491537](https://github.com/stockedge/lean4-isabelle/actions/runs/52542491537) at 6d8745c generated all 1,902 propositions. Isabelle checked every group across the four files (476, 476, 476 and 474 declarations). No declarations were rejected or unconfirmed. This checks HOL derivability of the translated statements. It does not validate the original Lean arithmetic certificates or establish semantic preservation. These counts overlap the upstream survey and must be kept separate. To check the mappings and counts, run the commands below. The report exits with status 1 for incomplete verification.

```sh
gh run download 52542491537 -D arithmetic
node arithmetic-report.mjs arithmetic
```

### Focused list survey

Run `node nonzero.mjs upstream` with the pinned Lean checkout to check all 24 declarations with explicit `NeZero` in `grind_fin.lean`, the example from `grind_fin_zero.lean`, and two local cast tests. The script names the two anonymous examples. Only the standard natural zero instance translates to the HOL nonzero premise.

Run `node products.mjs upstream` to replay the eight theorems from `grind_prod.lean` and `grind_16168.lean` together with three local tests for function-valued projections and product maps. The script combines the sources into one module and checks the theorem names, proof modes and oracle checks before building the generated theory.

Run `node list-induction.mjs upstream` with the pinned Lean checkout to regenerate and check 14 list theorems from `grind_list2.lean`. The same script also checks all nine positive declarations from `simpHigherOrder.lean`, including four proofs relating right folds to sums, two folds over attached elements and two zipWith identities. The intentional error stays in the Lean input and receives no proof credit. Of the 14 list theorems, six use induction with carrier hypotheses and eight use guarded folds. Isabelle proves that each fold step preserves the accumulator carrier before removing its guards. These are HOL reproving tests. They overlap the full survey and do not measure Lean proof-term replay.

[Run 52569938869](https://github.com/stockedge/lean4-isabelle/actions/runs/52569938869) at 7180b45 generated all 366 source statements in `tests/elab_bench/grind_list2.lean`. Isabelle checked 297. All 289 previously checked names remained checked and another 8 passed. The other 69 statements lack a confirmed proof. Generation alone does not count as successful verification. [Per-statement results](list-coverage.json) give source lines and theory names. This remains a partial file and is separate from the full survey below.

The following comparison checks source coverage, exact partition contents, dependency checks and successful mappings. It returns exit code 1 for incomplete coverage after writing the report.

```sh
gh run download 52569938869 -D current-lists
gh run download 52568695458 -D previous-lists
node list-report.mjs current-lists previous-lists
```

### Measured baseline

[Survey run 52547646513](https://github.com/stockedge/lean4-isabelle/actions/runs/52547646513) at 6f251f8 failed the full coverage gate. Of 2,530 candidate files, 534 passed file-level replay and 354 had a checked subset. Of 7,341 checked propositions, 1,046 used proof-guided scripts and 6,295 were independently reproved. Partial files do not count as passing. Two Lake negative cases produced the expected HOL rejection and contribute no positive proofs.

Compared with [the previous run](https://github.com/stockedge/lean4-isabelle/actions/runs/52518562349), all 513 previously passing files retained their status, and 21 additional files passed. The checked proposition count increased by 551. Unconfirmed files decreased from 210 to 204. One previously partial file, `simpHigherOrder.lean`, had no confirmed proofs this time.

This run predates the subsequent guarded fold, product, nonzero and propositional proof-rule changes. [File-level results](coverage.json) include remaining failures and unconfirmed cases. The report checks shard inventories, source mappings, summary totals and exact partition contents. The flag below also requires the dependency check for every translated theorem and its associated range obligations. It checks the generated scripts, relying on the recorded Isabelle build outcomes for proof success. To reproduce the report, run

```sh
gh run download 52547646513 -D artifacts
node report.mjs artifacts --require-oracles
```

This inventory does not measure semantic preservation or the upstream CTest pass rate.

The survey uses the diagnostic `--survey` mode. It can produce a partial theory when individual declarations are unsupported or use forbidden axioms. Such files are marked partial-checked only when the expected declaration count is accounted for and Isabelle verifies the emitted subset. They still fail the overall coverage gate. Normal command-line translation rejects the whole input on these errors.

Survey runs after f223844 use Lean declaration ranges to pair candidate lines with elaborated theorems. Each input candidate must match exactly once for file-level credit. Declarations without a matching source location are recorded under `unmapped` for review. This includes compiler-generated equations. The normal CLI is independent of the survey line manifest.

In the source survey, anonymous examples are named as noncomputable definitions. Lean checks whether each type is a proposition. Program-valued examples are reported separately and contribute no proof credit. For mixed files, only the proof declarations can contribute to the replay counts. The regression runner continues to run its original upstream inputs through Lean before naming their proofs.
