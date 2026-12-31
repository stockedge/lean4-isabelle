# Monomial translation and focused evidence

The bridge represents Lean's concrete `Mon` values as Isabelle lists of `(variable, exponent)` pairs, both natural numbers. `Power` uses the same pair encoding. It emits recursive HOL functions for reverse lexicographic comparison, divisibility, least common multiple, and division. Reverse lexicographic comparison walks the variable/exponent lists, compares exponents in reverse order when variable indices match, and removes the smaller unmatched variable before continuing. LCM merges the lists with the larger exponent for a shared variable. Divisibility uses the ordered variable lists: each divisor variable must occur in the other monomial with at least its exponent. Division subtracts shared exponents and omits zero exponents. If a divisor variable is missing, it returns the unit monomial for the remaining suffix; factors already emitted from earlier shared variables are retained.

This is a concrete-data translation. The focused fixture exercises finite values, including exponent 100, and Isabelle checks the generated HOL statements. It does not establish a general representation theorem for every Lean `Mon` value or prove the bridge functions equivalent to Lean's definitions for arbitrary inputs. The translator preserves its structural recursive definitions in the HOL theory, and each theorem remains subject to the Isabelle kernel and the run's no-oracle checks.

At commit `3f0635f`, [focused run 52898172345](https://github.com/stockedge/lean4-isabelle/actions/runs/52898172345) checked all 80 candidates in `tests/elab/grind_mon_order.lean`: 71 guided proofs and 9 independent native statements. At commit `eec06e1`, [focused run 52896598803](https://github.com/stockedge/lean4-isabelle/actions/runs/52896598803) checked 36 of 48 candidates across these fixtures:

| Fixture | Checked |
| --- | ---: |
| `tests/elab/12457.lean` | 1/1 |
| `tests/elab/grind_cutsat_auto.lean` | 10/14 |
| `tests/elab/grind_module_eqs.lean` | 6/12 |
| `tests/elab/grind_module_normalization.lean` | 15/15 |
| `tests/elab/grind_module_relations.lean` | 4/6 |

`tests/elab/grind_module_eqs.lean` (6/12) and `tests/elab/grind_module_relations.lean` (4/6) were partial at that commit; their unverified candidates do not count as checked. `tests/elab/grind_module_normalization.lean` checked all 15/15. These focused runs are regression evidence only and are not merged into the official suite totals.

To reproduce the focused workflow, dispatch `.github/workflows/focused.yml` with one exact fixture path per line. For the 80-candidate run, pass `tests/elab/grind_mon_order.lean`. For the 48-candidate run, pass the five paths in the table, one per line. Both runs use the pinned Lean 4.37.1 and Isabelle2025-2 binaries and upload the generated theories, logs, and result summaries. Download the original artifacts with:

```bash
gh workflow run focused.yml --ref BRANCH -f fixtures='tests/elab/grind_mon_order.lean'
gh workflow run focused.yml --ref BRANCH -f fixtures=$'tests/elab/12457.lean\ntests/elab/grind_cutsat_auto.lean\ntests/elab/grind_module_eqs.lean\ntests/elab/grind_module_normalization.lean\ntests/elab/grind_module_relations.lean'
gh run download 52898172345 -D ../focus52898172345
gh run download 52896598803 -D ../focus52896598803
```
