# Negative proof evidence inventory

`negative-inventory.mjs` audits the rejection records from the official survey artifacts. It requires the pinned Lean checkout, reads every `results.jsonl` under the artifact root, rejects duplicate survey files, and verifies that affected upstream source files have no working-tree edits. It does not modify survey results, declaration mappings, the denominator, or coverage totals.

Run it against downloaded full-survey artifacts:

```sh
node negative-inventory.mjs ../upstream ../survey20 build/negative-inventory.json 52734356523
```

For [20-shard survey run 52734356523](https://github.com/stockedge/lean4-isabelle/actions/runs/52734356523), the audit found 2,460 declarations rejected by the bridge's kernel axiom check for `sorryAx`, across 2,530 files and 23,039 source candidates. The generated report records the run ID and a SHA-256 over the sorted JSONL artifacts. The source candidates stay in the full denominator. The negative inventory adds zero proof credit and makes a zero adjustment to coverage.

The complete record set is checked in at [reports/negative-inventory-52734356523.json](../reports/negative-inventory-52734356523.json).

| Evidence class | Declarations | Meaning |
| --- | ---: | --- |
| Explicit source `sorry` token | 605 | The mapped declaration's source start line contains the `sorry` token outside comments and strings. This is direct source evidence only; multiline `sorry` tokens are not attributed by this check. |
| Same-line frontend diagnostic | 750 | A kernel `sorryAx` rejection maps to a source line with a survey-recorded expected error or error. This is a location correlation, not proof that the diagnostic caused the placeholder. |
| `sorryAx`, no same-line evidence | 1,105 | The bridge rejected the declaration for kernel `sorryAx`, with no source token or expected error on the mapped declaration line. This bucket can include multiline source `sorry`, transitive dependencies, or elaborator placeholders; the inventory does not guess which. |

The categories partition the 2,460 kernel rejections by evidence precedence: a direct source token takes precedence over a same-line diagnostic. Every record preserves the source path, declaration name, source line, original rejection text, and both evidence flags in the JSON output. A missing or ambiguous source mapping is recorded separately and does not become source-level proof evidence.

`tests/elab/grind_norm_1.lean` contributes 312 `sorryAx` rejections. Its first example is `example : ¬¬p := by grind_norm check; sorry`; the inventory records the explicit `sorry` token and retains the kernel rejection. It does not credit the arbitrary proposition as proved.

The lexical check skips nested block comments, line comments, and quoted strings. It checks the mapped declaration's start line only, so absence from the first-line bucket is not evidence that a proof has no `sorry` later. Expected-error locations are reported as correlated evidence without asserting causation. These distinctions keep the inventory useful without changing translation or proof acceptance.

Run the focused regressions with:

```sh
node --test negative-inventory.test.mjs
```
