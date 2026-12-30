# Parser-based declaration audit

`declaration-audit.mjs` compares the existing line-oriented theorem inventory
with Lean 4.37.1's command parser. Focused runs take explicit fixture paths:

```sh
node declaration-audit.mjs upstream \
  tests/elab/match_lit_issues.lean \
  tests/elab/grind_option.lean
```

Full-corpus mode processes all tracked `.lean` files under `tests` and
`doc/examples`, in bounded Lean processes:

```sh
node declaration-audit.mjs upstream --all \
  --batch-size 750 \
  --output build/declaration-audit
```

Each batch starts one Lean process, loads Lean's parser extensions once, then
parses every file in that batch. The report records the pinned source commit,
Lean version, batch exit information, regex counts, parser counts, source
locations, and per-line differences. It writes `report.json`,
`results.jsonl`, and `unresolved.jsonl` for download. Parser errors, missing
rows, duplicate rows, and process failures remain in the report and make the
command exit nonzero; they are not silently excluded from the denominator.
The helper retains the first 25 diagnostics per file and records the full
diagnostic count so parser failures do not overwhelm a batch's output buffer.

`DeclarationAudit.lean` uses parser syntax nodes rather than elaborating proof
bodies. It excludes theorem-looking text in comments and strings, reports
columns, descends through command wrappers such as `#guard_msgs in`, and
preserves multiple declarations on one line. It skips command quotations,
whose theorem-shaped syntax describes a value rather than a module
declaration. The parser starts
with Lean's standard parser environment. Syntax supplied only by a target
file's imports can therefore produce a reported `parse-error`; the diagnostics
and any candidates parsed before recovery remain visible. The audit does not
claim that such files were fully counted.

The regression suite checks nested comments, string decoys, multiline
attributes, modifiers, same-line declarations, wrapped examples, syntax
quotation decoys, batching, and unresolved-row
preservation. It also checks all 30 examples in the pinned upstream
`tests/elab/match_lit_issues.lean` fixture:

```sh
node --test declaration-audit.test.mjs
```

The focused `tests/elab/grind_norm_1.lean` parse recovered all 312 examples;
its parser and regex counts now agree with no line differences.

The [full-corpus workflow](../.github/workflows/declaration-audit.yml) uploads
the JSON and JSONL report artifacts even when unresolved files make the job
fail. For local use through an elan shim, set `LEAN_BIN` to the direct pinned
Lean executable so a source checkout's own `lean-toolchain` cannot select a
different toolchain.
