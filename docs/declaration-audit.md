# Parser-based declaration audit

`declaration-audit.mjs` compares the existing line-oriented theorem inventory
with Lean 4.37.1's command parser on an explicit, bounded list of tracked
fixtures. It does not edit `audit.mjs` or imply that every upstream file has
been scanned.

Run it from this repository root with the pinned Lean checkout and executable:

```sh
node declaration-audit.mjs upstream \
  tests/elab/match_lit_issues.lean \
  tests/elab/grind_option.lean
```

The runner invokes `DeclarationAudit.lean`, which loads Lean's parser
extensions and obtains source positions from parser syntax nodes. It counts
theorem and example commands after parsing, so comment and string contents do
not count. It reports line and column for each syntax candidate, preserving
multiple declarations on one source line. The comparison reports per-line
count differences from the current regex inventory, including regex-only
matches and parser-only declarations.

The parser tool intentionally does not elaborate theorem bodies. It parses
against the standard `Lean` parser environment. If a fixture uses additional
syntax unavailable there, that file is marked `parse-error`; the report keeps
any candidates parsed before recovery and includes the parser diagnostics.
Those files are not silently counted as complete. A parser error makes the
command exit nonzero. This is the explicit unsupported-file accounting for
this audit.

The regression suite has a synthetic source fixture with nested comments,
string decoys, multiline attributes, modifiers, and two declarations on one
line. It also checks `tests/elab/match_lit_issues.lean`, whose 30 examples are
present in the existing inventory. Run:

```sh
node --test declaration-audit.test.mjs
```

The integration test needs the pinned Lean executable and the upstream checkout
at `upstream/`. Set `LEAN_BIN` or `UPSTREAM_ROOT` to use another local path.
