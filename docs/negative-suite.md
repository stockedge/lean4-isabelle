# Upstream negative fixture audit

`node negative-suite.mjs upstream` audits tracked Lean fixtures under
`tests/elab_fail` at the pinned Lean 4.37.1 commit. It is a separate check from
Lean-to-Isabelle proof conversion: it does not invoke the bridge or Isabelle.

The upstream fixtures carry their expected diagnostics in Lean `#guard_msgs`
commands and adjacent expected-message comments. Lean checks those expectations
while elaborating the fixture. A fixture is marked `checked` only when it has a
`#guard_msgs` directive in code and the pinned Lean executable exits zero. This
means Lean accepted the fixture after matching its guarded diagnostics. An
ordinary compiler error, missing executable, timeout, or mismatched diagnostic
cannot count as a pass.

Fixtures without a code-level `#guard_msgs` directive are reported as
`unsupported` and make the audit fail. The command still writes its report so
the excluded fixture is visible. This is intentionally conservative: the
auditor does not infer expected failures from a file name or from an arbitrary
nonzero Lean exit status.

Run the lightweight auditor tests without a Lean checkout:

```sh
node --test negative-suite.test.mjs
```

Run the full audit from this repository root after checking out the pinned Lean
repository into `upstream` and installing its matching Lean executable:

```sh
node negative-suite.mjs upstream
```

The JSON and JSONL results are written to `build/negative-suite/`. Each row has
one of these statuses: `checked`, `unsupported`, `failed`, `timeout`, or
`runner-error`. The workflow uploads this report even when the audit fails.
