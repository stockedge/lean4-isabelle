# Upstream negative fixture audit

`node negative-suite.mjs upstream build/release/stage1` runs the upstream
Lean 4.37.1 `tests/elab_fail` CTest subset. It is separate from
Lean-to-Isabelle proof conversion.

The audit uses the official CTest entries, which invoke
`upstream/tests/elab_fail/run_test.sh`. That script runs the fixture with
`lean --root=..`, `-DprintMessageEndPos=true`, the upstream linter arguments,
`-DElab.inServer=true`, and any fixture-specific setup. It then normalizes
metavariable suffixes, reference URLs, and measurements, checks the output
against the adjacent `.lean.out.expected` file (or requires empty output when
there is no expected file), and requires the Lean command to fail. Files with
`.lean.out.ignored` follow the upstream rule: exact output comparison is
skipped, but a nonzero Lean exit is still required. CTest also preserves
upstream header snapshot fixture setup and per-file before/after hooks.

Before running, the auditor verifies that the checkout is at the pinned Lean
commit and that CTest registered exactly the tracked `.lean` fixtures, after
applying upstream `.no_test` exclusions. Missing or unexpected CTest entries
fail before execution. The report lists `.no_test` exclusions, ignored-output
fixtures, and fixtures that expect empty output separately. A compiler failure
with a wrong or missing diagnostic fails the upstream output check; a
successful compile fails `check_exit_is_fail`. Timeouts and runner/setup errors
fail the audit as well.

Run the lightweight inventory and CTest-listing tests without building Lean:

```sh
node --test negative-suite.test.mjs
```

To run locally, configure the pinned upstream source with its official Lean
release in `build/release/stage1`, as in `.github/workflows/upstream.yml`, then
run:

```sh
node negative-suite.mjs upstream build/release/stage1
```

The audit writes `build/negative-suite/results.json`, `ctest.log`, and the
CTest JUnit report. The workflow uploads these files even when a test fails.
