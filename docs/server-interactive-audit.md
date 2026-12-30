# Server interactive cancellation audit

This audit runs the pinned upstream `Lean.Server.Test.Runner` harness for the four cancellation fixtures. It verifies the upstream checkout SHA, tracked fixture/harness/snapshot cleanliness, and Lean 4.37.1 version before invoking the same `lean --run run_test.lean <fixture>` command used by `tests/server_interactive/run_test.sh`. It applies the upstream mvar-suffix and reference-URL normalizations, then compares the resulting bytes to each `.out.expected` snapshot. Whitespace, including a trailing space or missing final newline, remains significant.

The audit is separate from proof translation. A matched server-runner snapshot confirms cancellation behavior only. The runner reports diagnostics and trace output; it does not expose the command environment or proof terms needed by the translator. The audit therefore assigns zero translation credit and retains the earlier survey candidates as unconfirmed.

## Pinned survey evidence

The 20-shard survey recorded all four fixtures as resource errors, with 29 possible declarations in total and no emitted source or rejection records:

| Fixture | Candidates | Missing source lines |
| --- | ---: | --- |
| `cancellation.lean` | 15 | 12, 19, 30, 34, 47, 51, 64, 78, 93, 108, 123, 137, 150, 163, 178 |
| `cancellation_empty_by.lean` | 3 | 75, 81, 83 |
| `cancellation_par.lean` | 9 | 26, 32, 36, 47, 53, 57, 68, 74, 78 |
| `cancellation_try_plain.lean` | 2 | 38, 44 |

A local run with a 60 second per-file limit matched three snapshots and timed out on `cancellation.lean`. Re-running with a 300 second per-file limit matched all four snapshots (4/4). The shorter run's timeout is retained as a resource-error observation; the successful full run confirms the expected cancellation behavior. Neither result changes the survey record or grants proof credit.

## Reproduce

From this repository root, with the pinned upstream checkout at `../upstream` and the 20-shard survey artifact at `../survey20`:

```powershell
$env:LEAN_EXE = (elan which lean)
node server-interactive-audit.mjs ..\upstream ..\survey20 .\server-interactive-audit.json 300000
```

The command writes a report even when one fixture fails. It exits nonzero for a runner timeout/error, nonzero runner exit, snapshot mismatch, or when the prior survey does not show all four resource errors. Increase the final timeout argument for a slower host; a timeout is recorded as an error and never as a snapshot match. The report contains captured output and each fixture's prior survey status, missing source lines, and proof credit (always zero).

Run the lightweight checks with:

```powershell
node --check server-interactive-audit.mjs
node --test server-interactive-audit.test.mjs
```
