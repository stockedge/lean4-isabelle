# Additive parser declaration survey

`audit.mjs` remains the legacy line inventory and keeps its original row order
and `SurveyN` IDs. The additive path writes separate `ParserAddN` theories and
does not rewrite prior survey results. It takes the output of the pinned
Lean 4.37.1 parser audit and adds only parser declarations that have no
line-and-kind match in the legacy inventory.

Run it after producing the legacy and parser inventories:

```sh
node audit.mjs upstream
node declaration-audit.mjs upstream --all --batch-size 750 --output build/declaration-audit
node parser-inventory.mjs upstream build/inventory.json \
  build/declaration-audit/report.json build/parser-inventory
node parser-survey.mjs upstream build/parser-inventory/additions.json
node parser-survey.mjs upstream build/parser-inventory/additions.json \
  --cohort partial --output-dir build/parser-survey-partial
```

The parser audit reports parse failures and exits nonzero when they exist. The
additive inventory still writes its machine-readable result: `additions.json`
lists candidate locations, `unresolved.jsonl` lists files that could not be
fully parsed, and `excluded.jsonl` records negative fixtures, declarations
after `#exit`, and legacy candidates absent from the parser result. These
records never receive proof credit. The parser-survey command runs only the
additive locations. Its result is nonzero for unsupported statements, mixed
program/proof lines, setup failures, source-count mismatches, timeouts, or
unconfirmed Isabelle builds.

For the pinned corpus artifact used to seed this implementation, the parser
found 85 additional declaration locations in parse-clean, non-negative files.
It left 689 files unresolved because the standalone parser lacked syntax or
elaboration context, excluded 317 `tests/elab_fail/` fixtures, found 21 legacy
line candidates absent from the parsed commands, and classified 20 legacy
candidates after `#exit` as unreachable. The original parser audit had 4,663 parse-clean files and 752
parse-error files overall. These are inventory counts, not translation proof
counts.

The first baseline replay [run 52704977966](https://github.com/stockedge/lean4-isabelle/actions/runs/52704977966)
verified 13 of the 85 parser-only locations with Isabelle oracle guards. The
other 72 were rejected, program-valued, or unconfirmed. This remains partial
coverage.

The inventory also keeps a separate partial cohort for parser-error files. A
file enters this cohort only when every recorded diagnostic is an `unknown tactic`
error and the diagnostics are complete (not truncated). In the pinned
artifact, that rule selected 68 files and 29 parser-only declaration locations
from 425 parsed candidate nodes. Their original parse errors remain in
`unresolved.jsonl`; `recovered-parse-errors.jsonl` records why their candidate
locations may be attempted. These declarations run under distinct
`ParserPartialAddN` theories and a separate Isabelle output directory. They do
not change or replace the parse-clean 85-candidate baseline.

Each candidate carries a parser line and column. Anonymous examples are
renamed at that exact location, including examples inside command wrappers and
multiple examples on one line. The translator still selects declarations by
line, so the additive runner checks the number of parser candidates and
emitted sources for every selected line. It refuses to credit a line group
when any source is rejected or program-valued. Before adding a theory to the
Isabelle session, the runner checks every emitted `lN` lemma for the expected
`Thm_Deps.all_oracles` guard, including its range obligations. A file is
reported checked only after the pinned session succeeds. The final gate rejects
an empty additive inventory and any run where the verified-addition count is
less than the inventory count.

The manual [`Additive parser declaration survey`](../.github/workflows/parser-additive.yml)
workflow runs the parser comparison, additive inventory, Lean translation, and
Isabelle replay. It uploads unresolved entries and failed translation artifacts
even when the final coverage gate fails.

The workflow also writes `build/parser-coverage.json` from both cohort reports.
It checks SHA-256 links from the legacy inventory and parser audit to the
additive inventory, and from that exact additive inventory to both survey
reports, then verifies each
candidate ID and line group once. The workflow ID and attempt travel with the
inventory and both reports, so matching bytes from different workflow attempts
cannot be combined. It also checks parser-versus-legacy multiplicity and keeps
parse errors, recovered partial rows, and exclusions in the report. Its total covers additive candidates only;
legacy `SurveyN` results from another run are intentionally not added to that
number. The last recorded run verified 23 of 29 partial additions, including
the guided-let `simpUnusedArgs.lean` cases; six remained unverified because
their emitted Lean sources were rejected. The baseline cohort verified 13 of
85 additions. Within that baseline, `defeqAttrib.lean` verified 9 of 15
additions; its six rejected lines were not credited. Taken together, that
earlier run verified 36 of 114 additive candidates. These are earlier
workflow results, not current run totals.

This is flight-lane evidence about the statements translated by the pinned
bridge and checked by Isabelle. Parser recovery failures, unsupported
declarations, expected negative fixtures, and post-`#exit` text remain outside
proof coverage. The run does not establish faithful translation of every Lean
construct or a complete Lean-to-Isabelle proof translation.
