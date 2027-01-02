# Pinned negative and non-proof classification audit

`pinned-negative-nonproof-audit.mjs` adds an independent, read-only
classification layer over the official Lean inventory. It requires the pinned
Lean 4.37.1 commit and a one-to-one output record for every candidate in
`inventory.rows`. Duplicate candidate keys, count drift, an unpinned checkout,
or evidence for a non-candidate fail the audit.

The module emits only three independently evidenced classifications:

| Classification | Required evidence |
| --- | --- |
| `kernel-proof-hole-dependency` | An exact, unique source mapping to a pinned survey rejection for `sorryAx`, with a survey run ID, artifact hash, candidate source hash, declaration name, and the original rejection text. A source `sorry` token by itself never classifies a candidate. |
| `official-negative-fixture` | An exact candidate key and candidate source hash, plus a `tests/elab_fail/` fixture path, pinned fixture source hash and line, matching CTest test name, passed test and run status, expected failed outcome, run ID, report hash, and `official-ctest` oracle label. Candidate-level classification also requires the pinned `.out.expected` snapshot to contain a compiler error at that exact candidate start line; a passing CTest case alone never classifies every declaration in its file. |
| `typed-non-proposition` | An exact candidate key and candidate source hash, plus a pinned `Lean.Meta.inferType` probe record with `isProposition: false`, a rendered type, a non-`Prop` sort, probe run ID, and probe artifact hash. |

Every other candidate is `unclassified`. In particular, unsupported
translation, missing proofs, missing source mappings, and failed marker
binding do not become expected-negative evidence. Fixture evidence is supplied
as a separate manifest; this module validates its candidate key, pinned source
hash, test name, run ID, report hash, status fields, and fixture location but
does not run CTest or parse its report itself. Typed
non-proposition evidence is likewise supplied by a Lean probe; the module does
not infer it from an Isabelle or translator rejection.

For the pinned official CTest run, regenerate candidate-level fixture evidence
from the original CTest `results.json` and pinned Lean Git tree with:

```sh
node official-negative-fixture-evidence.mjs <upstream-root> <inventory.json> <ctest-results.json> <ctest-results.xml> <run-id> <fixture-evidence.json> <sanitized-results.json> <sanitized-ctest-results.xml>
```

The generator checks the complete 317-fixture set, source hashes, exact
expected-output diagnostics, and line ranges. It also checks every passed case
and diagnostic in CTest's JUnit XML output. It writes sanitized JSON and XML
reports with runner paths removed; the strict report verifies both hashes and
each candidate's diagnostic against that fixture's JUnit output.

The lexical `sorry` scan is only corroborating source evidence. A matching
token is recorded in the candidate evidence, but the candidate stays
`unclassified` unless an exact `sorryAx` rejection or a passed official
expected-failure fixture independently confirms the negative result. A token
on a later proof line does not map to the candidate declaration line.

`proofHoleDependenciesFromNegativeInventory` adapts the checked-in negative
inventory format. It accepts only records with a unique candidate-line
mapping, an exact `sorryAx` rejection string, pinned commit/run/artifact
metadata, and a matching pinned candidate source hash. Ambiguous or incomplete
records are skipped and cannot classify a candidate.

Each record contains `{file, line, kind, classification, independentReason,
evidence, rejectedEvidence}`. The report includes the inventory digest, a deterministic digest
over sorted classification records, exact record counts, and
`fullyClassified`. It always reports zero proof credit and zero coverage
adjustment. It is not wired into coverage gates by this change.

Run the focused adversarial checks with:

```sh
node --test pinned-negative-nonproof-audit.test.mjs
```

The library API is:

```js
buildPinnedNegativeNonproofAudit({
  inventory,
  upstreamCommit,
  readSource,
  negativeFixtures,
  typedNonPropositions,
  proofHoleDependencies
})
```

Use `proofHoleDependenciesFromNegativeInventory({ inventory,
negativeInventory, readSource })` to prepare exact proof-hole evidence from the
existing negative inventory report.

The file-based wrapper also checks the upstream checkout revision and that the
inventory and fixture source paths are clean before writing a JSON report:

```sh
node pinned-negative-nonproof-audit.mjs ../upstream ../inventory.json ./negative-nonproof-audit.json
```

Optional fourth through sixth inputs are JSON arrays containing the explicit
negative-fixture, typed-probe, and proof-hole records described above,
including the SHA-256 of the pinned candidate source file. Empty or missing
evidence files do not change a candidate's `unclassified` result.

## Pinned-source sample

`negative-nonproof-sample.mjs` builds a reproducible four-candidate sample
from the checked-in 20-shard negative inventory and the pinned
`tests/elab/4086.lean` source. It selects the exact mapped declarations
`natAbs_elim` and `SurveyExample1`–`SurveyExample3`; it does not treat a
file-wide negative result as evidence for any other line.

```sh
node negative-nonproof-sample.mjs ../upstream reports/negative-inventory-52734356523.json reports/pinned-negative-nonproof-4086-sample.json
```

The current artifact records four exact `sorryAx` dependencies, zero
unclassified candidates, zero proof credit, and zero coverage adjustment.
The sample uses no Meta-only evidence and is not a full-inventory input or a
coverage-gate exemption. The integration tests also remove three of the four
negative records and verify those sibling candidates become unclassified;
they verify a typed non-proposition record changes only its exact candidate
and still leaves proof credit and coverage adjustment at zero.
