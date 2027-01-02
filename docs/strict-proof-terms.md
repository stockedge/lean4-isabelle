# Strict source proof-term replay

The strict proof-term survey is an opt-in check for a deliberately small proof
fragment. It starts from the elaborated Lean proof expression and its exact
proposition, checks supported term nodes and their local goal types, then emits
an Isabelle proof using the corresponding source assumptions and supported
proof constructors. The fixture runner is `node strict-proof-terms.mjs`.

This check has a narrower goal than the legacy statement survey. A legacy
survey result means that Isabelle checked the translated proposition, sometimes
after the bridge selected a proof-guided script and sometimes by independent
reproof. It does not mean that Isabelle replayed the Lean proof term. The
strict fixture reports only its own accepted and rejected declarations and
does not add proof-term credit to existing survey totals.

The source Lean elaborator and its declaration environment remain part of the
trust boundary. The strict translator does not independently call the Lean
kernel to recheck the whole source proof expression; it checks the inferred
types of supported nodes against their expected goals and rejects unsupported
nodes. The bridge is also in the trust boundary because it translates those
nodes and maps Lean assumption slots into Isabelle assumptions. Isabelle
checks the generated obligations with `quick_and_dirty=false`; the fixture
also checks each accepted theorem for oracle dependencies. This checks the
supported proof-term translation and resulting proposition. It does not claim
that Isabelle reconstructs the exact original Lean proof object.

Source-term certificates add a separate structural check over serialized Lean
types, values, and selected declaration dependencies. The checker reconstructs
its formula and proof AST from those expressions and binds the generated
Isabelle helper to the source theorem. Some declarations are handled through
an explicit primitive mapping, and selected helper declarations use pinned
structural or hash checks. The Lean exporter, imported Lean declaration
environment, primitive mapping, Bridge code, serializer and checker remain in
the trust boundary. Isabelle checks the generated HOL theorem and its oracle
dependencies; it does not independently validate Lean imports or prove general
semantic preservation. Certificate counts are a subset of replayed proof
terms, not a separate addition to proof coverage.

## Source and rewritten-input provenance

Each strict survey run records `sourceProvenanceSchema: "strict-source-input-v1"`
and the manifest path `source-input-provenance.jsonl` in
`build/proof-term-survey/survey/run-metadata.json`. The newline-delimited
manifest has one row for every selected inventory file, including rows that
did not produce a Lean input. The inventory adds `sourceSha256` for every
source file; this hashes the raw file blob at the pinned upstream commit.

Every manifest row contains `schema`, `upstreamFile`, `upstreamCommit`,
`inventorySha256`, `rawUpstreamSha256`, `rawUpstreamByteLength`,
`inputStatus`, `inputReason`, `rewrittenCandidates`, `inputArtifact`,
`rewrittenInputSha256`, and `rewrittenInputByteLength`. Hashes are lowercase
SHA-256 hex strings. `inventorySha256` covers the exact `build/inventory.json`
bytes. For `inputStatus: "created"`, `inputReason` is null, the candidate
list records the reachable source declarations as `[line, kind]` pairs, and
`inputArtifact` names the stored `source-input-<inventory-index>.lean` file.
The artifact contains the exact bytes written to the Lean translator input.
The row records those bytes’ hash and byte length, and the result row’s
`proofTermEvidence.sourceProvenance` must equal the manifest row.

For `inputStatus: "not-created"`, the artifact path and rewritten-input hash
and length are null, and the candidate list is empty. The only recognized
reasons are `negative-suite`, `official-elab-uncovered`,
`unreachable-after-exit`, and `verif-build-error`. Such a row must not have
strict proof-term evidence. A successful or otherwise unexplained row without
an input artifact fails report validation.

`audit.mjs`, strict survey generation, and strict report verification read
source bytes from the upstream Git commit, not from the checked-out working
tree. The reader parses NUL-delimited `git ls-tree` output, resolves blobs in
one `git cat-file --batch` call, and addresses the blobs by object ID. This
preserves literal spaces in repository paths and avoids per-file Git
processes. For the inventory’s known tracked Lean symlink aliases, it reads
the pinned target file bytes, matching the established fixture-reader
semantics. On report rebuild, the checker verifies the raw Git source hash and
byte length against both inventory and manifest, recomputes the reachable
candidate list from the pinned inventory and `#exit` position, regenerates
the deterministic rewritten Lean input, and compares its exact bytes, hash,
and length with the archived input. It also requires the stored rewritten
input artifact set to match the manifest exactly.

These checks bind proof evidence to the pinned source and the precise Lean
input bytes. They do not attest that CI ran the translator or Lean frontend;
the run metadata, translator, Lean elaborator, and generated strict evidence
remain part of the trust boundary. Isabelle’s existing replay and oracle
checks remain separate and are still required for proof credit. Provenance
does not add proof credit, make unsupported terms pass, or establish complete
inventory coverage. Non-strict survey artifacts do not use this schema.

### Reproducing report verification

Use the same translator commit recorded in the artifact’s `sourceCommit` and
the same upstream commit recorded in `upstreamCommit`. Keep Git metadata and
the full commit tree available for both checkouts; an exported source archive
does not supply the Git objects used by the provenance verifier.

```sh
git clone https://github.com/stockedge/lean4-isabelle.git lean4-isabelle
cd lean4-isabelle
git checkout --detach "$TRANSLATOR_COMMIT"

git clone --no-checkout https://github.com/leanprover/lean4.git upstream
git -C upstream fetch origin "$UPSTREAM_COMMIT"
git -C upstream checkout --detach "$UPSTREAM_COMMIT"

node --test strict-proof-report.test.mjs
node audit.mjs upstream
```

Extract each survey artifact so its contents are under
`build/proof-term-artifacts/proof-term-survey-N/` (with `inventory.json` and
`proof-term-survey/survey/` at that artifact root), then run:

```sh
GITHUB_SHA="$TRANSLATOR_COMMIT" GITHUB_RUN_ID="$WORKFLOW_RUN_ID" \
  node strict-proof-report.mjs build/proof-term-artifacts all
```

Use `focused` instead of `all` for a one-artifact focused run. Locally,
`STRICT_UPSTREAM_ROOT` may point the report to the pinned upstream Git
checkout; CI uses the default `upstream` directory. The report verifies the
artifact inventory against a fresh audit, matches source and run metadata,
checks strict markers and stored theories, and validates the existing
Isabelle session and oracle evidence. The Node regression suite also rejects
missing schema or manifest rows, removed proof evidence, altered rewritten
input bytes, and input bytes that differ from the deterministic pinned-source
rewrite. The provenance checks do not replace full-scope accounting or the
separate complete-coverage gate.

The provenance-only tamper probe was also run against the downloaded focused
`proof-term-survey-0` artifact from run
[53077974692](https://github.com/stockedge/lean4-isabelle/actions/runs/53077974692).
The original manifest and rewritten input passed; removing that file’s
manifest row, changing a byte in its archived Lean input, and removing the
schema each failed validation. This probe exercises the provenance checks on
real downloaded files; it is not a claim that this historical artifact passes
the full strict-theory report for the later translator revisions.

For the `trivial` source term, the certificate marker retains the raw source
constant and the exported environment entry. The independent source-term
validator accepts this one conversion only when the entry has the exact name
`trivial`, no universe parameters, type `True`, and body `True.intro`, with no
additional fields in the raw constant expressions. It then derives `SCTrueIntro`
for the HOL certificate while retaining the original raw `trivial` reference
and declaration evidence in the artifact. This case does not assume an axiom
named `trivial`; its remaining trust is the Lean elaborator/exporter that
emitted the expression and environment entry, plus the structural validator.
The bridge gathers this environment evidence only when the validated proof
constructor tree contains a `trivial` proof leaf. It does not collect evidence
from proposition types, binder metadata, or unused marker fields.

The fixture covers two declarations with the same proposition and different
selected assumption slots, a supported introduction proof, an unrelated
axiom, an axiom used by a proof, an unused fake proof passed through an
application, an unsupported classical proof, a generic proof form, and a proof
hole. It also exercises a deliberately invalid Lean expression through the
helper. Unsupported terms must be rejected rather than routed through the
legacy generic proof fallback. These checks are regression coverage for this
finite fixture, not a completeness claim for Lean proofs.

The separate full-coverage gate is stricter than a completed measurement. It
requires every accepted proof-term marker to have an independently validated
source-term certificate, and requires every such certificate to be replayed by
Isabelle. The certificate accepted and Isabelle-checked counts must match the
proof-term accepted and Isabelle-checked counts, with zero unchecked
certificates. Missing certificate fields fail closed; an empty inventory also
fails the positive checked-proof requirement. Focused certificate runs remain
finite regression evidence and do not satisfy full-inventory coverage.

## Official full-scope measurement

Run [53026962621](https://github.com/stockedge/lean4-isabelle/actions/runs/53026962621),
at translator commit `b84557893e20ca9d1617becafdf8b0ecc71cbbb0`, selected all
23,039 candidates across 2,530 files. The report records 230 accepted proof
terms and all 230 passed Isabelle replay, 20,151 rejected records, and 2,658
unmarked declarations. It paired 2,089 rejected records with independent
non-proof evidence and reported 20,720 unresolved candidates.

Reviewing stored-theory provenance found 410 mapped rejected records in
marker-mismatch rows without a stored source theory. Those rows cannot receive
non-proof credit. Fourteen of the 2,089 paired records came from those rows,
so the conservative verified count is 2,075 and the unresolved count is
20,734. The original archived JSON remains byte-for-byte unchanged and retains
its produced counts; these adjusted figures are the result of the follow-up
provenance review.

The report contains structured diagnostic tails for 19,741 of the 20,151
rejection records. The mismatch rows have 436 raw rejection comments, of which
410 map to candidate rejection records; 26 are unbound. The missing source
theories and unbound comments prevent complete diagnostic attribution. Do not
read the dependency or proof-head counts as exhaustive.

The durable report is
[`proof-term-coverage-53026962621.json`](../reports/proof-term-coverage-53026962621.json),
SHA-256 `c105732fb99da8b4ff0bc370ff83d0ac9a004b55ca4ca101f824589e5d0d2561`.

### Full-scope measurement 4

Run [53034928225](https://github.com/stockedge/lean4-isabelle/actions/runs/53034928225),
at translator commit `06afcc774b5f0471ee09458187e70e775aff5927`, selected all
23,039 candidates. It accepted 244 strict proof terms, and Isabelle replayed
all 244. The report records 19,727 strict rejections, of which 2,075 have
independently validated non-proof evidence; 17,652 remain unclassified. Another
3,068 candidates have no strict marker. The conservative accounting is 244
replayed proofs, 2,075 classified rejections, and 20,720 unresolved candidates.
This is a full-scope measurement with incomplete coverage, not a full-coverage
result.

The standalone term-certificate runner is a separate finite check. Clean run
[53034915121](https://github.com/stockedge/lean4-isabelle/actions/runs/53034915121)
checked two source declarations: `source_identity` selects the first proof
assumption, while `source_second` has assumptions `hP : P` and `hQ : Q` and
selects `hQ` to prove `Q`. It also checks a swapped assumption-slot rejection
and oracle dependencies in Isabelle. These two fixtures do not add proof credit to the
23,039-candidate survey.

The durable full4 report is
[`proof-term-coverage-53034928225.json`](../reports/proof-term-coverage-53034928225.json),
SHA-256 `c1488de2473492c13b33f388c9a81fd2fbe6efa5a9c4d8ac393e099a08a83b0`.

### Full-scope measurements 5 and 6

Run [53040852814](https://github.com/stockedge/lean4-isabelle/actions/runs/53040852814),
at translator commit `c83bab5f3f566c15e4d4000ab834d4c7953acd9c`, selected all
23,039 candidates across 2,530 files. It accepted 296 strict proof terms, and
all 296 passed Isabelle replay. The report records 15,640 rejection records,
1,832 independently validated non-proof rejections, and 7,103 candidates with
no strict marker. Its marker-mismatch diagnostics remain incomplete; the
archived report preserves the run's original accounting.

Run [53044049173](https://github.com/stockedge/lean4-isabelle/actions/runs/53044049173),
at translator commit `f96667f12a9e384bfdcd0baa96ff87f2f1622d51`, also selected
all 23,039 candidates. It accepted and replayed 309 strict proof terms, with
2,075 independently validated non-proof rejections. Another 3,068 candidates
had no strict marker, and 17,587 rejection records remained unclassified. The
conservative full-inventory accounting is 309 replayed proofs, 2,075
classified non-proofs, and 20,655 unresolved candidates. The module-mode
self-check completed without the 342 failures recorded by the earlier
candidate. These remain incomplete measurements, not full-coverage results.

The clean standalone certificate fixture remains separate and is not added to
either full-scope count. Certificate support is a subset of strict accepted
proofs when measured in a full survey.

The durable full5 report is
[`proof-term-coverage-53040852814.json`](../reports/proof-term-coverage-53040852814.json),
SHA-256 `893da44eb10538f233902bfc3e5048ee195b5994e210ab8234d0a51c79c10341`.
The durable full6 report is
[`proof-term-coverage-53044049173.json`](../reports/proof-term-coverage-53044049173.json),
SHA-256 `eb0c0ebfbd87ddc930be63ba78a796a3f65068222c7d275105aaeabaebe55bab`.

### Full-scope measurement 7

Run [53055911797](https://github.com/stockedge/lean4-isabelle/actions/runs/53055911797),
at translator commit `880b7191acec5753f56923a08c101d2c2dd50255`, selected all
23,039 candidates. The strict report accepted 309 proof terms and Isabelle
replayed 305; four accepted terms remain unchecked. It recorded 19,921
rejections, with 2,070 independently validated non-proof classifications and
17,851 unclassified rejections. Another 2,809 candidates had no marker, and
177 markers failed one-to-one source matching. The conservative unresolved
count is 20,664.

Twelve accepted terms had source-term certificates; eight were Isabelle
checked and four were not. The four unchecked certificate cases are the three
`tst1`/`tst2`/`tst3` declarations from `tests/elab/tacticExtOverlap.lean` and
`SurveyExample1` in `tests/elab/8815.lean`. Their generated final fact retained
the lookup `[x0, x1] ! 1`, so Isabelle could not close the translated
implication. They receive no replay credit. A follow-up changes the explicit
list-lookup rewrite order and unfolds `One_nat_def`; the later run 53059489631
replayed all four cases. This run is incomplete coverage, not a full-coverage
result.

The durable report is
[`proof-term-coverage-53055911797.json`](../reports/proof-term-coverage-53055911797.json),
SHA-256 `24480dea04da46eeceae150778efd0abf24825ebf7a568df37e70408ed82ebac`.

### Full-scope measurement 8

Run [53059489631](https://github.com/stockedge/lean4-isabelle/actions/runs/53059489631),
at translator commit `7edad2844c6a1813e2f12818c6c7240f5069a39e`, selected all
23,039 candidates. It accepted 312 strict proof terms and Isabelle replayed
all 312. The report records 19,918 rejections, including 2,070 independently
validated non-proof classifications; 17,848 rejections remain unclassified.
Another 2,809 candidates have no marker and 177 markers remain unmatched,
leaving 20,657 unresolved inventory candidates. This is incomplete full-scope
coverage.

Relative to run 53055911797, this run accepted four additional declarations:
`tests/elab/1549.lean:8` and `tests/elab/skipAssignedInstances.lean:41`
(`iff_of_true'`), `tests/elab/753.lean:8` (`true_iff_true`), and
`tests/elab/etaStructMajor.lean:19` (`tautext`). One declaration accepted in
run 53055911797, `tests/elab/try_eval_suggest.lean:36`, was rejected here with
an `of_eq_true` proof depending on `propext`. Its `first_par | rfl | simp_all`
choice can vary with whichever branch finishes first, so the earlier
acceptance is not counted as evidence in this run.

The report records 12 accepted source-term certificates, all 12 checked by
Isabelle. These certificates are a subset of the 312 strict proof-term
acceptances. The other 300 accepted terms do not yet have an independently
reconstructed source-term certificate, so the separate strict full-coverage
gate remains failing. The inventory unresolved count above follows the
proof-term classification and does not include this additional certificate
coverage gap.

The durable report is
[`proof-term-coverage-53059489631.json`](../reports/proof-term-coverage-53059489631.json),
SHA-256 `0de66086a2fe3cdec8fc74d580870ecff425d7ddb58e68df2e74a88ac8861878`.

### Earlier full-scope measurement

The official all-scope strict survey is separate from the ordinary statement
survey. The pinned inventory contains 23,039 candidates across 2,530 files.
Run [53021079489](https://github.com/stockedge/lean4-isabelle/actions/runs/53021079489),
at translator commit `d65968aea1c0f9baae20608ab323d799c481c05f`, recorded 234
accepted proof terms, 20,147 rejected terms, and 654 declarations without a
strict marker. Isabelle replay completed for 221 accepted terms; 13 accepted
terms remained unverified. The report records 2,004 unclassified inventory
candidates. Rejection and unsupported status do not establish that a source
declaration is a non-proof, so this is a measurement with incomplete coverage,
not a full-coverage result.

The durable report is
[`proof-term-coverage-53021079489.json`](../reports/proof-term-coverage-53021079489.json),
SHA-256 `507d9aadcc6d88c6da5f50b2ed6ef1707d48bed7be3fc2d85091c83d2ad67b0a`.

### Full-scope measurement 9

Run [53063284320](https://github.com/stockedge/lean4-isabelle/actions/runs/53063284320),
at translator commit `1a8ee7cee39ba26955af61df5b370030ce43fc4f`, selected all
23,039 candidates. It accepted 313 strict proof terms and Isabelle replayed
307; six accepted terms remain unchecked. It recorded 19,917 rejections, with
2,070 independently validated non-proof classifications and 17,847
unclassified rejections. Another 2,809 candidates had no strict marker and
177 markers were unmatched, leaving 20,662 inventory candidates unresolved.
This is an incomplete full-scope measurement.

The report records 35 accepted source-term certificates, 29 checked by Isabelle
and six unchecked. The six failed generated theories contain list lookups at
index 2, printed as `[x0, x1, x2] ! 2`: `doc/examples/Certora2022/ex19.lean`
(two candidates), `tests/elab/casePrime.lean`, `tests/elab/and_intros.lean`, and
`doc/examples/NFM2022/nfm19.lean` (two candidates). The next candidate renders
positive certificate indices as explicit nested `Suc` terms and adds a
three-proposition regression. Those changes are not part of this archived run.

Relative to run 53059489631, one additional proof was accepted at
`tests/elab/simp2.lean:28` (`ex2`); no prior accepted proof was lost. The
certificate replay gap remains separate from proof-term acceptance: all 35
certificate acceptances are a subset of the 313 proof-term acceptances, and
only the 29 replayed certificates receive certificate credit.

The durable report is
[`proof-term-coverage-53063284320.json`](../reports/proof-term-coverage-53063284320.json),
SHA-256 `9ea8294c6394377f9717aaedb1b40b2c5cc98b5259395970bec929f61fcf948b`.

### Full-scope measurement 10

Run [53066230529](https://github.com/stockedge/lean4-isabelle/actions/runs/53066230529),
at translator commit `b59d2402022eaa3adfb8e341ea95c69f85ba6f45`, selected all
23,039 candidates. It accepted 314 strict proof terms and Isabelle replayed
all 314. The report records 19,917 rejections, including 2,070 independently
validated non-proof classifications and 17,846 unclassified rejections. A
further 2,809 candidates had no strict marker and 177 markers were unmatched,
leaving 20,655 unresolved inventory candidates. This remains incomplete
coverage.

All 35 accepted source-term certificates were replayed by Isabelle; they are a
subset of the 314 accepted strict proof terms. Relative to run 53063284320,
this run added `tests/elab/try_eval_suggest.lean:36` and lost no accepted
proofs. Its source uses `first_par | rfl | simp_all`, so the selected branch
can depend on which branch finishes first; this one-run acceptance should not
be treated as stable support across runs.

The focused strict fixture had a stale assertion expecting five source
certificate markers when six were emitted. The assertion is corrected to six
in this archive branch. The durable report is
[`proof-term-coverage-53066230529.json`](../reports/proof-term-coverage-53066230529.json),
SHA-256 `b1f274d7a237aba12fe4345dffffd90974286ddee8c0348a2789edf55bb7bae8`.

### Full-scope measurement 11

Run [53068077161](https://github.com/stockedge/lean4-isabelle/actions/runs/53068077161),
at translator commit `10608401508aec25d5ac884152c745f54dad64be`, selected all
23,039 candidates. It accepted and Isabelle replayed all 314 strict proof
terms. The report records 19,917 rejections, including 2,070 independently
validated non-proof classifications and 17,846 unclassified rejections. A
further 2,809 candidates had no strict marker and 177 markers were unmatched,
leaving 20,655 unresolved inventory candidates. This remains incomplete
coverage.

It checked 134 accepted source-term certificates. These are a subset of the
314 proof-term acceptances; the other 180 accepted proof terms still lack a
certificate, so the separate strict full-coverage gate remains failing.

The prior full-scope run 53066230529 and its 314/314 proof replay and 35/35
certificate replay are documented above. A separate focused CI failure,
53068067812, found that the True.intro mutation regression still searched for
the old `by (rule TrueI)` output after True.intro became certificate-backed.
The follow-up mutation changes the certified theorem's final `show "True"`
into `by simp` and requires the independent splitter to reject the changed
block. It does not affect full-scope counts.

The durable report is
[`proof-term-coverage-53068077161.json`](../reports/proof-term-coverage-53068077161.json),
SHA-256 `9e63813552bb82c398863383b56fc8fe8d0c0dcc792412ab40f2c3787a0085a1`.

### Full-scope measurement 12

Run [53069304596](https://github.com/stockedge/lean4-isabelle/actions/runs/53069304596),
at translator commit `fabfe3986d6a79ddefbfa1cb35b96a3fc4c211d4`, selected all
23,039 candidates. It accepted and Isabelle replayed all 314 strict proof
terms. The report records 19,917 rejections, including 2,070 independently
validated non-proof classifications and 17,846 unclassified rejections. A
further 2,809 candidates had no strict marker and 177 markers were unmatched,
leaving 20,655 unresolved inventory candidates. The report's accepted theorem
set and counts match full13.

It checked 134 source-term certificates, a subset of the 314 accepted proof
terms. The other 180 accepted terms lack certificates, so the separate
strict full-coverage gate still fails.

Focused CI run 53069291656 exposed a stale oracle-guard skip list: `l2` was a
certified `True.intro`, but the runner's source-only guard loop did not know it
was certificate-backed. Commit `60c83dbe84e1ff938465abbf54ccf14e92c4957a`
derives that set from the independently validated split plan and checks a
combined lemma/checker oracle guard for every certificate. The full-scope
report above predates that focused runner fix.

The durable report is
[`proof-term-coverage-53069304596.json`](../reports/proof-term-coverage-53069304596.json),
SHA-256 `1edc757372758471b25d804a313917f41e91cf1ce88a199c8845c3e0b05394a2`.

### Full-scope measurement 15

Run [53072320502](https://github.com/stockedge/lean4-isabelle/actions/runs/53072320502),
at translator commit `d8be8b8921252c8b7aab7a9ec3595eec2c5791c0`, selected all
23,039 candidates. It accepted and Isabelle replayed all 314 strict proof
terms. The report records 19,916 rejections, including 2,070 independently
validated non-proof classifications and 17,846 unclassified rejections. A
further 2,809 candidates had no strict marker and 177 markers were unmatched,
leaving 20,655 unresolved inventory candidates. Coverage remains incomplete.

The run checked 134 source-term certificates, all of them replayed by Isabelle.
These certificates are a subset of the 314 accepted proof terms; the other 180
accepted terms still lack certificates, so the separate full-coverage gate
fails. The report is unchanged from the CI artifact and has SHA-256
`6ebc02b8f842000243d717eff863287e6f20454d7ef65c18519a514ccbbc6a00`.

Focused CI run 53072299728 found that the ordinary strict replay accepts a
nested `id` wrapper but the fixture still expected a rejection marker. The
test now checks the distinction directly: ordinary strict proof-term replay
accepts `id (id h)`, while the independent source-term certificate grammar
still rejects nested `id` proof syntax. The raw nested-id certificate negative
tests remain in place. This is a fixture expectation correction and does not
change the archived full-scope counts.

The durable report is
[`proof-term-coverage-53072320502.json`](../reports/proof-term-coverage-53072320502.json).

### Full-scope measurement 19

Run [53080320331](https://github.com/stockedge/lean4-isabelle/actions/runs/53080320331),
at translator commit `d84e7192297e6a24843f9fbda77396016383e5c6`, selected all
23,039 candidates. The independent rebuild report records 314 accepted strict
proof terms, all replayed by Isabelle; 19,916 rejections; 2,070 independently
validated non-proof classifications; 2,809 candidates without strict markers;
177 unmatched markers; and 20,655 unresolved candidates. The overall strict
coverage gate remains incomplete.

It checked 171 source-term certificates, up from 134 in measurement 15, with
all 171 replayed. The new certificates include 36 `SCTrueIntro` conversions
from exact `trivial` environment declarations and one conjunction proof whose
`trivial` leaf is nested under `And.intro`. The other 143 accepted proof terms
still lack certificates. The accepted proof-term set remains the same 314
source keys as measurement 15.

All 20 CI measurements passed. The aggregate report has SHA-256
`a8c43636efa4a46763ec184cfed2ec0e3d9696ac0379803e4f5922ae9fdc250e` and is
byte-identical to the independent rebuild archived below; its Git blob is
`658bf52c61aca815e51dced17159bf53d0bd830c`. Only the full-coverage gate failed,
because 143 accepted proof terms still lack source certificates and 20,655
candidates remain unresolved.

Focused CI run 53077390361 exposed a stale certificate count. Full survey run
53077397783 failed shard 3 because environment evidence for a nested
`trivial` proof was omitted. The follow-up gathers that evidence from the
structurally validated proof tree and rejects evidence present only in a type
or metadata. These failures do not change the archived report's counts.

The durable independent report is
[`proof-term-coverage-53080320331.json`](../reports/proof-term-coverage-53080320331.json),
SHA-256 `a8c43636efa4a46763ec184cfed2ec0e3d9696ac0379803e4f5922ae9fdc250e`.

### Full-scope measurement 22

Run [53083168159](https://github.com/stockedge/lean4-isabelle/actions/runs/53083168159),
at translator commit `aad61023c35b9c6ae9637e7672e513d4454c357c`, measured all
23,039 candidates from 2,530 pinned source files. All 20 survey shards, report
validation, and focused strict jobs succeeded; only the full-coverage gate
failed. The report records 313 accepted proof terms, all 313 replayed by
Isabelle, 19,917 rejections, 2,070 independently validated non-proof
classifications, 17,847 unclassified rejections, 2,809 declarations without
strict markers, and 177 unmatched markers. This leaves 20,656 unresolved
candidates.

The 171 accepted source-term certificates all passed Isabelle replay and have
the same source keys as measurement 19. The other 142 accepted proof terms
still lack certificates. The accepted proof-term count decreased from 314 in
the previous 20-shard run because `tests/elab/try_eval_suggest.lean:36` took a
different `first_par` branch; this report credits the result from this run.

The strict provenance manifest covers all 2,530 selected files: 2,393 have a
stored rewritten Lean input, 125 are negative-suite files, five have only
post-`#exit` candidates, and seven are outside strict official-elaboration
coverage. The archived report is copied directly from the CI report and has
SHA-256
`1890fd5746646d6279a7d6cb47836ddff8c3fc03cdf927244c00b415ca6f8e9f`.

The durable report is
[`proof-term-coverage-53083168159.json`](../reports/proof-term-coverage-53083168159.json).

### Full-scope measurement 23

Run [53089189314](https://github.com/stockedge/lean4-isabelle/actions/runs/53089189314)
used translator commit `08ba33686ff6ba718312b4781846be6aba834f1f` and the
pinned upstream commit recorded in the report. It covered all 23,039 inventory
candidates across 2,530 files. The strict proof-term report records 314 accepted
proof terms, all 314 replayed by Isabelle, and 203 source-term certificates,
all 203 checked by Isabelle. The certificates are a subset of the accepted
proof terms; the other 111 accepted terms have no source-term certificate.

The report records 19,916 rejected proof terms, 2,070 independently validated
non-proof classifications, 17,846 unclassified rejections, 2,809 source
declarations without strict markers, and 177 unmatched strict markers. In
total, 20,655 candidates remain unclassified. Four files have resource-error
status. Full coverage remains incomplete. All 20
survey shards and report validation completed. Shard 15 session 0 timed out;
issue 4063 was ultimately batch-checked. This is run-specific evidence: Lean's
`first_par` can choose different proof shapes between runs, which can change
certificate eligibility even when the source and translator are unchanged.
Compared with measurement 22, this run lost no source certificate keys and
added 32: 15 Nat reflexivity, 9 hypothesis, 7 True introduction, and 1 False
elimination certificate.

The run report identifies source commit `08ba33686ff6ba718312b4781846be6aba834f1f`.
The later commit `9e94ab2189ae35205be7f03876782d57a2319007` changes only a
strict test assertion to match the rendered certificate simplifier statement;
the translator source was unchanged. Focused strict and regression CI runs
[53090569523](https://github.com/stockedge/lean4-isabelle/actions/runs/53090569523)
and [53090569520](https://github.com/stockedge/lean4-isabelle/actions/runs/53090569520)
passed at that test-only fix.

The archived report was copied byte-for-byte from the CI report and has
SHA-256 `bca53c6dfae9c1db2b1308643536d6507332ecda00e556c568e583c55af12dd8`.
Its source provenance binds rewritten Lean input artifacts to raw bytes from
the pinned upstream tree. It does not classify every candidate or prove
general semantic preservation of the translator. The completeness gate failed
because the remaining inventory candidates are not all verified.

The durable report is
[`proof-term-coverage-53089189314.json`](../reports/proof-term-coverage-53089189314.json).

### Full-scope measurement 24

Run [53091810539](https://github.com/stockedge/lean4-isabelle/actions/runs/53091810539)
used translator commit `72e8c2b11eca099ce29cebe5315590433ecf461f` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. It selected all
23,039 candidates across 2,530 files. Isabelle replayed all 314 accepted strict
proof terms and checked all 219 source-term certificates. The other 95 accepted
terms remain uncertified.

The report records 2,070 independently validated non-proof classifications,
17,846 unclassified rejections, 2,809 declarations without strict markers, and
177 unmatched markers. In total, 20,655 candidates remain unclassified. Four
files have resource-error status. Only the completeness gate failed; full
coverage remains incomplete. The 219 certificates are a subset of the 314
replayed proofs.

The uploaded `proof-term-coverage.json` artifact from run 53091810539 was
archived byte-for-byte and has SHA-256
`a72bee13ab830b63ffed89c43cd42a8b5759b5eb140c11bf73345e48ae13c19c`.

Compared with measurement 23, this run observed 16 additional `SCNatRefl`
certificates and zero certificate losses. Lean's `first_par` can choose
different proof shapes between runs, so this observed gain is run-specific.
Four files have resource-error status; shard 10 session 0 timed out.

After this run, the module replay harness was fixed to pass the full generated
theory into the acceptance-evidence check. The certificate audit also added
negative tests for forged Nat OfNat instances, universes, carriers, and numeral
payloads. Focused module-harness CI runs
[53092850268](https://github.com/stockedge/lean4-isabelle/actions/runs/53092850268)
and [53092850264](https://github.com/stockedge/lean4-isabelle/actions/runs/53092850264)
passed.

The durable report is
[`proof-term-coverage-53091810539.json`](../reports/proof-term-coverage-53091810539.json).

### Full-scope measurement 25

Run [53094997502](https://github.com/stockedge/lean4-isabelle/actions/runs/53094997502)
used translator commit `ff1d4a841094a2ab29c1a009dcfcb26748057607` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shards
completed. The run replayed all 314 accepted strict proof terms and checked
252 source-term certificates; 62 accepted terms remain uncertified. The
certificates are a subset of the replayed proofs.

Compared with measurement 24, the run gained 25 `SCNatTrans` and eight
`SCNatSymm` certificates with zero certificate losses. This observed gain can
vary when Lean selects a different proof shape. The new checks verify premise
and endpoint structure for those named rules; they do not independently check
the declarations' bodies, so these 33 gains are not full source-declaration
validation.

The report records 2,070 independently validated non-proof classifications,
17,846 unclassified rejections, 2,809 declarations without strict markers, and
177 unmatched markers. In total, 20,655 candidates remain unclassified. Four
files have resource-error status, and the logs contain nine timeout lines.
Only the completeness gate failed; full coverage remains incomplete.

The archived report SHA-256 is
`77f389b744255e5ddab8e61638669f801b927d53b5a47e88dd5b834110c36164`.

The durable report is
[`proof-term-coverage-53094997502.json`](../reports/proof-term-coverage-53094997502.json).

### Full-scope measurement 26

Run [53108985126](https://github.com/stockedge/lean4-isabelle/actions/runs/53108985126)
used translator commit `7c43181cb1626e0c1a10c870700dd05d5ebe3e56` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shards
completed. Isabelle replayed all 320 accepted strict proof terms and checked
254 source-term certificates; the certificates are a subset of those replayed
terms, leaving 66 accepted terms uncertified. Relative to measurement 25, the
run gained two `SCAndIntro` certificates and one `SCOfEqTrue` certificate.
It lost `tests/elab/rwa.lean:299` because the required exported `Eq.trans`
declaration body was missing. This measurement's set is run-specific because
Lean can select different proof forms.

The run has four files with resource-error status. Its completeness gate failed
because 20,655 candidates remain unclassified; the run does not establish full
coverage. The report field `verifiedNonProofRejections` is 2,064, but this
count is provisional and must not be described as an established number of
non-proof declarations. The accompanying classification audit records 2,458
`kernel-proof-hole-dependency` rows and zero `typed-non-proposition` or
`official-negative-fixture` rows; the discrepancy is under audit. Preserve the
report's exact metric name when referring to the 2,064 value.

Subsequent reports expose the independently matched rejection counts by evidence
source: `verifiedKernelProofHoleRejections`,
`verifiedTypedNonPropositionRejections`, and
`verifiedOfficialNegativeFixtureRejections`. Their sum must equal
`verifiedNonProofRejections`. These fields count only candidates whose strict
rejection marker also matches the corresponding pinned evidence; the audit's
overall category totals are not substituted for matched rejection counts.

Follow-up workflows [53111018362](https://github.com/stockedge/lean4-isabelle/actions/runs/53111018362)
and [53111018391](https://github.com/stockedge/lean4-isabelle/actions/runs/53111018391)
passed. The archived report has SHA-256
`349ef70c7489f424018f86f52102f55e8598f8ccfcbb273c29fe5903ccd0b910`.

The durable report is
[`proof-term-coverage-53108985126.json`](../reports/proof-term-coverage-53108985126.json).

### Full-scope measurement 27

Run [53118867886](https://github.com/stockedge/lean4-isabelle/actions/runs/53118867886)
used translator commit `eb3908b9d4be1e7b9f89097fa0bca40f920e4d17` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shards
completed, and Isabelle checked all 321 accepted proof terms. The run checked
255 source-term certificates; these are a subset of the replayed terms, leaving
66 accepted terms without a source-term certificate. Compared with measurement
26, it gained the `SCNatTrans` certificate for `tests/elab/rwa.lean:299` and
lost no accepted proof-term keys. The report hash matches the CI artifact
byte-for-byte: SHA-256
`6ab88bbeea539d2f6bcf6a40526bbc65d1a94a7ec25966bf7a7471abaf7f5a83`.

Only the completeness gate failed. The run reports four resource-error files
and 15 timeout log lines; 20,648 inventory candidates remain unclassified. It
credits 2,070 verified kernel-proof-hole rejections, zero typed-non-proposition
rejections, and zero official-negative-fixture rejections. The increase of six
verified rejections from measurement 26 reflects proof-hole evidence
precedence and exact marker matching. The independent audit's 2,458
`kernel-proof-hole-dependency` rows are raw candidate classifications, not
credited rejection evidence; lexical `sorry` text or an unsupported theorem
does not receive non-proof credit. This audit provides no positive count for
typed non-propositions or official negative fixtures.

The recovered declaration checks bind serialized type/value expressions to
exact exported declarations and validate private-import origin and module
provenance. `propext` is admitted only with its exact proposition-extensionality
type. The translated fragment and explicitly checked source declarations remain
trust boundaries, so this partial measurement does not establish coverage of
all Lean proof terms. Focused runs
[53118860840](https://github.com/stockedge/lean4-isabelle/actions/runs/53118860840)
and [53118860794](https://github.com/stockedge/lean4-isabelle/actions/runs/53118860794)
passed.

The durable report is
[`proof-term-coverage-53118867886.json`](../reports/proof-term-coverage-53118867886.json).

### Full-scope measurement 28

Run [53127936686](https://github.com/stockedge/lean4-isabelle/actions/runs/53127936686)
used translator commit `2551f0a5bf8538a94b83d201aa40f08b9ed80f68` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 survey
shards completed. Isabelle replayed all 301 accepted strict proof terms and
checked 262 source-term certificates, a subset of those replays; 39 accepted
terms remain uncertified. Compared with measurement 32, it added seven
`List Nat` reflexivity certificates and lost no accepted proof-term keys.

The exact List certificate accepts the pinned `List Nat` carrier and reflexive
endpoints, emits a quoted Isar binder type, and unfolds the list valuation when
checking the translated theorem. Other containers remain outside this
certificate case. The stricter carrier check reduced uncertified replays by 20:
two Array cases in `list_variables_linter`, two `rflTacticErrors` cases, and 16
cases in string-related files.

The report records 20,651 unclassified candidates, 2,070 verified kernel
proof-hole rejections, and 17 verified typed-non-proposition rejections; there
were no verified official-negative-fixture rejections. The independent
classification artifact itemizes the 17 cases: 10 in `tests/elab` (six Nat,
three Bool, one Int) and seven in `tests/server_interactive` (all Nat).

| File | Source lines | Type |
| --- | --- | --- |
| `tests/elab/1420.lean` | 1 | Nat |
| `tests/elab/1850.lean` | 1 | Nat |
| `tests/elab/change.lean` | 37 | Nat |
| `tests/elab/classical.lean` | 1, 9, 14 | Bool |
| `tests/elab/replace_tac.lean` | 23, 28, 33 | Nat |
| `tests/elab/showTests.lean` | 7 | Int |
| `tests/server_interactive/explicitAppInstHole.lean` | 5 | Nat |
| `tests/server_interactive/highlight.lean` | 28, 34, 45 | Nat |
| `tests/server_interactive/hoverTacticHoleSibling.lean` | 8, 11, 14 | Nat |

Each credited non-proposition is bound to its exact pinned source line and
source hash, Bridge's raw declaration type AST, and the matching global
constant signature. Four files had resource-error status. The only failed gate
was completeness, since full coverage remains incomplete. Focused runs
[53127919294](https://github.com/stockedge/lean4-isabelle/actions/runs/53127919294)
and [53127918921](https://github.com/stockedge/lean4-isabelle/actions/runs/53127918921)
passed.

The archived report matches the supplied CI artifact byte-for-byte. Its
SHA-256 is
`002226538def4d43af439e621c0b4b4f1f64ea83dc8fc9250f739c952b1a976c`.

The durable report is
[`proof-term-coverage-53127936686.json`](../reports/proof-term-coverage-53127936686.json).

### Full-scope measurement 29

Run [53134981573](https://github.com/stockedge/lean4-isabelle/actions/runs/53134981573)
used translator commit `9a58e17d1f5998c62853b28c5bde2b97f4987976` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shards
succeeded. Isabelle replayed all 303 accepted strict proof terms and checked
264 source-term certificates, a subset of those replays; 39 accepted terms
remain uncertified. Compared with measurement 28, it gained two Array Nat
reflexivity certificates at `tests/elab/list_variables_linter.lean:52` and
`:70`, with no accepted certificate losses. Both source terms replay as
`SCArrayRefl (SCArrayVariable (0))`. This Array Nat case uses its own
`strict_cert_array` carrier and remains distinct from the List Nat reflexivity
certificates; it does not broaden the supported grammar to other Array proofs.

The report records 20,649 unclassified candidates, 2,070 verified kernel
proof-hole rejections, and 17 verified typed-non-proposition rejections; there
were no verified official-negative-fixture rejections. Four files had
resource-error status. The only failed gate was completeness, since full
coverage remains incomplete. Focused strict runs
[53134976696](https://github.com/stockedge/lean4-isabelle/actions/runs/53134976696)
and [53134976615](https://github.com/stockedge/lean4-isabelle/actions/runs/53134976615)
passed.

The evidence checks exact exported declaration payloads and private-import
origin for recovered declarations. The supported certificate grammar and
pinned source declarations remain trust boundaries, and the counts do not
establish complete proof-term coverage.

The archived report matches the supplied CI artifact byte-for-byte. Its
SHA-256 is
`5a65f1b11d902c618b0308769d6981a4734607d558548c5664f4e03443b14ba9`.

The durable report is
[`proof-term-coverage-53134981573.json`](../reports/proof-term-coverage-53134981573.json).

### Full-scope measurement 30

Run [53148007832](https://github.com/stockedge/lean4-isabelle/actions/runs/53148007832)
used translator commit `7dd354918f613ed28283763ae5e30c22ef2d9af3` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shards
completed. Isabelle replayed all 319 accepted strict proof terms and checked
280 source-term certificates; 39 accepted terms remain uncertified. There
were no accepted proof-term losses compared with measurements 35 or 36.

Compared with measurement 35, this run added 16 exact String reflexivity
certificates: 12 from `tests/elab/rawStrings.lean`, three from
`tests/elab/simprocString.lean`, and one from
`tests/elab/string_neq_kernel_cost.lean`. Measurement 36 had 32 accepted terms
batch-unconfirmed across seven files after the strict survey timeout. The
increased per-session timeout let this run finish Isabelle replay for all 319
accepted terms, including the previously interrupted `Interrupt_Breakdown`
case (shard 9, session 22). Focused strict runs
[53148015992](https://github.com/stockedge/lean4-isabelle/actions/runs/53148015992)
and [53148024433](https://github.com/stockedge/lean4-isabelle/actions/runs/53148024433)
passed.

The String certificates check exact literal ASTs and preserve the raw Lean
String literal data and String carrier. Their HOL datatype and semantics are
modeled separately, and the proof checker validates the certificate against
that model; this does not identify String with a list type. The evidence is
bounded to the supported exact-literal reflexivity grammar and does not cover
general String proofs. The 39 remaining uncertified terms and other
unclassified candidates mean full proof-term coverage is incomplete.

The archived report matches the supplied CI artifact byte-for-byte. Its
SHA-256 is
`651df75082f3b1225cf0d7f38087eff4c675fd026c96da8318b9bd607be9f2f8`.

The durable report is
[`proof-term-coverage-53148007832.json`](../reports/proof-term-coverage-53148007832.json).

### Full-scope measurement 31

Run [53210143000](https://github.com/stockedge/lean4-isabelle/actions/runs/53210143000)
used translator commit `6ed81df6cfbe4e56bbcc007335cdf0eba6e0ef30` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 survey
shards completed. Isabelle replayed all 390 accepted strict proof terms and
checked 364 source-term certificates, a subset of those replays; 26 accepted
terms remain uncertified. Compared with measurement 30, it gained 71 accepted
proof-term keys and 84 source-term certificate keys, with no accepted keys lost
when matched by file, source line, and declaration name.

The added certificate cases cover `Eq.mpr` over proposition equality, exact
closed Nat addition normalization, Bool equality reflexivity, and typed let
conversion. These remain specific to the checked certificate fragment: closed
addition operands are required, Bool uses its own value semantics, and let
conversion checks the exact source binder and value. This does not extend the
checker to general arithmetic, proposition equality, Bool proofs, or arbitrary
let reduction.

`tests/elab/extract_lets.lean` has 39 accepted proof terms, all 39 with checked
source-term certificates, out of 51 candidates. Four files had resource-error
status. The report records 20,562 unclassified inventory candidates, 2,070
verified kernel-proof-hole rejections, 17 verified typed-non-proposition
rejections, and zero verified official-negative-fixture rejections. All shard
work completed; the only failed gate was completeness, because the survey does
not account for every candidate.

Focused strict runs
[53210129068](https://github.com/stockedge/lean4-isabelle/actions/runs/53210129068)
and
[53210136695](https://github.com/stockedge/lean4-isabelle/actions/runs/53210136695)
passed. The source exporter, pinned Lean declaration payloads, primitive
mapping, Bridge, and certificate checker remain in the trust boundary. These
measurements check only the supported proof-term fragment and do not establish
complete Lean proof-term coverage or general semantic preservation.

The archived report matches the supplied CI artifact byte-for-byte. Its
SHA-256 is
`FCE69E359EBF20A2458520CE8FB3B6A32000F6A243E1AD51A071E47E267626F2`.

The durable report is
[`proof-term-coverage-53210143000.json`](../reports/proof-term-coverage-53210143000.json).

Strict rejection diagnostics preserve marker counts separately from dependency
reference counts. A marker count counts each source-theory-backed rejection
marker occurrence; it is not a distinct-declaration count. A dependency
reference count counts each named axiom listed by those markers, so one marker
can contribute several references. The `axiomOrigins` summary reports the two
marker reasons separately and groups dependency references as `sorryAx`, the
known builtins `propext`, `Classical.choice`, and `Quot.sound`, other named
axioms (`custom`), or `unknown` when the marker has a missing/empty dependency
list or an invalid name. Each category retains per-name reference counts;
custom also includes generated axiom names emitted by tactics. These are
diagnostic groupings only and do not change rejection or acceptance decisions.

### Certificate replay gate audit

The full-coverage gate now requires each accepted proof to have a matching raw
source-term certificate and requires that exact certificate to occur in the
Isabelle-checked split theory. The report records checked proof terms and
checked source-term certificates per file, along with accepted replays that
have no source certificate. The gate fails if any of those counts differ,
including when a per-file report row or report file is missing.

Auditing the archived measurement 48 report found 390 accepted Isabelle
replays and 364 checked source-term certificates. The remaining 26 accepted
replays had no source certificate, spread across 21 files. This report is
therefore a measured incomplete result and must fail the coverage gate; the
new counters make those gaps explicit instead of allowing aggregate replay
counts to imply certificate coverage.

Strict survey replay batches use one generated `StrictProofCertificate` theory
in the `LeanCertSupport` parent session. A certificate-bearing checked part
imports that theory, while its per-file source theory remains stored and
hashed in the original form. Session evidence records the support theory hash
and its separate ROOT snapshot; report validation checks those bytes, then
reconstructs the certificate check from the pinned preamble and exact checked
part. The per-lemma certificate checker and `Thm_Deps.all_oracles` guard stay
inside the checked part.

### Full-scope measurement 32

Run [53243699913](https://github.com/stockedge/lean4-isabelle/actions/runs/53243699913)
used translator commit `67b7db20e2d0a619bc58d6e1babf798ad4c54291` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 full-scope
shards completed. Isabelle replayed 397 accepted proof terms and checked 379
source-term certificates, leaving 18 accepted replays without source
certificates. The run had four resource-error files and 20,555 unclassified
inventory candidates. Only the completeness gate failed; full proof-term
coverage remains incomplete.

Compared with measurement 31, all 364 previously checked source-term
certificates were preserved and 15 more were checked. Eight new replays were
accepted, while one prior uncertified replay was lost, for a net increase of
seven accepted replays. The lost replay was `tests/elab/openTermTactic.lean:19`:
the strict translator rejects its `x + 1` versus `Nat.succ x` proof shape.
The 18 remaining uncertified replays are explicitly recorded in the report.

The full survey now builds the common strict certificate theory once in the
`LeanCertSupport` parent session and has each certificate-bearing shard import
it. This amortizes the shared preamble build across the shard's per-file replay
sessions. The parent theory and its separate `ROOT` file are hash-bound in
session evidence; each source theory and split replay part retain their exact
per-file hashes, and each checked part retains its oracle guard. Identity
certificate steps continue to be checked against the exact supported `id`
term and its recorded dependency environment; the shared parent does not
broaden the certificate grammar or dependency allowlist.

Focused run
[53242965286](https://github.com/stockedge/lean4-isabelle/actions/runs/53242965286)
passed. Strict run
[53242971380](https://github.com/stockedge/lean4-isabelle/actions/runs/53242971380)
attempt 1 timed out in `isabelle build -o timeout=480 -D
build/strict-official-certificate-replay`; the separate term-certificate job
passed. Attempt 2 passed both jobs. The archived full-scope report matches the
supplied CI artifact byte-for-byte and has SHA-256
`EEFB33B1619D5CC8B902E69F426CB9E99693FB1E97AFCB381F2B57BFE3081A27`.

The durable report is
[`proof-term-coverage-53243699913.json`](../reports/proof-term-coverage-53243699913.json).

### Full-scope measurement 33

Run [53256479494](https://github.com/stockedge/lean4-isabelle/actions/runs/53256479494)
used translator commit `4f4f6e8d31ee9aa772619e423022f2240a907451` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shards
passed; only the completeness gate failed. Isabelle replayed 401 accepted
proof terms and checked 386 source-term certificates, leaving 15 accepted
replays uncertified. There are 20,551 unclassified inventory candidates, so
this remains incomplete proof-term coverage.

Compared with measurement 32, replay and certificate coverage both gained
four and seven respectively, with no losses by file, declaration name, or
source line. The gains include three Iff proofs, the restored checked replay
at `tests/elab/openTermTactic.lean:19`, `tests/elab/1113.lean:6`, and two
replays in `tests/elab/grind_eval_suggest.lean:37` and `:49`. Fifteen accepted
replays remain uncertified.

Focused run
[53255741398](https://github.com/stockedge/lean4-isabelle/actions/runs/53255741398)
passed. Strict run
[53256476080](https://github.com/stockedge/lean4-isabelle/actions/runs/53256476080)
attempt 1 timed out at the configured 480-second
`strict-proof-equality` build timeout. Attempt 2 reached the source-certificate
set assertion and failed because the fixture now produces exact certificates
for `strict_eq_congr_succ` and the previously replayed but uncertified typed
beta application `strict_reject_beta_application`. The updated test pins both
formula/proof payloads and dependency sets; other rejection cases remain in
the negative list.
The archived coverage report matches the supplied artifact byte-for-byte and
has SHA-256
`A9C0C415A8E121E51AA73BD692FC578996F616D796221BE6DE0EA37DF3A4DFCD`.

The durable report is
[`proof-term-coverage-53256479494.json`](../reports/proof-term-coverage-53256479494.json).

### Full-scope measurement 34

Run [53290476678](https://github.com/stockedge/lean4-isabelle/actions/runs/53290476678)
used translator commit `554f7a20a9d5cc52bbf9fafa9170ac15b7cad4fe` and pinned
upstream commit `6be762c4573d467cf3159beda61a8e74cc269a36`. All 20 shards
passed; only the completeness gate failed. Isabelle replayed 401 accepted
proof terms and checked 386 source-term certificates, leaving 15 accepted
replays uncertified. These counts and the identities of the 15 uncertified
replays are unchanged from measurement 33. There are 20,551 unclassified
inventory candidates.

The report records 50 official negative diagnostic mappings. None matched a
strict negative marker, so these mappings contribute zero proof credit and
zero coverage adjustment. The report has 401 accepted proof terms and 386
checked source-term certificates; the 15 accepted replays without a checked
source-term certificate remain explicit.

Focused run
[53290470752](https://github.com/stockedge/lean4-isabelle/actions/runs/53290470752)
passed. Strict run
[53290465162](https://github.com/stockedge/lean4-isabelle/actions/runs/53290465162)
failed its stale expected-set assertion for `strict_eq_mp_prop`. Follow-up
run [53292182013](https://github.com/stockedge/lean4-isabelle/actions/runs/53292182013)
started with the exact-set test update.

The archived report matches the supplied artifact byte-for-byte and has
SHA-256
`A4F494EE928B161AB8EA6E7F2656F42A95D681252307F5ECFE60C8AD9C214EA5`.

The durable report is
[`proof-term-coverage-53290476678.json`](../reports/proof-term-coverage-53290476678.json).
