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

The fixture covers two declarations with the same proposition and different
selected assumption slots, a supported introduction proof, an unrelated
axiom, an axiom used by a proof, an unused fake proof passed through an
application, an unsupported classical proof, a generic proof form, and a proof
hole. It also exercises a deliberately invalid Lean expression through the
helper. Unsupported terms must be rejected rather than routed through the
legacy generic proof fallback. These checks are regression coverage for this
finite fixture, not a completeness claim for Lean proofs.

## Official full-scope measurement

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
