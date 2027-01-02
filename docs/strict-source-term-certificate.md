# Strict source-term certificates

Strict source-term certificates cover a small fragment of the opt-in strict
survey: proposition parameters, implication premises, fully applied local
implication hypotheses, conjunction introduction and projection, disjunction
introduction, `Iff.intro`, `True.intro`,
`False.elim`, and exact `id` wrappers around supported proofs. Lean exports the declaration's original
`type` and `value` representations alongside a structural formula and proof
term. An application records its exact premise formula and requires the source
argument to have that formula. The supported fragment rejects other
proposition syntax, data binders, proof constructors, and computed proof
applications. `False.elim` is accepted only when its contradiction proof is a
supported exact premise and its target matches the source conclusion. Logical
constants and constructors are matched with exact universe arguments; the
`False.elim` universe must be zero for a proposition-valued target.
The `id` form must have universe zero and its argument must be a local proof
reference or another recursively supported certificate proof whose type matches
the exact `id` type argument. The exporter includes the full `id` declaration
in dependency evidence; both Lean and the independent JavaScript validator
check its exact polymorphic identity type and body. Nested `id` wrappers are
checked recursively, so they cannot hide unsupported proof terms.

The exact Nat equality fragment accepts only `Eq.refl` at the Nat carrier with
the canonical equality universe. Its endpoint is checked structurally against
both source equality endpoints. Nat data terms are limited to typed source Nat
binders, closed Nat literals, `Nat.zero`, `Nat.succ` of another supported term,
and the exact canonical `OfNat.ofNat` application with `instOfNatNat`. Computed
terms such as `n + 0`, aliases, and merely definitionally equal endpoints do
not receive a certificate. The Isabelle checker represents Nat variables by
typed Nat valuation slots and proves only syntactic reflexivity.
The `rfl` and `trivial` constants are supported only through an explicit
dependency table. For each used constant, the exporter records its full raw
declaration type, body, universe parameters, declaration kind, and exact name.
The independent JavaScript validator checks each entry against a closed AST
shape: `rfl` must be the pinned polymorphic definition with body exactly
`Eq.refl`, and `trivial` must have type `True` and body `True.intro`. The
certificate marker must contain exactly the dependency entries used by its
proof, with no duplicate, missing, or unused entries. This does not allow
arbitrary aliases to be normalized into certificate constructors.

`Or.inl` and `Or.inr` certificates record both exact proposition endpoints
and recursively certify the selected side. `Iff.intro` certificates preserve
both directions in source order; the HOL certificate encodes them as a
conjunction of implications. The checked source theorem retains its original
iff proposition.

For a supported declaration, the generated Isabelle theory contains a closed
checker theorem for the exported certificate. The source lemma then follows
from the checker soundness theorem. The final conversion unfolds only the
checker-derived truth fact and closes the translated source goal by that exact
fact. The generated Isabelle guard checks oracle dependencies for both the
source lemma and its checker theorem.

The `SOURCE_TERM_CERTIFICATE_ACCEPT` comment is separate from the existing
`PROOF_TERM_ACCEPT` comment. It records the source name and line, source lemma
name, checker lemma name, canonical recursive JSON for the untouched Lean type
and value expressions, and certificate formula and proof terms. The raw JSON
preserves expression constructors, binder names and kinds, universe levels,
application nodes, literals, and de Bruijn indices. The `dependency-env-raw-json`
field carries the exact raw AST evidence for the used constant declarations. A
comment alone is not verification evidence: the
report must bind it to the pinned source file and generated lemma, and require
a completed Isabelle session with the oracle guard. Certificate counts are a
subset of strict proof-term acceptances; ordinary strict proof-term replays
remain a separate count.

The certificate checker establishes the exported implication/conjunction proof term. The
Lean-to-certificate exporter and the source-line mapping remain part of the
trusted bridge. The marker fields make that binding auditable; they do not by
themselves establish source provenance or an Isabelle result.

The focused Nat symmetry runner selects `tests/elab/qed_macro.lean:46` and
`tests/elab/symm.lean:10` from the pinned upstream checkout. It checks their
original generated proof terms, exact `Eq.symm` and `id` dependency
declarations, and replays both certificate theorems in one clean Isabelle
session.

The focused official-source runner selects `tests/elab/1037.lean:19`,
`tests/elab/impLambdaTac.lean:1`, and `tests/elab/solve_by_elim.lean:124` from
the pinned upstream checkout. It rewrites all examples in each file using the
survey naming rule, binds each accepted marker back to its original source
line, independently reconstructs the certificate formula and proof from the
canonical raw Expr JSON, and requires one clean Isabelle session for the three
generated theories. Its JSON report counts certificate checks as a subset of
strict proof-term acceptances. It is a focused regression check and does not
claim full-inventory coverage.

The official-source replay was run in CI as
[53052557126](https://github.com/stockedge/lean4-isabelle/actions/runs/53052557126),
using translator commit `213837ae7e72c1e4b274631fa65508eb42a79018` and pinned
Lean source commit `6be762c4573d467cf3159beda61a8e74cc269a36`. It checked the
three selected declarations listed above: all three exact proof terms were
accepted and replayed by Isabelle, and all three source-term certificates were
checked in the same clean Isabelle session with `quick_and_dirty=false`. The
certificate count is a subset of those three strict proof-term acceptances.
This focused result does not imply full-inventory coverage. The durable report
is [`strict-official-certificate-replay-53052557126.json`](../reports/strict-official-certificate-replay-53052557126.json),
SHA-256 `7d6ffab36854bc41c7a4b9b5732e6f0f0fe037edca8f6e2ef5fd49ea87859d42`.
