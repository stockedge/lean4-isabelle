# Minimal Lean source-term certificate

This standalone prototype extracts two checked Lean theorem declarations from
their `ConstantInfo.type` and `ConstantInfo.value`, lowers the supported
implication and local-assumption fragment to de Bruijn certificates, and asks
Isabelle/HOL to check those certificates in an independent object language.

The supported source fragment has proposition parameters of type `Prop`,
propositional implication binders, and a proof body that is an exact local
assumption reference. Other proof syntax, global proposition constants,
applications, extra lambdas, unbound de Bruijn indices, and mismatched
statement/proof binder domains are rejected by the Lean exporter. Atom slots
use unique numeric IDs; Lean identifiers are preserved as provenance metadata
and cannot make shadowed names alias.

`TermCertificateFixture.lean` extracts the actual declarations
`source_identity` and `source_second`. For the latter the exported body is
`Lam (Lam (Hyp 0))`, corresponding to the exact `hQ` slot. The runner adds
source provenance: the current Git commit, source path and line, a normalized
LF source SHA-256, structural serialization digests for the raw Lean type and proof
expressions, an inventory-row digest, and a certificate payload digest. It
checks the declaration name and line against the source text before emitting
the Isabelle theory.

The standalone theory defines `formula = Atom nat | Imp formula formula`,
`proof_term = Hyp nat | Lam proof_term`, an executable `check`, and generic
typing and semantic soundness results. Generated Isabelle statements compute
only the Boolean checker with kernel simplification of `check.simps`; the user
statement is not submitted to an Isabelle tactic for reproof. The generated
theory checks that changing the selected `hQ` reference from `Hyp 0` to
`Hyp 1` fails the checker. It also checks `Thm_Deps.all_oracles` for the
checker soundness, certificate, semantic, and negative theorems.

The runner verifies the checked-out fixture against `git show HEAD:` after
normalizing CRLF to LF. It removes old certificate JSON before extraction and
fails if Lean does not recreate both outputs. The bound manifest is generated
at runtime and is not committed; it binds this local fixture to its committed
source and the Lean expressions used by the exporter. It is an integrity
record, not a signature from a remote authority. The prototype does not claim coverage for declarations
outside the stated fragment and does not alter any survey or coverage gate.

Run the Lean and provenance regressions with:

```sh
lean TermCertificateFixture.lean
node --test term-certificate.test.mjs
```

Run the end-to-end Lean extraction and Isabelle session with:

```sh
node term-certificate-e2e.mjs
```
