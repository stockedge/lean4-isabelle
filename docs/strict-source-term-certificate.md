# Strict source-term certificates

Strict source-term certificates cover a small fragment of the opt-in strict
survey: proposition parameters, implication premises, and proof terms that are
exact references to those premises. Lean exports the declaration's original
`type` and `value` representations alongside a structural formula and proof
term. The supported fragment rejects other proposition syntax, data binders,
proof constructors, and computed proof applications.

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
application nodes, literals, and de Bruijn indices. A comment alone is not verification evidence: the
report must bind it to the pinned source file and generated lemma, and require
a completed Isabelle session with the oracle guard. Certificate counts are a
subset of strict proof-term acceptances; ordinary strict proof-term replays
remain a separate count.

The certificate checker establishes the exported implication proof term. The
Lean-to-certificate exporter and the source-line mapping remain part of the
trusted bridge. The marker fields make that binding auditable; they do not by
themselves establish source provenance or an Isabelle result.

The focused official-source runner selects `tests/elab/1037.lean:19`,
`tests/elab/impLambdaTac.lean:1`, and `tests/elab/solve_by_elim.lean:124` from
the pinned upstream checkout. It rewrites all examples in each file using the
survey naming rule, binds each accepted marker back to its original source
line, independently reconstructs the certificate formula and proof from the
canonical raw Expr JSON, and requires one clean Isabelle session for the three
generated theories. Its JSON report counts certificate checks as a subset of
strict proof-term acceptances. It is a focused regression check and does not
claim full-inventory coverage.
