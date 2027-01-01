# Strict source-term certificates

Strict source-term certificates cover a small fragment of the opt-in strict
survey: proposition parameters, implication premises, fully applied local
implication hypotheses, conjunction introduction and projection, `True.intro`,
`False.elim`, and exact references to local premises. Lean exports the declaration's original
`type` and `value` representations alongside a structural formula and proof
term. An application records its exact premise formula and requires the source
argument to have that formula. The supported fragment rejects other
proposition syntax, data binders, proof constructors, and computed proof
applications. `False.elim` is accepted only when its contradiction proof is a
supported exact premise and its target matches the source conclusion. Logical
constants and constructors are matched with exact universe arguments; the
`False.elim` universe must be zero for a proposition-valued target.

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

The certificate checker establishes the exported implication/conjunction proof term. The
Lean-to-certificate exporter and the source-line mapping remain part of the
trusted bridge. The marker fields make that binding auditable; they do not by
themselves establish source provenance or an Isabelle result.
