# Pointwise complete-lattice lowering

The Bridge lowers pointwise `Lean.Order` complete-lattice operations over function and product carriers when their dictionaries are the standard Pi, product, and Prop instances. It handles operators that are applied to state arguments, such as `(P ⊓ Q) s`, by lowering the operator prefix, then applying each trailing state argument and beta-reducing the result.

The focused regression in [PointwiseLatticeRegression.lean](../PointwiseLatticeRegression.lean) covers overapplied `meet`, `join`, `iSup`, and `bot` expressions. It checks the operator arities seen in the fixture, verifies the rewritten definition keeps its type and matches the expected pointwise meaning, and proves each source definition equals its expected definition using `funext`, `propext`, and both implications.

## Current evidence

The focused run [52689889771](https://github.com/stockedge/lean4-isabelle/actions/runs/52689889771) verified 10 of 23 candidate declarations for `tests/elab/grindLatticeNorm.lean`; this includes `SurveyExample10`, `SurveyExample11`, `SurveyExample2`, and `SurveyExample4`, which had timed out in [52680971506](https://github.com/stockedge/lean4-isabelle/actions/runs/52680971506). Thirteen declarations remain unsupported: `SurveyExample3`, `SurveyExample12` through `SurveyExample17`, and `SurveyExample18` through `SurveyExample23`.

Run 52689889771 tested commit `f9cc710`; the later narrower proof-selector change in `9ff7b6d` has not yet been verified by CI. These counts describe the run, not the unverified follow-up. The run predates the focused-workflow step that compiles and runs `PointwiseLatticeRegression.lean`; that regression passed locally with Lean 4.37.1 at the pinned upstream commit.
