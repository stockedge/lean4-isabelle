# Pointwise complete-lattice lowering

The Bridge lowers pointwise `Lean.Order` complete-lattice operations over function and product carriers when their dictionaries are the standard Pi, product, and Prop instances. It handles operators that are applied to state arguments, such as `(P ⊓ Q) s`, by lowering the operator prefix, then applying each trailing state argument and beta-reducing the result.

The focused regression in [PointwiseLatticeRegression.lean](../PointwiseLatticeRegression.lean) covers overapplied `meet`, `join`, `iSup`, and `bot` expressions. It checks the operator arities seen in the fixture, verifies the rewritten definition keeps its type and matches the expected pointwise meaning, and proves each source definition equals its expected definition using `funext`, `propext`, and both implications.

## Current evidence

The focused run [52680971506](https://github.com/stockedge/lean4-isabelle/actions/runs/52680971506) used the pinned upstream Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`. For `tests/elab/grindLatticeNorm.lean`, it verified 6 of 23 candidate declarations. Four translated declarations remained unconfirmed because their Isabelle sessions timed out: `SurveyExample10`, `SurveyExample11`, `SurveyExample2`, and `SurveyExample4`. Thirteen declarations remain unsupported: `SurveyExample3`, `SurveyExample12` through `SurveyExample17`, and `SurveyExample18` through `SurveyExample23`.

The run therefore records partial coverage. The verified count does not include the four timeout cases or the thirteen rejected declarations. The run predates the focused-workflow step that compiles and runs `PointwiseLatticeRegression.lean`; that regression passed locally with Lean 4.37.1 at the pinned upstream commit.
