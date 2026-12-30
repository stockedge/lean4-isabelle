# Pointwise complete-lattice lowering

The Bridge lowers pointwise `Lean.Order` complete-lattice operations over function and product carriers when their dictionaries are the standard Pi, product, and Prop instances. It handles operators that are applied to state arguments, such as `(P ⊓ Q) s`, by lowering the operator prefix, then applying each trailing state argument and beta-reducing the result.

The focused regression in [PointwiseLatticeRegression.lean](../PointwiseLatticeRegression.lean) covers overapplied `meet`, `join`, `iSup`, and `bot` expressions. It checks the operator arities seen in the fixture, verifies the rewritten definition keeps its type and matches the expected pointwise meaning, and proves each source definition equals its expected definition using `funext`, `propext`, and both implications.

## Current evidence

The focused run [52691731826](https://github.com/stockedge/lean4-isabelle/actions/runs/52691731826) used the pinned upstream Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`. For `tests/elab/grindLatticeNorm.lean`, it verified 10 of 23 candidate declarations and rejected 13: `SurveyExample3`, `SurveyExample12` through `SurveyExample17`, and `SurveyExample18` through `SurveyExample23`. The run also compiled and ran `PointwiseLatticeRegression.lean` successfully. These counts record partial coverage; rejected declarations are not included in verified coverage.
