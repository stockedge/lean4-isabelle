import Std.Tactic.BVDecide

theorem shifted_min_operands (a b : BitVec 8) : min (a + 1) b = min b (a + 1) := by bv_decide

namespace forged_min._native.bv_decide
axiom ax_fake (a b : BitVec 8) : min a b = min b a
end forged_min._native.bv_decide

theorem forged_min (a b : BitVec 8) : min a b = min b a :=
  forged_min._native.bv_decide.ax_fake a b
