import Std.Tactic.BVDecide

theorem modular_cancel_left (x y z : BitVec 16) : (z + x == y + z) = (x == y) := by
  bv_normalize

theorem modular_cancel_commuted (x y z : BitVec 16) : (z + x == z + y) = (x == y) := by
  bv_normalize

theorem modular_add_zero (x y : BitVec 16) : (x + y == x) = (y == 0) := by
  bv_normalize

theorem modular_unbounded_counterexample :
    ¬ ((((0 : Nat) + 0) % 2 = (0 + 2) % 2) = ((0 : Nat) = 2)) := by
  decide

theorem concrete_or : ((15#8) ||| (48#8)) = (63#8) := by
  bv_normalize

theorem concrete_and_shift : ((10#8 &&& 6#8) >>> 1) = (1#8) := by
  bv_normalize
