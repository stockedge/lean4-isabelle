import Std.Tactic.BVDecide

open BitVec
namespace BitVec'

@[bitvec_to_nat] theorem getLsbD_last (x : BitVec w) :
    x.getLsbD (w - 1) = decide (2 ^ (w - 1) ≤ x.toNat) := by
  rcases w with rfl | w
  · grind
  · simp only [getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rcases (Nat.lt_or_ge (BitVec.toNat x) (2 ^ w)) with h | h
    · grind [Nat.div_eq_of_lt]
    · simp only [h]
      rw [Nat.div_eq_sub_div (Nat.two_pow_pos w) h, Nat.div_eq_of_lt]
      · grind
      · omega

theorem getLsbD_eq_getMsbD (x : BitVec w) (i : Nat) :
    x.getLsbD i = (decide (i < w) && x.getMsbD (w - 1 - i)) := by grind

end BitVec'
