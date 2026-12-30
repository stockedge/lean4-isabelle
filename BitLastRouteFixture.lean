import Std

theorem bit_last_route (x w : Nat) (hbound : x < 2 ^ w) :
    ((x / 2 ^ (w - 1)) % 2 = 1) = (2 ^ (w - 1) ≤ x) := by
  cases w with
  | zero => simp_all
  | succ k =>
      have bound : x < 2 ^ (k + 1) := by simpa [Nat.pow_succ] using hbound
      have bit_iff : Nat.testBit x k = true ↔ 2 ^ k ≤ x := by
        constructor
        · exact Nat.ge_two_pow_of_testBit
        · intro lower
          apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt lower
          simpa [Nat.pow_succ] using bound
      have div_iff : (x / 2 ^ k % 2 = 1) ↔ Nat.testBit x k = true := by
        simp [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Nat.succ_sub_one]
      apply propext
      exact div_iff.trans bit_iff
