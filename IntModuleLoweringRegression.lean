module

open Lean.Grind

theorem intmodule_sub_eq_add_neg [IntModule α] (x y : α) : x - y = x + -y := by
  grind

theorem intmodule_nat_one [IntModule α] (x : α) : (1 : Nat) • x = x := by
  rw [← Lean.Grind.IntModule.zsmul_natCast_eq_nsmul (n := 1) (a := x)]
  exact Lean.Grind.IntModule.one_zsmul x

theorem intmodule_int_one [IntModule α] (x : α) : (1 : Int) • x = x := by
  exact Lean.Grind.IntModule.one_zsmul x

-- This remains valid in groups with torsion: no cancellation hypothesis is present.
theorem intmodule_torsion_compatible [IntModule α] (x : α)
    (h : (2 : Nat) • x = 0) : (2 : Nat) • x = 0 := by
  exact h

theorem intmodule_no_nat_zero_divisors [IntModule α] [NoNatZeroDivisors α] (x y : α)
    (h : (2 : Nat) • x = (2 : Nat) • y) : x = y := by
  grind
