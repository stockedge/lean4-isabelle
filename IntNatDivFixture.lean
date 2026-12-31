import Std.Tactic

theorem int_div_nat (a b : Nat) :
    (↑(a / b) : Int) = (a : Int) / (b : Int) := by
  simp only [Int.natCast_ediv]

theorem int_div_nat_zero (a : Nat) :
    (↑(a / 0) : Int) = (a : Int) / (0 : Int) := by
  simp

theorem int_mod_add (a b m : Nat) :
    (↑((a + b) % m) : Int) = ((a : Int) + (b : Int)) % (m : Int) := by
  simp only [Int.natCast_emod, Int.natCast_add]

theorem int_mod_mul (a b m : Nat) :
    (↑((a * b) % m) : Int) = ((a : Int) * (b : Int)) % (m : Int) := by
  simp only [Int.natCast_emod, Int.natCast_mul]

theorem int_mod_neg (a m : Nat) (ha : a ≤ m) :
    (↑((m - a) % m) : Int) = (-(a : Int)) % (m : Int) := by
  simp only [Int.natCast_emod, Int.ofNat_sub ha]
  have h : ((m : Int) + -(a : Int)) % (m : Int) = (0 + -(a : Int)) % (m : Int) :=
    Int.add_emod_eq_add_emod_right (-(a : Int)) (by simp)
  simpa [Int.sub_eq_add_neg] using h

theorem int_mod_wrapped_sub (a b m : Nat) (hb : b < m) :
    (↑((a + m - b) % m) : Int) = ((a : Int) - (b : Int)) % (m : Int) := by
  have hle : b ≤ a + m := by omega
  simp only [Int.natCast_emod, Int.natCast_add, Int.ofNat_sub hle]
  have rearrange : (a : Int) + (m : Int) - (b : Int) = (m : Int) + ((a : Int) - (b : Int)) := by omega
  rw [rearrange]
  have h : ((m : Int) + ((a : Int) - (b : Int))) % (m : Int) = (0 + ((a : Int) - (b : Int))) % (m : Int) :=
    Int.add_emod_eq_add_emod_right ((a : Int) - (b : Int)) (by simp)
  simpa using h

theorem int_mod_wrapped_sub_power :
    (↑((((2 : Nat) ^ 8 % ((2 : Nat) ^ 16)) + (2 : Nat) ^ 16 - (1 : Nat) % ((2 : Nat) ^ 16)) % ((2 : Nat) ^ 16)) : Int) =
      (2 : Int) ^ 8 - 1 := by
  decide
