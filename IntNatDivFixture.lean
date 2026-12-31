import Std.Tactic

theorem int_div_nat (a b : Nat) :
    (↑(a / b) : Int) = (a : Int) / (b : Int) := by
  simp only [Int.natCast_ediv]

theorem int_div_nat_zero (a : Nat) :
    (↑(a / 0) : Int) = (a : Int) / (0 : Int) := by
  simp
