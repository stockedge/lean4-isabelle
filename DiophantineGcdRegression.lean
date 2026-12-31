module

open Lean.Grind

theorem gcd_linear_contradiction (x y : Int) :
    4 * x + 6 * y = 9 → 5 * x - 2 * y = 1 → False := by
  grind

theorem gcd_linear_satisfiable : (4 : Int) * 1 + 6 * 1 = 10 := by
  decide
