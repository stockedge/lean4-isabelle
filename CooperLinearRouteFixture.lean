theorem cooper_linear_regression (x y : Int)
    (h₁ : 6 * x + 9 * y = 12)
    (h₂ : 4 * x - 2 * y ≥ 1)
    (h₃ : 5 * x + 10 * y ≤ 7)
    (h₄ : 0 ≤ x) (h₅ : x ≤ 4)
    (h₆ : 8 * x - 5 * y ≥ -3) : False := by
  lia
