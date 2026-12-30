theorem cooper_multiple_dvd_regression (x y : Int)
    (h₁ : 20 ≤ 2 * x + y)
    (h₂ : 3 * x + 2 * y ≤ 38)
    (h₃ : x ≠ 10)
    (h₄ : 5 ∣ x) (h₅ : 4 ∣ y)
    (h₆ : y ≥ 4) : False := by
  lia
