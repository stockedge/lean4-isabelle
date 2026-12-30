theorem cooper_dvd_regression (x y z : Int)
    (h₁ : 6 * x + 10 * y + 15 * z = 7)
    (h₂ : 2 ∣ x + y + z + 1)
    (h₃ : 0 ≤ x) (h₄ : x ≤ 10)
    (h₅ : 0 ≤ y) (h₆ : y ≤ 10)
    (h₇ : 0 ≤ z) (h₈ : z ≤ 10) : False := by
  lia

theorem cooper_linear_regression (x y : Int)
    (h₁ : 6 * x + 9 * y = 12)
    (h₂ : 4 * x - 2 * y ≥ 1)
    (h₃ : 5 * x + 10 * y ≤ 7)
    (h₄ : 0 ≤ x) (h₅ : x ≤ 4)
    (h₆ : 8 * x - 5 * y ≥ -3) : False := by
  lia
