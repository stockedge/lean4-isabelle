theorem cooper_dvd_regression (x y z : Int)
    (h₁ : 6 * x + 10 * y + 15 * z = 7)
    (h₂ : 2 ∣ x + y + z + 1)
    (h₃ : 0 ≤ x) (h₄ : x ≤ 10)
    (h₅ : 0 ≤ y) (h₆ : y ≤ 10)
    (h₇ : 0 ≤ z) (h₈ : z ≤ 10) : False := by
  lia
