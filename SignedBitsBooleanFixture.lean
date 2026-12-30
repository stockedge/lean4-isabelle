theorem bit_and_at_regression (x y i : Nat) (hx : x = 5) (hy : y = 3) (hi : i = 1) :
    (((x &&& y) / 2^i) % 2 = 1) ↔
      (((x / 2^i) % 2 = 1) ∧ ((y / 2^i) % 2 = 1)) := by
  subst x
  subst y
  subst i
  decide

theorem bit_or_at_regression (x y i : Nat) (hx : x = 5) (hy : y = 3) (hi : i = 1) :
    (((x ||| y) / 2^i) % 2 = 1) ↔
      (((x / 2^i) % 2 = 1) ∨ ((y / 2^i) % 2 = 1)) := by
  subst x
  subst y
  subst i
  decide
