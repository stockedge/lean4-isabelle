theorem swap (p q : Prop) : p ∧ q → q ∧ p := fun h => ⟨h.2,h.1⟩
theorem suc (n : Nat) : n.succ ≠ 0 := Nat.succ_ne_zero n
theorem add (x y : Nat) : x + y = y + x := Nat.add_comm x y
theorem lt (x y : Nat) : x < y → x ≤ y := Nat.le_of_lt
theorem mul (x y : Nat) : x * y - 0 = y * x := by simp [Nat.mul_comm]
theorem mx (x : Nat) : max x x = x := by simp
