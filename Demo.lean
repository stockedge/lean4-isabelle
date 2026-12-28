theorem swap (p q : Prop) : p ∧ q → q ∧ p := fun h => ⟨h.2,h.1⟩
theorem suc (n : Nat) : n.succ ≠ 0 := Nat.succ_ne_zero n
