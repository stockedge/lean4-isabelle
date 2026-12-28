theorem swap (p q : Prop) : p ∧ q → q ∧ p := fun h => ⟨h.2,h.1⟩
theorem suc (n : Nat) : n.succ ≠ 0 := Nat.succ_ne_zero n
theorem add (x y : Nat) : x + y = y + x := Nat.add_comm x y
theorem lt (x y : Nat) : x < y → x ≤ y := Nat.le_of_lt
theorem mul (x y : Nat) : x * y - 0 = y * x := by simp [Nat.mul_comm]
theorem mx (x : Nat) : max x x = x := by simp
theorem neg (x : Int) : (-x) % 3 ≥ 0 := by omega
theorem f1 (n : Nat) (a b : Fin n) : (a % b).val = a.val % b.val := by grind
theorem f2 (n : Nat) (a b : Fin n) : (a * b).val = (a.val * b.val) % n := by grind
theorem f3 (n : Nat) (a b : Fin n) : a ≤ b ↔ a.val ≤ b.val := by grind
theorem f4 (n : Nat) (a b : Fin n) : a < b ↔ a.val < b.val := by grind
theorem f5 (n : Nat) (a b : Fin n) : (a + b).val = (a.val + b.val) % n := by grind
theorem z_witness (f : Nat → Nat) (a : Nat) : ∃ b : Nat, b = f a := ⟨_,rfl⟩
theorem z_pred (P : Nat → Prop) (n : Nat) : P n → ∃ x, P x := fun h => ⟨n,h⟩
theorem z_higher (P : Nat → Prop) : (∀ x, P x) → P 0 := fun h => h 0
theorem z_left (p q : Prop) : p → p ∨ q := Or.inl
theorem z_swapOr (p q : Prop) : p ∨ q → q ∨ p := Or.symm
theorem z_idnat : (fun a : Nat => a) = (fun b => b) := rfl
