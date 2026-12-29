theorem rule00 (x : Nat) : x ≤ x := Nat.le_refl x
theorem rule01 (x y z : Nat) : x+y+z = x+(y+z) := Nat.add_assoc x y z
theorem rule02 (x y z : Nat) : x*y*z = x*(y*z) := Nat.mul_assoc x y z
theorem rule03 (x y z : Nat) (h : x ≤ y) (k : y ≤ z) : x ≤ z := Nat.le_trans h k
theorem rule04 (x y z : Nat) (h : x < y) (k : y < z) : x < z := Nat.lt_trans h k
theorem rule05 (x y z : Nat) (h : x < y) (k : y ≤ z) : x < z := Nat.lt_of_lt_of_le h k
theorem rule06 (x y z : Nat) (h : x ≤ y) (k : y < z) : x < z := Nat.lt_of_le_of_lt h k
theorem rule07 (x y : Nat) (h : x ≤ y) (k : y ≤ x) : x = y := Nat.le_antisymm h k
theorem rule08 (p q : Prop) (h : p ↔ q) (k : p) : q := Iff.mp h k
theorem rule09 (p q : Prop) (h : p ↔ q) (k : q) : p := Iff.mpr h k
theorem rule10 (a b c d : Nat) (h : a ≤ b) (k : b < c) (l : c ≤ d) : a < d := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h k) l
theorem rule11 (p : Prop) : p ↔ p := Iff.rfl
theorem rule12 (p q : Prop) (h : p ↔ q) : q ↔ p := Iff.symm h
theorem rule13 (p q r : Prop) (h : p ↔ q) (k : q ↔ r) : p ↔ r := Iff.trans h k
theorem rule14 (p q : Prop) (h : p = q) (hp : p) : q := Eq.mp h hp
theorem rule15 (p q : Prop) (h : p = q) (hq : q) : p := Eq.mpr h hq
theorem rule16 (p q r : Prop) (h : p ↔ q) (k : q ↔ r) (hp : p) : r :=
  Eq.mp (propext (Iff.trans h k)) hp
theorem rule17 (p q r : Prop) (h : p ∧ (q ∧ r)) : q := And.left (And.right h)
theorem rule18 (p q r : Prop) (h : (p ∧ q) ∧ r) : q := And.right (And.left h)
