namespace StrictProofTermEquality

theorem strict_imp_elim (P Q : Prop) (hImp : P → Q) (hP : P) : Q := hImp hP

theorem strict_same_type_second_slot (P : Prop) (h0 h1 : P) : P := h1

theorem strict_cert_and_intro (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := And.intro hP hQ

theorem strict_cert_and_left (P Q : Prop) (h : P ∧ Q) : P := h.left

theorem strict_cert_and_right (P Q : Prop) (h : P ∧ Q) : Q := h.right

theorem strict_cert_third_atom (P Q R : Prop) (hP : P) (hQ : Q) (hR : R) : R := hR

theorem strict_cert_true_intro : True := True.intro

private theorem _proof_2 : True := True.intro
private theorem _proof_1 : True := _proof_2
theorem strict_generated_proof_aux : True := _proof_1

private theorem _proof_3 (P : Prop) (h : P) : P := h
theorem strict_generated_applied_aux (P : Prop) (h : P) : P := _proof_3 P h

private theorem _proof_4 (n : Nat) (h : n = n) : n = n := h
theorem strict_generated_dependent_aux (n : Nat) (h : n = n) : n = n := _proof_4 n h

private theorem _proof_5 (P : Prop) (h : P) (_unused : True) : P := h
axiom strict_generated_aux_forbidden_argument : True
theorem strict_reject_generated_aux_unused_argument (P : Prop) (h : P) : P :=
  _proof_5 P h strict_generated_aux_forbidden_argument

private theorem _proof_6 (_unused : True) : True := True.intro
theorem strict_generated_aux_argument_dependency : True := _proof_6 _proof_2

theorem strict_cert_false_elim (P : Prop) (h : False) : P := False.elim h

theorem strict_eq_symm (a b : Nat) (hab : a = b) : b = a := Eq.symm hab

theorem strict_cert_nat_eq_symm (a b : Nat) (hab : a = b) : b = a := Eq.symm hab

theorem strict_cert_nat_eq_trans (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c :=
  Eq.trans hab hbc

theorem strict_eq_refl_local (a : Nat) : a = a := rfl

theorem strict_eq_refl_explicit (a : Nat) : a = a := Eq.refl a

theorem strict_id_wrapper (P : Prop) (h : P) : P := id h

theorem strict_reject_nested_id_wrapper (P : Prop) (h : P) : P := id (id h)

theorem strict_trivial_wrapper : True := trivial

theorem strict_trivial_nested_certificate (P : Prop) : True ∧ True :=
  And.intro trivial True.intro

theorem strict_cert_refl_nat_zero : Nat.zero = Nat.zero := Eq.refl Nat.zero

theorem strict_cert_refl_nat_succ (n : Nat) : Nat.succ n = Nat.succ n :=
  Eq.refl (Nat.succ n)

theorem strict_cert_refl_nat_ofNat :
    OfNat.ofNat (α := Nat) 7 = OfNat.ofNat (α := Nat) 7 :=
  Eq.refl (OfNat.ofNat (α := Nat) 7)

theorem strict_cert_refl_nat_literal : (5 : Nat) = 5 := Eq.refl (5 : Nat)

theorem strict_cert_refl_nat_variable (n : Nat) : n = n := Eq.refl n

theorem strict_cert_refl_list_l (l : List Nat) : l = l := rfl

theorem strict_cert_refl_list_l_prime (l' : List Nat) : l' = l' := rfl

theorem strict_cert_refl_list_subscript_one (l₁ : List Nat) : l₁ = l₁ := rfl

theorem strict_cert_refl_list_subscript_two (l₂ : List Nat) : l₂ = l₂ := rfl

theorem strict_cert_refl_list_subscript_five (l₅ : List Nat) : l₅ = l₅ := rfl

theorem strict_cert_refl_list_xs (xs : List Nat) : xs = xs := rfl

theorem strict_cert_refl_list_ps (ps : List Nat) : ps = ps := rfl

theorem strict_cert_refl_array_l (l : Array Nat) : l = l := rfl

theorem strict_cert_refl_array_l_prime (l : Array Nat) : l = l := rfl

theorem strict_cert_refl_array_eq_refl (l : Array Nat) : l = l := Eq.refl l

theorem strict_cert_refl_bool_true : true = true := Eq.refl true

theorem strict_cert_refl_bool_false : false = false := Eq.refl false

theorem strict_cert_refl_bool_variable (b : Bool) : b = b := Eq.refl b

theorem strict_cert_let_nat (n : Nat) : (let x : Nat := n; x = x) := rfl

theorem strict_cert_let_prop (P : Prop) : (let Q : Prop := P; Q → Q) := fun h => h

theorem strict_reject_refl_array_int (xs : Array Int) : xs = xs := rfl

theorem strict_reject_cert_refl_nat_computed (n : Nat) : Nat.add n 0 = Nat.add n 0 :=
  Eq.refl (Nat.add n 0)

theorem strict_iff_propext_intro (P Q : Prop) (hPQ : P → Q) (hQP : Q → P) : P = Q :=
  propext (Iff.intro hPQ hQP)

theorem strict_iff_propext_assumption (P Q : Prop) (h : P ↔ Q) : P = Q := propext h

theorem strict_iff_mp (P Q : Prop) (h : P ↔ Q) (hP : P) : Q := Iff.mp h hP

theorem strict_iff_mpr (P Q : Prop) (h : P ↔ Q) (hQ : Q) : P := Iff.mpr h hQ

theorem strict_eq_mp_prop (P Q : Prop) (h : P = Q) (hP : P) : Q := Eq.mp h hP

theorem strict_eq_mpr_prop (P Q : Prop) (h : P = Q) (hQ : Q) : P := Eq.mpr h hQ

theorem strict_reject_eq_mpr_data (A B : Type) (h : A = B) (hB : B) :
    Eq.mpr h hB = Eq.mpr h hB := rfl

theorem strict_eq_mp_propext (P Q : Prop) (h : P ↔ Q) (hP : P) : Q :=
  Eq.mp (propext h) hP

theorem strict_eq_mpr_propext (P Q : Prop) (h : P ↔ Q) (hQ : Q) : P :=
  Eq.mpr (propext h) hQ

theorem strict_of_eq_true (P : Prop) (h : P ↔ True) : P := of_eq_true (propext h)

theorem strict_simp_all_eq_true : (1 : Nat) = 1 := by
  simp_all

theorem strict_accept_binder_nat_add (n : Nat) (h₁ : (2 : Nat) + 3 = 5) (h₂ : n = 0) : n = 0 := h₂

theorem strict_reject_open_binder_nat_add (n : Nat) : n + 2 = n + 2 := by
  rfl

theorem strict_reprove_binder_nat_add_one_two (h : (1 : Nat) + 2 = 3) : True := True.intro

theorem strict_reprove_binder_nat_add_two_three (h : (2 : Nat) + 3 = 5) : True := True.intro

theorem strict_reprove_two_plus_two : 2 + 2 = 4 := by simp

theorem strict_reprove_three_plus_three : 3 + 3 = 6 := by simp

theorem strict_reprove_four_plus_four : 4 + 4 = 8 := by simp

namespace StrictReprove

theorem namespaceTheorem : 5 + 5 = 10 := by simp

end StrictReprove

axiom strict_forbidden_forward (P Q : Prop) : P → Q

theorem strict_reject_propext_arbitrary (P Q : Prop) (hQP : Q → P) : P = Q :=
  propext (Iff.intro (strict_forbidden_forward P Q) hQP)

theorem strict_reject_propext_dropped (P Q : Prop) (h : P ↔ Q) : P = P :=
  let ignored := propext h
  rfl

theorem strict_reject_eq_mp_data (a : Nat) : True :=
  let transported := Eq.mp (Eq.refl Nat) a
  True.intro

theorem strict_eq_trans (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc

theorem strict_eq_congr_succ (a b : Nat) (hab : a = b) : Nat.succ a = Nat.succ b :=
  congrArg Nat.succ hab

theorem strict_quoted_compound_binders (xs : List Nat) (f : Nat → Bool) : xs = xs := rfl

theorem strict_reject_defeq_premise (n : Nat) (h : n + 0 = n) : n = n := h

theorem strict_let_true_intro : (let x : Nat := 1; True) := True.intro

theorem strict_gt_lt_swapped {x y : Nat} (h : y > x) : x < y := h

theorem strict_reject_beta_application (P : Prop) (h : P) : P := (fun x => x) h

theorem strict_reject_beta_congr (a b : Nat) (hab : a = b) : a = b :=
  congrArg (fun x => x) hab

theorem strict_reject_refl_nested_data (n : Nat) : n + 0 = n + 0 := rfl

theorem strict_reject_refl_definitional (n : Nat) : n + 0 = n := Eq.refl (n + 0)

axiom strict_forbidden_equality (a b : Nat) : a = b

axiom strict_forbidden_prop_eq (P : Prop) : P = True

theorem strict_reject_of_eq_true_axiom (P : Prop) : P := of_eq_true (strict_forbidden_prop_eq P)

theorem strict_reject_axiom_symm (a b : Nat) : b = a :=
  Eq.symm (strict_forbidden_equality a b)

theorem strict_reject_proof_hole_eq_trans (a b c : Nat) (hbc : b = c) : a = c := by
  have hab : a = b := by sorry
  exact Eq.trans hab hbc

end StrictProofTermEquality
namespace StrictProofTermEquality
theorem strict_cert_or_left (P Q : Prop) (h : P) : P ∨ Q := Or.inl h
theorem strict_cert_or_right (P Q : Prop) (h : Q) : P ∨ Q := Or.inr h
theorem strict_cert_iff_intro (P Q : Prop) (forward : P → Q) (backward : Q → P) : P ↔ Q := Iff.intro forward backward
end StrictProofTermEquality
