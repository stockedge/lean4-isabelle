namespace StrictProofTermEquality

theorem strict_imp_elim (P Q : Prop) (hImp : P → Q) (hP : P) : Q := hImp hP

theorem strict_same_type_second_slot (P : Prop) (h0 h1 : P) : P := h1

theorem strict_cert_and_intro (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := And.intro hP hQ

theorem strict_cert_and_left (P Q : Prop) (h : P ∧ Q) : P := h.left

theorem strict_cert_and_right (P Q : Prop) (h : P ∧ Q) : Q := h.right

theorem strict_cert_true_intro : True := True.intro

theorem strict_cert_false_elim (P : Prop) (h : False) : P := False.elim h

theorem strict_eq_symm (a b : Nat) (hab : a = b) : b = a := Eq.symm hab

theorem strict_eq_refl_local (a : Nat) : a = a := rfl

theorem strict_eq_trans (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc

theorem strict_eq_congr_succ (a b : Nat) (hab : a = b) : Nat.succ a = Nat.succ b :=
  congrArg Nat.succ hab

theorem strict_quoted_compound_binders (xs : List Nat) (f : Nat → Bool) : xs = xs := rfl

theorem strict_reject_defeq_premise (n : Nat) (h : n + 0 = n) : n = n := h

theorem strict_let_true_intro : (let x : Nat := 1; True) := True.intro

theorem strict_reject_beta_application (P : Prop) (h : P) : P := (fun x => x) h

theorem strict_reject_beta_congr (a b : Nat) (hab : a = b) : a = b :=
  congrArg (fun x => x) hab

theorem strict_reject_refl_nested_data (n : Nat) : n + 0 = n + 0 := rfl

theorem strict_reject_refl_definitional (n : Nat) : n + 0 = n := rfl

axiom strict_forbidden_equality (a b : Nat) : a = b

theorem strict_reject_axiom_symm (a b : Nat) : b = a :=
  Eq.symm (strict_forbidden_equality a b)

end StrictProofTermEquality
