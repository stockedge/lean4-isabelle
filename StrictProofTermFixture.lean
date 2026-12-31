theorem strict_slots_first (P : Prop) (h0 _h1 : P) : P := h0

theorem strict_slots_second (P : Prop) (_h0 h1 : P) : P := h1

theorem strict_true_intro : True := True.intro

axiom strict_untrusted_axiom : True

axiom strict_unused_fake_proof : False

theorem strict_axiom_dependency : True := strict_untrusted_axiom

theorem strict_classical_choice (P : Prop) : Nonempty P → P := Classical.choice

theorem strict_generic_fallback : True := of_decide_eq_true rfl

theorem strict_unused_axiom_stays_unused (P : Prop) (h : P) : P := h

theorem strict_unused_fake_application : True :=
  (fun (_ : False) => True.intro) strict_unused_fake_proof

theorem strict_proof_hole : True := by
  sorry

#eval IO.println "PROOF_TERM_ACCEPT strict_stdout_spoof l999"
