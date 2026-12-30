theorem proofsteps_ccontr_assumption (h : False) : True :=
  Classical.byContradiction (fun _ => h)

theorem proofsteps_ccontr_apply : True :=
  Classical.byContradiction (fun hn : ¬ True => hn True.intro)

theorem proofsteps_ccontr_parametric (P : Prop) (h : P) : P :=
  Classical.byContradiction (fun hn : ¬ P => hn h)

theorem proofsteps_true_intro : True := True.intro
