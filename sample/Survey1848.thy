theory Survey1848 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::nat. ((x0 + ((2::nat) + (10::nat))) = ((12::nat) + x0)))"
  apply (rule allI)
  apply (subst add.commute)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. ((x0 + ((2::nat) + (10::nat))) = ((12::nat) + x0)))"
  apply (rule allI)
  apply (subst add.commute)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. ((x0 + ((2::nat) + (10::nat))) = ((12::nat) + x0)))"
  apply (rule allI)
  apply (subst add.commute)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (((12::nat) = x0) \<longrightarrow> (((10::nat) + (2::nat)) = x0)))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (((12::nat) = x0) \<longrightarrow> (((10::nat) + (2::nat)) = x0)))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (((12::nat) = x0) \<longrightarrow> (((10::nat) + (2::nat)) = x0)))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
end
