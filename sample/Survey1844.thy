theory Survey1844 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::nat. ((x0 + ((2::nat) + (10::nat))) = ((12::nat) + x0)))"
  apply (rule allI)
  apply (subst add.commute)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
end
