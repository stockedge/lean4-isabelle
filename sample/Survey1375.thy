theory Survey1375 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::bool. (x0 \<longleftrightarrow> x0))"
  apply (rule allI)
  apply (rule refl)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<longleftrightarrow> x1) \<longrightarrow> (x1 \<longleftrightarrow> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule iffD2)
  apply (rule arg_cong)
  apply (assumption | simp)
  apply (rule refl | rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
end
