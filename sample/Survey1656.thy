theory Survey1656 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "((fst ((0::nat), (0::nat))) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((snd ((1::nat), (1::nat))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>A0::'a0 set. (\<forall>fallback1::'a0. fallback1 \<in> A0 \<longrightarrow> ((fst (fallback1, fallback1)) = fallback1)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>fallback1::'a0. fallback1 \<in> A0 \<longrightarrow> ((snd (fallback1, fallback1)) = fallback1)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
end
