theory Survey2448 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(True \<and> True)"
  apply (rule conjI)
  apply (rule TrueI)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x1 = x0) \<longrightarrow> ((x0 + x2) = (x2 + x1))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (subst add.commute)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. ((\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (x1 = x2)) \<longrightarrow> ((x2 = x1) \<longrightarrow> True)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. ((\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (x1 = x2)) \<longrightarrow> ((x2 = x1) \<longrightarrow> True)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
end
