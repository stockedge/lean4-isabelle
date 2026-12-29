theory Survey784 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (True \<longrightarrow> ((True \<or> False) \<longrightarrow> ((x2 = x1) \<longrightarrow> (x2 = x1))))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule impI | rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (True \<longrightarrow> (False \<longrightarrow> ((True \<or> False) \<longrightarrow> (True \<longrightarrow> ((x2 = x1) \<longrightarrow> (x2 = x1))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
end
