theory Survey873 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::int. (\<forall>x1::int. ((x0 < x1) \<longrightarrow> (x0 < x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::int. (\<forall>x1::int. ((x0 \<le> x1) \<longrightarrow> ((x1 \<le> x0) \<longrightarrow> (x0 = x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::int. (\<forall>x1::int. ((x1 \<le> x0) \<longrightarrow> (x1 \<le> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::int. (\<forall>x1::int. ((x1 < x0) \<longrightarrow> (x1 < x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 \<le> x0) \<longrightarrow> (x1 \<le> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::int. (\<forall>x1::int. ((x0 < x1) \<longrightarrow> (x0 < x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 \<le> x1) \<longrightarrow> (x0 \<le> x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 \<le> x1) \<longrightarrow> (x0 \<le> x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 < x1) \<longrightarrow> (x0 < x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 < x1) \<longrightarrow> (x0 < x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::int. (\<forall>x1::int. (\<forall>x2::int. ((x0 \<le> x1) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> (x0 \<le> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::int. (\<forall>x1::int. (\<forall>x2::int. ((x0 \<le> x1) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> (x0 \<le> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::int. (\<forall>x1::int. ((x0 \<le> x1) \<longrightarrow> ((x1 \<le> x0) \<longrightarrow> (x0 = x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
end
