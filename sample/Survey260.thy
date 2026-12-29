theory Survey260 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::(nat \<Rightarrow> bool). (\<forall>x1::nat. ((\<not> (x0 x1)) \<longleftrightarrow> (\<not> (x0 x1)))))"
  apply (rule impI | rule allI)
  apply (rule allI)
  apply (rule refl)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::(nat \<Rightarrow> bool). (\<forall>x1::nat. ((x0 x1) \<longrightarrow> ((if (x0 x1) then (1::nat) else (0::nat)) = (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::(nat \<Rightarrow> bool). (\<forall>x1::nat. ((\<not> (x0 x1)) \<longrightarrow> ((if (x0 x1) then (1::nat) else (0::nat)) = (0::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = x1) \<longleftrightarrow> (x0 = x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule refl)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((if (\<not> ((0::nat) = (0::nat))) then (1::nat) else (0::nat)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((if (\<not> ((0::nat) = (0::nat))) then (1::nat) else (0::nat)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
end
