theory Survey1641 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "((0::nat) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>A2::'a2 set. (\<forall>x3::'a2. x3 \<in> A2 \<longrightarrow> ((Inl x1 :: ('a0 + 'a2)) \<noteq> (Inr x3 :: ('a0 + 'a2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>A2::'a2 set. (\<forall>x3::'a2. x3 \<in> A2 \<longrightarrow> ((Inl x1 :: ('a0 + 'a2)) \<noteq> (Inr x3 :: ('a0 + 'a2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>A2::'a2 set. (\<forall>x3::'a2. x3 \<in> A2 \<longrightarrow> ((Inr x1 :: ('a2 + 'a0)) \<noteq> (Inl x3 :: ('a2 + 'a0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>A2::'a2 set. (\<forall>x3::'a2. x3 \<in> A2 \<longrightarrow> ((Inr x1 :: ('a2 + 'a0)) \<noteq> (Inl x3 :: ('a2 + 'a0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
end
