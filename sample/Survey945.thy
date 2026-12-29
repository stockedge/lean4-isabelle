theory Survey945 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 list). x1 \<in> (lists A0) \<longrightarrow> (\<forall>x2::nat. (((take x2 x1) = x1) \<longrightarrow> ((length x1) \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
end
