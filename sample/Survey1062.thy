theory Survey1062 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x2::'f::field. ((((1::'f::field) / (2::'f::field)) * x2) = (x2 / (2::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x3::'f::field_char_0. ((((1::'f::field_char_0) / x3) + ((1::'f::field_char_0) / ((2::'f::field_char_0) * x3))) = ((3::'f::field_char_0) / ((2::'f::field_char_0) * x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. ((x2 \<noteq> (0::'f::field)) \<longrightarrow> ((x3 \<noteq> (0::'f::field)) \<longrightarrow> ((x2 / (x2 / x3)) = x3)))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. ((x2 \<noteq> (0::'f::field)) \<longrightarrow> ((x2 / (x2 / x3)) = x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::rat. ((x0 \<noteq> (0::rat)) \<longrightarrow> ((((inverse ((4::rat) / x0)) * ((((3::rat) * (x0 ^ (3::nat))) / x0) ^ (2::nat))) * ((inverse ((1::rat) / ((2::rat) * x0))) ^ (3::nat))) = ((18::rat) * (x0 ^ (8::nat))))))"
  by (auto simp: field_simps algebra_simps power2_eq_square; simp add: field_simps power_Suc[symmetric])
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x2::'f::field. (((inverse (2::'f::field)) * x2) = (x2 / (2::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x2::'f::field. ((inverse (inverse x2)) = x2))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x3::'f::field_char_0. (((x3 / (2::'f::field_char_0)) + (x3 / (3::'f::field_char_0))) = (((5::'f::field_char_0) * x3) / (6::'f::field_char_0))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. (\<forall>x4::'f::field. (\<forall>x5::'f::field. ((x2 \<noteq> (0::'f::field)) \<longrightarrow> ((x3 \<noteq> (0::'f::field)) \<longrightarrow> (((x4 / x2) + (x5 / x3)) = (((x4 * x3) + (x5 * x2)) / (x2 * x3)))))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. (\<forall>x4::'f::field. (\<forall>x5::'f::field. (((x2 * x3) \<noteq> (0::'f::field)) \<longrightarrow> (((x4 / x2) + (x5 / x3)) = (((x4 * x3) + (x5 * x2)) / (x2 * x3))))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. (\<forall>x4::'f::field. (\<forall>x5::'f::field. (((x2 / x3) = (x4 / x5)) \<longrightarrow> ((x3 \<noteq> (0::'f::field)) \<longrightarrow> ((x5 \<noteq> (0::'f::field)) \<longrightarrow> ((x2 * x5) = (x4 * x3)))))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x2::'f::field. ((((2::'f::field) * x2) \<noteq> (0::'f::field)) \<longrightarrow> ((((1::'f::field) / x2) + ((1::'f::field) / ((2::'f::field) * x2))) = ((3::'f::field) / ((2::'f::field) * x2)))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x3::'f::field_char_0. ((((1::'f::field_char_0) / x3) + ((1::'f::field_char_0) / ((2::'f::field_char_0) * x3))) = ((3::'f::field_char_0) / ((2::'f::field_char_0) * x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
end
