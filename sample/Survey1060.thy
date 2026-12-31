theory Survey1060 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x3::'f::field_char_0. (\<forall>x4::'f::field_char_0. (\<forall>x5::'f::field_char_0. (((x3 / (3::'f::field_char_0)) = x4) \<longrightarrow> ((x5 = (x3 / (3::'f::field_char_0))) \<longrightarrow> (((x3 / (2::'f::field_char_0)) + (x3 / (2::'f::field_char_0))) = (x4 + ((2::'f::field_char_0) * x5))))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. ((x2 \<noteq> (0::'f::field)) \<longrightarrow> ((x3 \<noteq> (0::'f::field)) \<longrightarrow> ((x2 / (x2 / x3)) = x3)))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. ((x2 \<noteq> (0::'f::field)) \<longrightarrow> ((x2 / (x2 / x3)) = x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x3::'f::field_char_0. ((x3 \<noteq> (0::'f::field_char_0)) \<longrightarrow> ((((inverse ((4::'f::field_char_0) / x3)) * ((((3::'f::field_char_0) * (x3 ^ (3::nat))) / x3) ^ (2::nat))) * ((inverse ((1::'f::field_char_0) / ((2::'f::field_char_0) * x3))) ^ (3::nat))) = ((18::'f::field_char_0) * (x3 ^ (8::nat))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x2::'f::field. ((((2::'f::field) * x2) \<noteq> (0::'f::field)) \<longrightarrow> ((((1::'f::field) / x2) + ((1::'f::field) / ((2::'f::field) * x2))) = ((3::'f::field) / ((2::'f::field) * x2)))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x3::'f::field_char_0. ((((1::'f::field_char_0) / x3) + ((1::'f::field_char_0) / ((2::'f::field_char_0) * x3))) = ((3::'f::field_char_0) / ((2::'f::field_char_0) * x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x3::'f::field_char_0. (\<forall>x4::'f::field_char_0. (((((2::'f::field_char_0) * x4) - x3) = (x3 + x4)) \<longrightarrow> ((((1::'f::field_char_0) / x3) + ((1::'f::field_char_0) / ((2::'f::field_char_0) * x3))) = ((3::'f::field_char_0) / x4)))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x3::'f::field_char_0. ((((1::'f::field_char_0) / x3) + ((1::'f::field_char_0) / ((2::'f::field_char_0) * x3))) = ((3::'f::field_char_0) / ((2::'f::field_char_0) * x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. (\<forall>x4::'f::field. (\<forall>x5::'f::field. (((x2 / x3) = (x4 / x5)) \<longrightarrow> ((x3 \<noteq> (0::'f::field)) \<longrightarrow> ((x5 \<noteq> (0::'f::field)) \<longrightarrow> ((x2 * x5) = (x4 * x3)))))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x2::'f::field. ((x2 = (0::'f::field)) \<longrightarrow> (x2 \<noteq> (1::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x2::'f::field. ((x2 = (0::'f::field)) \<longrightarrow> (x2 \<noteq> ((1::'f::field) - x2))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. ((x3 = (0::'f::field)) \<longrightarrow> (((x2 + x2) / (0::'f::field)) = x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. (\<forall>x4::'f::field. (\<forall>x5::'f::field. (((x2 / (32::'f::field)) * ((((((x3 - x4) ^ (2::nat)) + ((x4 - x5) ^ (2::nat))) + ((x5 - x3) ^ (2::nat))) + ((- ((x3 + x4) + x5)) ^ (2::nat))) ^ (2::nat))) = ((((9::'f::field) * x2) / (32::'f::field)) * ((((x3 ^ (2::nat)) + (x4 ^ (2::nat))) + (x5 ^ (2::nat))) ^ (2::nat))))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x7::'f::linordered_field. (\<forall>x8::'f::linordered_field. (\<forall>x9::'f::linordered_field. ((x7 > (0::'f::linordered_field)) \<longrightarrow> ((x8 > (0::'f::linordered_field)) \<longrightarrow> ((x9 > (0::'f::linordered_field)) \<longrightarrow> ((((x7 * x8) * x9) \<ge> (1::'f::linordered_field)) \<longrightarrow> ((((((x7 ^ (2::nat)) - (x8 * x9)) / (((x7 ^ (2::nat)) + (x8 ^ (2::nat))) + (x9 ^ (2::nat)))) + (((x8 ^ (2::nat)) - (x9 * x7)) / (((x8 ^ (2::nat)) + (x9 ^ (2::nat))) + (x7 ^ (2::nat))))) + (((x9 ^ (2::nat)) - (x7 * x8)) / (((x9 ^ (2::nat)) + (x7 ^ (2::nat))) + (x8 ^ (2::nat))))) = ((((1::'f::linordered_field) / (2::'f::linordered_field)) * ((((x7 - x8) ^ (2::nat)) + ((x8 - x9) ^ (2::nat))) + ((x9 - x7) ^ (2::nat)))) / (((x7 ^ (2::nat)) + (x8 ^ (2::nat))) + (x9 ^ (2::nat))))))))))))"
  by (intro allI impI; simp only: ac_simps; simp add: field_simps algebra_simps power2_eq_square; simp only: add_divide_distrib[symmetric]; simp add: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x2::'f::field. (((x2 ^ (2::nat)) = (0::'f::field)) \<longrightarrow> (x2 = (0::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x2::'f::field. (((x2 ^ (3::nat)) = (0::'f::field)) \<longrightarrow> (x2 = (0::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. (\<forall>x4::'f::field. (((x2 ^ (2::nat)) = (0::'f::field)) \<longrightarrow> ((x4 = x3) \<longrightarrow> ((x3 + x2) = ((x4 - x3) + x3)))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x2::'f::field. (\<forall>x3::'f::field. (\<forall>x4::'f::field. (((x2 ^ (2::nat)) = (0::'f::field)) \<longrightarrow> ((x4 = x3) \<longrightarrow> (((x3 + x2) - x4) = (0::'f::field)))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(((3::'f::field) = 0 \<and> (2::'f::field) \<noteq> 0) \<longrightarrow> (\<forall>x3::'f::field. (\<forall>x4::'f::field. (((x3 / (3::'f::field)) = x4) \<longrightarrow> (x4 = (0::'f::field))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(((7::'f::field) = 0 \<and> (2::'f::field) \<noteq> 0 \<and> (3::'f::field) \<noteq> 0 \<and> (4::'f::field) \<noteq> 0 \<and> (5::'f::field) \<noteq> 0 \<and> (6::'f::field) \<noteq> 0) \<longrightarrow> (\<forall>x3::'f::field. (\<forall>x4::'f::field. (\<forall>x5::'f::field. (((x3 / (3::'f::field)) = x4) \<longrightarrow> ((x5 = (x3 / (3::'f::field))) \<longrightarrow> (((x3 / (2::'f::field)) + (x3 / (2::'f::field))) = ((x4 + ((2::'f::field) * x5)) + (7::'f::field)))))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x3::'f::field_char_0. (\<forall>x4::('f::field_char_0 \<Rightarrow> 'f::field_char_0). x4 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((((((x4 x3) ^ (2::nat)) + ((((2::'f::field_char_0) * ((x4 x3) ^ (2::nat))) - (1::'f::field_char_0)) ^ (2::nat))) + ((((4::'f::field_char_0) * ((x4 x3) ^ (3::nat))) - ((3::'f::field_char_0) * (x4 x3))) ^ (2::nat))) - (1::'f::field_char_0)) / (4::'f::field_char_0)) = (((x4 x3) * (((x4 x3) ^ (2::nat)) - ((1::'f::field_char_0) / (2::'f::field_char_0)))) * (((4::'f::field_char_0) * ((x4 x3) ^ (3::nat))) - ((3::'f::field_char_0) * (x4 x3)))))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp add: power_Suc[symmetric]))
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>x2::'f::field. ((((1::'f::field) / (2::'f::field)) * x2) = (x2 / (2::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x2::'f::field. (((inverse (2::'f::field)) * x2) = (x2 / (2::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x2::'f::field. ((inverse (inverse x2)) = x2))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x3::'f::field_char_0. (((x3 / (2::'f::field_char_0)) + (x3 / (3::'f::field_char_0))) = (((5::'f::field_char_0) * x3) / (6::'f::field_char_0))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
end
