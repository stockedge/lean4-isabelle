theory Survey1061 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x2::'f::field. ((x2 / (of_nat (0::nat)::'f::field)) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(((5::'f::field) = 0 \<and> (2::'f::field) \<noteq> 0 \<and> (3::'f::field) \<noteq> 0 \<and> (4::'f::field) \<noteq> 0) \<longrightarrow> (\<forall>x3::'f::field. ((x3 * (inverse (- (5::'f::field)))) = (0::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(((5::'f::field) = 0 \<and> (2::'f::field) \<noteq> 0 \<and> (3::'f::field) \<noteq> 0 \<and> (4::'f::field) \<noteq> 0) \<longrightarrow> (\<forall>x3::'f::field. (((x3 * (inverse (- (3::'f::field)))) * (3::'f::field)) = (- x3))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x2::'f::field. ((x2 / (- (0::'f::field))) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x2::'f::field. ((x2 / (- (- (0::'f::field)))) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x2::'f::field. ((x2 * (inverse (- (0::'f::field)))) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x2::'f::field. ((x2 / (- (0::'f::field))) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x2::'f::field. ((x2 / (- (- (0::'f::field)))) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x2::'f::field. ((x2 * (inverse (0::'f::field))) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x2::'f::field. ((x2 * (inverse (- (0::'f::field)))) = (0::'f::field)))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::rat. (((x0 * (inverse (- (- (3::rat))))) * (3::rat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::rat. (((x0 * (inverse (of_nat (3::nat)::rat))) * (3::rat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::rat. (((x0 * (inverse (- (3::rat)))) * (3::rat)) = (- x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(((5::'f::field) = 0 \<and> (2::'f::field) \<noteq> 0 \<and> (3::'f::field) \<noteq> 0 \<and> (4::'f::field) \<noteq> 0) \<longrightarrow> (\<forall>x3::'f::field. ((x3 * (inverse (of_nat (5::nat)::'f::field))) = (0::'f::field))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
end
