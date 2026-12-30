theory Survey1933 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1)) \<longrightarrow> x6) \<longrightarrow> x6)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1)) \<longrightarrow> x6) \<longrightarrow> x6)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1)) \<longrightarrow> x6) \<longrightarrow> x6)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x5 \<longrightarrow> x5) \<longrightarrow> x6) \<longrightarrow> x6)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x3 \<longrightarrow> ((((x3 \<longrightarrow> x4) \<longrightarrow> x4) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((x0 = (0::nat)) \<longrightarrow> ((x7 x0) = (x7 (0::nat)))) \<longrightarrow> x6) \<longrightarrow> x6)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((x0 = (0::nat)) \<longrightarrow> ((x7 x0) = (x7 (0::nat)))) \<longrightarrow> x6) \<longrightarrow> x6)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((x3 \<or> x4) \<longrightarrow> (x4 \<or> x3)) \<longrightarrow> x6) \<longrightarrow> x6)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((((let x9 = (x0 :: nat) in (x9 = (0::nat))) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x3 \<longrightarrow> ((True \<longrightarrow> (x3 \<longrightarrow> x4)) \<longrightarrow> (True \<longrightarrow> x4)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x3 \<or> x4)) \<longrightarrow> (True \<longrightarrow> (x4 \<or> x3)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (True \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (True \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>x0::bool. (True \<longrightarrow> (x0 \<longrightarrow> x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>x0::nat. (True \<and> (let x1 = (x0 :: nat) in (x1 = x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "(\<forall>x0::nat. (\<forall>x1::bool. (((True \<and> (let x2 = (x0 :: nat) in (x2 = x0))) \<longrightarrow> x1) \<longrightarrow> x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((((fst (x0, x1)) = (0::nat)) \<and> True) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "(\<forall>x0::nat. ((x0 + (0::nat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "(\<forall>x0::nat. ((fst (x0, (0::nat))) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = (0::nat)) \<longrightarrow> (True \<longrightarrow> ((fst (x0, x1)) = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = (0::nat)) \<longrightarrow> (True \<longrightarrow> ((fst (x0, x1)) = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. ((x0 = (0::nat)) \<longrightarrow> ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x3) \<longrightarrow> (x2 \<longrightarrow> x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. ((x0 = (0::nat)) \<longrightarrow> ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x3) \<longrightarrow> (x2 \<longrightarrow> x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. ((x0 = (0::nat)) \<longrightarrow> ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x3) \<longrightarrow> (x2 \<longrightarrow> x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. ((x0 = (0::nat)) \<longrightarrow> ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x3) \<longrightarrow> (x2 \<longrightarrow> x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (((fst (x0, x1)) = (0::nat)) \<longrightarrow> ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x3) \<longrightarrow> (x2 \<longrightarrow> x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x5 \<longrightarrow> x5)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((x0 = (0::nat)) \<longrightarrow> ((x0 = (0::nat)) \<longrightarrow> x2)) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((\<forall>x3::nat. ((fst (x3, x1)) = (0::nat))) \<longrightarrow> (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (x2 \<and> (x0 = x0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((x0 = (0::nat)) \<longrightarrow> ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (x2 \<and> (x0 = x0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (((x0 = (0::nat)) \<longrightarrow> ((x0 = (0::nat)) \<longrightarrow> x2)) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((\<forall>x3::nat. ((fst (x3, x1)) = (0::nat))) \<longrightarrow> (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (x2 \<and> (x0 = x0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. ((x0 = (0::nat)) \<longrightarrow> ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (x2 \<and> (x0 = x0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> x3) \<longrightarrow> (x2 \<longrightarrow> x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x3 \<longrightarrow> ((x3 \<longrightarrow> x4) \<longrightarrow> x4))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> x3) \<longrightarrow> (x2 \<longrightarrow> x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x3) \<longrightarrow> x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "(\<forall>x0::bool. ((True \<longrightarrow> x0) \<longrightarrow> (True \<longrightarrow> x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((x0 = (0::nat)) \<longrightarrow> ((x7 x0) = (x7 (0::nat))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((x0 = (0::nat)) \<longrightarrow> ((x7 x0) = (x7 (0::nat))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((x3 \<or> x4) \<longrightarrow> (x4 \<or> x3))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((let x9 = (x0 :: nat) in (x9 = (0::nat))) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
lemma l80: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l80}) then () else error "oracle dependency: l80"\<close>
lemma l81: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l81}) then () else error "oracle dependency: l81"\<close>
lemma l82: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l82}) then () else error "oracle dependency: l82"\<close>
lemma l83: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l83}) then () else error "oracle dependency: l83"\<close>
lemma l84: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l84}) then () else error "oracle dependency: l84"\<close>
lemma l85: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l85}) then () else error "oracle dependency: l85"\<close>
lemma l86: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l86}) then () else error "oracle dependency: l86"\<close>
lemma l87: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l87}) then () else error "oracle dependency: l87"\<close>
lemma l88: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l88}) then () else error "oracle dependency: l88"\<close>
lemma l89: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l89}) then () else error "oracle dependency: l89"\<close>
lemma l90: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 + (1::nat)) \<le> x1) \<longrightarrow> (x0 < x1))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l90}) then () else error "oracle dependency: l90"\<close>
lemma l91: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x5 \<longrightarrow> x5)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l91}) then () else error "oracle dependency: l91"\<close>
lemma l92: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x3 \<longrightarrow> ((x3 \<longrightarrow> x4) \<longrightarrow> x4))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l92}) then () else error "oracle dependency: l92"\<close>
lemma l93: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((x0 = (0::nat)) \<longrightarrow> ((x7 x0) = (x7 (0::nat))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l93}) then () else error "oracle dependency: l93"\<close>
lemma l94: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((x0 = (0::nat)) \<longrightarrow> ((x7 x0) = (x7 (0::nat))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l94}) then () else error "oracle dependency: l94"\<close>
lemma l95: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((x3 \<or> x4) \<longrightarrow> (x4 \<or> x3))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l95}) then () else error "oracle dependency: l95"\<close>
lemma l96: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l96}) then () else error "oracle dependency: l96"\<close>
lemma l97: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((let x9 = (x0 :: nat) in (x9 = (0::nat))) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l97}) then () else error "oracle dependency: l97"\<close>
lemma l98: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l98}) then () else error "oracle dependency: l98"\<close>
lemma l99: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l99}) then () else error "oracle dependency: l99"\<close>
lemma l100: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l100}) then () else error "oracle dependency: l100"\<close>
lemma l101: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l101}) then () else error "oracle dependency: l101"\<close>
lemma l102: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l102}) then () else error "oracle dependency: l102"\<close>
lemma l103: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l103}) then () else error "oracle dependency: l103"\<close>
lemma l104: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l104}) then () else error "oracle dependency: l104"\<close>
lemma l105: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l105}) then () else error "oracle dependency: l105"\<close>
lemma l106: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l106}) then () else error "oracle dependency: l106"\<close>
lemma l107: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l107}) then () else error "oracle dependency: l107"\<close>
lemma l108: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l108}) then () else error "oracle dependency: l108"\<close>
lemma l109: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l109}) then () else error "oracle dependency: l109"\<close>
lemma l110: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l110}) then () else error "oracle dependency: l110"\<close>
lemma l111: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l111}) then () else error "oracle dependency: l111"\<close>
lemma l112: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l112}) then () else error "oracle dependency: l112"\<close>
lemma l113: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> x5) \<longrightarrow> (True \<longrightarrow> x5))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l113}) then () else error "oracle dependency: l113"\<close>
lemma l114: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x3 \<longrightarrow> ((True \<longrightarrow> (x3 \<longrightarrow> x4)) \<longrightarrow> (True \<longrightarrow> x4)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l114}) then () else error "oracle dependency: l114"\<close>
lemma l115: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l115}) then () else error "oracle dependency: l115"\<close>
lemma l116: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l116}) then () else error "oracle dependency: l116"\<close>
lemma l117: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x3 \<or> x4)) \<longrightarrow> (True \<longrightarrow> (x4 \<or> x3)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l117}) then () else error "oracle dependency: l117"\<close>
lemma l118: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l118}) then () else error "oracle dependency: l118"\<close>
lemma l119: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l119}) then () else error "oracle dependency: l119"\<close>
lemma l120: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l120}) then () else error "oracle dependency: l120"\<close>
lemma l121: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l121}) then () else error "oracle dependency: l121"\<close>
lemma l122: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l122}) then () else error "oracle dependency: l122"\<close>
lemma l123: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l123}) then () else error "oracle dependency: l123"\<close>
lemma l124: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l124}) then () else error "oracle dependency: l124"\<close>
lemma l125: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l125}) then () else error "oracle dependency: l125"\<close>
lemma l126: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l126}) then () else error "oracle dependency: l126"\<close>
lemma l127: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l127}) then () else error "oracle dependency: l127"\<close>
lemma l128: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l128}) then () else error "oracle dependency: l128"\<close>
lemma l129: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l129}) then () else error "oracle dependency: l129"\<close>
lemma l130: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l130}) then () else error "oracle dependency: l130"\<close>
lemma l131: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l131}) then () else error "oracle dependency: l131"\<close>
lemma l132: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l132}) then () else error "oracle dependency: l132"\<close>
lemma l133: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l133}) then () else error "oracle dependency: l133"\<close>
lemma l134: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> x5) \<longrightarrow> (True \<longrightarrow> x5))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l134}) then () else error "oracle dependency: l134"\<close>
lemma l135: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x3 \<longrightarrow> ((True \<longrightarrow> (x3 \<longrightarrow> x4)) \<longrightarrow> (True \<longrightarrow> x4)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l135}) then () else error "oracle dependency: l135"\<close>
lemma l136: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l136}) then () else error "oracle dependency: l136"\<close>
lemma l137: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l137}) then () else error "oracle dependency: l137"\<close>
lemma l138: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x3 \<or> x4)) \<longrightarrow> (True \<longrightarrow> (x4 \<or> x3)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l138}) then () else error "oracle dependency: l138"\<close>
lemma l139: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l139}) then () else error "oracle dependency: l139"\<close>
lemma l140: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l140}) then () else error "oracle dependency: l140"\<close>
lemma l141: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l141}) then () else error "oracle dependency: l141"\<close>
lemma l142: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l142}) then () else error "oracle dependency: l142"\<close>
lemma l143: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l143}) then () else error "oracle dependency: l143"\<close>
lemma l144: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l144}) then () else error "oracle dependency: l144"\<close>
lemma l145: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l145}) then () else error "oracle dependency: l145"\<close>
lemma l146: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l146}) then () else error "oracle dependency: l146"\<close>
lemma l147: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l147}) then () else error "oracle dependency: l147"\<close>
lemma l148: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l148}) then () else error "oracle dependency: l148"\<close>
lemma l149: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l149}) then () else error "oracle dependency: l149"\<close>
lemma l150: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> ((fst (x0, x1)) = (0::nat))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l150}) then () else error "oracle dependency: l150"\<close>
lemma l151: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l151}) then () else error "oracle dependency: l151"\<close>
lemma l152: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l152}) then () else error "oracle dependency: l152"\<close>
lemma l153: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l153}) then () else error "oracle dependency: l153"\<close>
lemma l154: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> ((x0 + (1::nat)) \<le> x1)) \<longrightarrow> (True \<longrightarrow> (x0 < x1)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l154}) then () else error "oracle dependency: l154"\<close>
lemma l155: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> x5) \<longrightarrow> (True \<longrightarrow> x5))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l155}) then () else error "oracle dependency: l155"\<close>
lemma l156: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (x3 \<longrightarrow> ((True \<longrightarrow> (x3 \<longrightarrow> x4)) \<longrightarrow> (True \<longrightarrow> x4)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l156}) then () else error "oracle dependency: l156"\<close>
lemma l157: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l157}) then () else error "oracle dependency: l157"\<close>
lemma l158: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x0 = (0::nat))) \<longrightarrow> (True \<longrightarrow> ((x7 x0) = (x7 (0::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l158}) then () else error "oracle dependency: l158"\<close>
lemma l159: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((True \<longrightarrow> (x3 \<or> x4)) \<longrightarrow> (True \<longrightarrow> (x4 \<or> x3)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l159}) then () else error "oracle dependency: l159"\<close>
lemma l160: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). (((x0 = (0::nat)) \<longrightarrow> x2) \<longrightarrow> ((True \<longrightarrow> (let x10 = (x0 :: nat) in (x10 = (0::nat)))) \<longrightarrow> (True \<longrightarrow> x2)))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l160}) then () else error "oracle dependency: l160"\<close>
lemma l161: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::bool. (\<forall>x3::bool. (\<forall>x4::bool. (\<forall>x5::bool. (\<forall>x6::bool. (\<forall>x7::(nat \<Rightarrow> nat). ((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> (((((fst (x0, x1)) = (0::nat)) \<longrightarrow> x2) \<longrightarrow> x6) \<longrightarrow> x6))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l161}) then () else error "oracle dependency: l161"\<close>
lemma l162: "(\<forall>x0::nat. (\<forall>x1::bool. (\<forall>x2::(nat \<Rightarrow> bool). (((x2 x0) \<or> x1) \<longrightarrow> (((x2 x0) \<longrightarrow> x1) \<longrightarrow> (x1 \<and> (x0 = x0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l162}) then () else error "oracle dependency: l162"\<close>
lemma l163: "(\<forall>x0::nat. (\<forall>x1::bool. (\<forall>x2::(nat \<Rightarrow> bool). ((\<forall>x3::nat. (x2 x3)) \<longrightarrow> (((x2 x0) \<longrightarrow> x1) \<longrightarrow> (x1 \<and> (x0 = x0)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l163}) then () else error "oracle dependency: l163"\<close>
lemma l164: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. ((x1 \<longrightarrow> x2) \<longrightarrow> ((x0 \<longrightarrow> x1) \<longrightarrow> (x0 \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l164}) then () else error "oracle dependency: l164"\<close>
lemma l165: "(\<forall>x0::nat. (\<forall>x1::nat. ((fst (x0, x1)) = x0)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l165}) then () else error "oracle dependency: l165"\<close>
lemma l166: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> (x0 \<longrightarrow> x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l166}) then () else error "oracle dependency: l166"\<close>
lemma l167: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::nat. ((x0 \<longrightarrow> (x2 = (0::nat))) \<longrightarrow> (((let x4 = (x2 :: nat) in (x4 = (0::nat))) \<longrightarrow> x1) \<longrightarrow> (x0 \<longrightarrow> x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l167}) then () else error "oracle dependency: l167"\<close>
lemma l168: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::nat. (((let x3 = (x2 :: nat) in (x3 = (0::nat))) \<longrightarrow> x1) \<longrightarrow> ((x0 \<longrightarrow> (x2 = (0::nat))) \<longrightarrow> (x0 \<longrightarrow> x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l168}) then () else error "oracle dependency: l168"\<close>
lemma l169: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::nat. ((x0 \<longrightarrow> (x2 = (0::nat))) \<longrightarrow> ((let x4 = (x2 :: nat) in ((x4 = (0::nat)) \<longrightarrow> x1)) \<longrightarrow> (x0 \<longrightarrow> x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l169}) then () else error "oracle dependency: l169"\<close>
lemma l170: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> (((x1 \<and> True) \<longrightarrow> x2) \<longrightarrow> (x0 \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l170}) then () else error "oracle dependency: l170"\<close>
lemma l171: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> ((x1 \<longrightarrow> x2) \<longrightarrow> (x0 \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l171}) then () else error "oracle dependency: l171"\<close>
lemma l172: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. ((x1 \<longrightarrow> x2) \<longrightarrow> ((x0 \<longrightarrow> x1) \<longrightarrow> (x0 \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l172}) then () else error "oracle dependency: l172"\<close>
lemma l173: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> (((\<forall>fallback4::nat. x1) \<longrightarrow> x2) \<longrightarrow> (x0 \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l173}) then () else error "oracle dependency: l173"\<close>
lemma l174: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> ((x1 \<longrightarrow> x2) \<longrightarrow> (x0 \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l174}) then () else error "oracle dependency: l174"\<close>
lemma l175: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> (x0 \<longrightarrow> x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l175}) then () else error "oracle dependency: l175"\<close>
lemma l176: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (x1 x2)) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (x1 x3)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l176}) then () else error "oracle dependency: l176"\<close>
lemma l177: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (x1 x2)) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (x1 x3)))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l177}) then () else error "oracle dependency: l177"\<close>
end
