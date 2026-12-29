theory Survey970 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x0 = False) \<longrightarrow> ((x2 False) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x1 = True) \<longrightarrow> ((x2 True) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<or> x1) = x2) \<longrightarrow> ((x2 = False) \<longrightarrow> (((x3 x0) = (0::nat)) \<longrightarrow> ((x3 False) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<or> x1) = x2) \<longrightarrow> ((x2 = False) \<longrightarrow> (((x3 x1) = (0::nat)) \<longrightarrow> ((x3 False) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::bool. (\<forall>x1::(bool \<Rightarrow> nat). (((x1 (\<not> x0)) = (0::nat)) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x1 False) = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::bool. (\<forall>x1::(bool \<Rightarrow> nat). (((x1 (\<not> x0)) = (0::nat)) \<longrightarrow> ((x0 = False) \<longrightarrow> ((x1 True) = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((\<not> x0) = x1) \<longrightarrow> ((x1 = True) \<longrightarrow> (((x2 x0) = (0::nat)) \<longrightarrow> ((x2 False) = (0::nat))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((\<not> x0) = x1) \<longrightarrow> ((x1 = False) \<longrightarrow> (((x2 x0) = (0::nat)) \<longrightarrow> ((x2 True) = (0::nat))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::bool. (\<forall>x1::bool. (((\<not> x0) = x1) \<longrightarrow> ((x1 = x0) \<longrightarrow> False))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::nat. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (\<forall>x4::(bool \<Rightarrow> nat). (((x4 (x2 = x3)) = (0::nat)) \<longrightarrow> ((x2 = ([]::nat list)) \<longrightarrow> ((x3 = (x0 # x1)) \<longrightarrow> ((x4 False) = (0::nat))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::nat. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (\<forall>x4::(bool \<Rightarrow> nat). (((x4 (x2 = x3)) = (0::nat)) \<longrightarrow> ((x2 = ([]::nat list)) \<longrightarrow> ((x3 = (x0 # x1)) \<longrightarrow> ((x4 False) = (0::nat))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x1 = False) \<longrightarrow> ((x2 False) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::bool. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (((x1 = x2) = x0) \<longrightarrow> ((x0 = True) \<longrightarrow> (x1 = x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::bool. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (((x2 = x3) = x0) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x2 = x1) \<longrightarrow> (x3 = x1))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::nat. (\<forall>x3::nat. ((((x2 = x3), x0) = x1) \<longrightarrow> ((x1 = (True, True)) \<longrightarrow> (x2 = x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::nat. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (\<forall>x4::(bool \<Rightarrow> nat). (((x4 (\<not> (x2 = x3))) = (0::nat)) \<longrightarrow> ((x2 = ([]::nat list)) \<longrightarrow> ((x3 = (x0 # x1)) \<longrightarrow> ((x4 True) = (0::nat))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::bool. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (((\<not> (x1 = x2)) = x0) \<longrightarrow> ((x0 = True) \<longrightarrow> (x1 \<noteq> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::nat. (\<forall>x3::nat. ((((\<not> (x2 = x3)), x0) = x1) \<longrightarrow> ((x1 = (False, True)) \<longrightarrow> (x2 = x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::bool. (\<forall>x3::bool. ((((x2 \<noteq> x3), x0) = x1) \<longrightarrow> ((x1 = (False, True)) \<longrightarrow> (x2 = x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::bool. (\<forall>x3::bool. ((((x2 = x3), x0) = x1) \<longrightarrow> ((x1 = (True, True)) \<longrightarrow> ((x2 = True) \<longrightarrow> (True = x3))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>A0::'a0 set. (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> ((x3 = x4) \<longrightarrow> (x3 = x4)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>A0::'a0 set. (\<forall>x3::nat. (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> ((x3 = (if ((x4 = x5) = True) then (2::nat) else (1::nat))) \<longrightarrow> ((x3 = (if ((x5 = x4) = True) then (1::nat) else (2::nat))) \<longrightarrow> False))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x2 x1) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x1 = True) \<longrightarrow> ((x2 x0) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<and> x1) = x2) \<longrightarrow> ((x2 = True) \<longrightarrow> (((x3 x0) = (0::nat)) \<longrightarrow> ((x3 True) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<and> x1) = x2) \<longrightarrow> ((x2 = True) \<longrightarrow> (((x3 x1) = (0::nat)) \<longrightarrow> ((x3 True) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x0 = False) \<longrightarrow> ((x2 x1) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x1 = False) \<longrightarrow> ((x2 x0) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x2 True) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
end
