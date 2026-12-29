theory Survey1065 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_lt_two: "x < (2::nat) \<longleftrightarrow> x = 0 \<or> x = 1"
  by presburger
lemma l0: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 mod x2) = (x1 mod x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (37::nat)) \<longrightarrow> (x1 < (x0 + (47::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (((2::nat) * x0) + (1::nat)) \<longrightarrow> (x1 < ((2::nat) * (x0 + (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longleftrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> (x1 < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> (x1 < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((\<not> (x1 \<le> x2)) \<longleftrightarrow> (x2 < x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((\<not> (x1 < x2)) \<longleftrightarrow> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 \<le> x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<not> (x1 < x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x2 \<le> x3) \<longrightarrow> (x1 \<le> x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x1 * x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> ((x2 < x3) \<longrightarrow> (x1 < x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<or> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (\<not> (x2 < x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (x1 \<noteq> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (x2 \<noteq> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x2 < x3) \<longrightarrow> (x1 < x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> ((x2 \<le> x3) \<longrightarrow> (x1 < x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 \<le> x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> ((x1 \<le> x2) \<and> (x1 \<noteq> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<noteq> x2) \<longrightarrow> ((x1 < x2) \<or> (x2 < x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<or> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<or> (x2 < x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x1 = x2) \<or> (x1 < x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x1 < x2) \<or> (x1 = x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> (x1 \<le> x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longleftrightarrow> ((x1 \<le> x2) \<and> (x2 \<le> x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - x2 + x2) mod x0) = ((0::nat) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<noteq> x2) \<longleftrightarrow> (x1 \<noteq> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x1 * x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x1 * x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<noteq> x2) \<longleftrightarrow> (x1 \<noteq> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>x0::nat. x0 < (1::nat) \<longrightarrow> (x0 = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> ((x0 = (0::nat)) \<or> (x0 = (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(\<forall>x0::nat. x0 < (37::nat) \<longrightarrow> (x0 < (47::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x2 + (1::nat)) < x0) \<longrightarrow> ((x1 \<noteq> (x2 + (1::nat))) \<longrightarrow> ((if (x1 = (x2 + (1::nat))) then (1::nat) else (0::nat)) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x3::(nat \<Rightarrow> 'fiber). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> (\<forall>x4::(nat \<Rightarrow> 'fiber). (\<forall>z4_0::nat. (if z4_0 < x1 then True else (x4 z4_0) = undefined)) \<longrightarrow> (\<forall>x5::nat. x5 < x0 \<longrightarrow> ((if x5 < x0 then x3 x5 else x4 (x5 - x0)) = (x3 x5)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x3::(nat \<Rightarrow> 'fiber). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> (\<forall>x4::(nat \<Rightarrow> 'fiber). (\<forall>z4_0::nat. (if z4_0 < x1 then True else (x4 z4_0) = undefined)) \<longrightarrow> (\<forall>x5::nat. x5 < x1 \<longrightarrow> ((if (x0 + x5) < x0 then x3 (x0 + x5) else x4 ((x0 + x5) - x0)) = (x4 x5)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x1 \<longrightarrow> ((x1 = x0) \<longrightarrow> ((x3 + x2) = (x3 + x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 + x0) = (x1 + x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 < x0) \<longrightarrow> ((x2 + x1) = (x2 + x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((x1 + (1::nat)) = (Suc x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < (x0 + x1) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> (((x2 - x1) + x1) = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((x1 + (0::nat)) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 + x2) mod x0) = ((x1 + x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x2 + ((0::nat) mod x0)) mod x0) = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> 'fiber). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> (\<forall>x4::nat. x4 < x0 \<longrightarrow> ((case (Suc x4) of 0 \<Rightarrow> x2 | Suc j \<Rightarrow> x3 j) = (x3 x4))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> 'fiber). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> (\<forall>x4::nat. (((x4 + (1::nat)) < (x0 + (1::nat))) \<longrightarrow> ((case (Suc x4) of 0 \<Rightarrow> x2 | Suc j \<Rightarrow> x3 j) = (x3 x4)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> 'fiber). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> ((case ((0::nat) mod (x0 + (1::nat))) of 0 \<Rightarrow> x2 | Suc j \<Rightarrow> x3 j) = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x1 \<longrightarrow> ((x1 = x0) \<longrightarrow> (x3 = x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x0 \<longrightarrow> (x3 = x3)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < (x0 + x1) \<longrightarrow> ((x2 < x0) \<longrightarrow> (x2 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> (x2 < x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 < x0) \<longrightarrow> (x2 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x2 \<longrightarrow> ((x1 + x3) = (x1 + x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "(\<forall>x0::nat. ((\<lambda>x1::nat. if x1 < x0 then x1 else undefined) = (\<lambda>x1::nat. if x1 < x0 then x1 else undefined)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 \<le> x1) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> (\<forall>x5::nat. x5 < x0 \<longrightarrow> (x5 = x5)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 \<le> x1) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((\<lambda>x5::nat. if x5 < x0 then x5 else undefined) = (\<lambda>x5::nat. if x5 < x0 then x5 else undefined)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 < x1) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> (x0 = x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = x1) \<longrightarrow> ((x0 \<le> x1) \<longrightarrow> ((\<lambda>x4::nat. if x4 < x0 then x4 else undefined) = (\<lambda>x4::nat. if x4 < x0 then x4 else undefined))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "(\<forall>x0::nat. ((x0 \<le> x0) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (x2 = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + (1::nat)) \<le> (x1 + (1::nat))) \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((Suc x3) = (Suc x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "(\<forall>x0::nat. (\<forall>x1::nat. (((Suc x0) \<le> (Suc x1)) \<longrightarrow> (((0::nat) mod (Suc x0)) = ((0::nat) mod (Suc x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> (x2 = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((x1 < x0) \<longrightarrow> (x1 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 < x1) \<longrightarrow> ((x0 < x2) \<longrightarrow> (x0 = x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 \<le> x1) \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> (x3 = x3)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((x1 < x0) \<longrightarrow> (x1 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> (x1 < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < (x0 + (1::nat)) \<longrightarrow> ((x1 < x2) \<longleftrightarrow> ((Suc x1) \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 < (Suc x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 < x0) \<longrightarrow> (x1 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 + x2) = (x1 + x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
lemma l80: "(\<forall>x0::nat. (((1::nat) mod (x0 + (2::nat))) = ((1::nat) mod ((x0 + (2::nat)) + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l80}) then () else error "oracle dependency: l80"\<close>
lemma l81: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((((0::nat) mod x0) < x2) \<longrightarrow> (((0::nat) mod (x0 + (1::nat))) < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l81}) then () else error "oracle dependency: l81"\<close>
lemma l82: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((Suc x1) = (Suc x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l82}) then () else error "oracle dependency: l82"\<close>
lemma l83: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (((0::nat) mod x0) = ((0::nat) mod (x0 + (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l83}) then () else error "oracle dependency: l83"\<close>
lemma l84: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x2 + x1) = (x1 + x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l84}) then () else error "oracle dependency: l84"\<close>
lemma l85: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x1 \<longrightarrow> (((x1 + x2) = (x0 + x2)) \<longrightarrow> ((x3 + x2) = (x3 + x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l85}) then () else error "oracle dependency: l85"\<close>
lemma l86: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x0 \<longrightarrow> (((x0 + x2) = (x0 + x1)) \<longrightarrow> ((x3 + x2) = (x3 + x1)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l86}) then () else error "oracle dependency: l86"\<close>
lemma l87: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 + (0::nat)) = x1) \<longrightarrow> ((x2 + (0::nat)) = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l87}) then () else error "oracle dependency: l87"\<close>
lemma l88: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 = x1) \<longrightarrow> ((x1 = x2) \<longrightarrow> (\<forall>x5::nat. x5 < x0 \<longrightarrow> (x5 = x5)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l88}) then () else error "oracle dependency: l88"\<close>
lemma l89: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x1 \<longrightarrow> (((x1 + x2) = (x0 + x2)) \<longrightarrow> (x3 = x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l89}) then () else error "oracle dependency: l89"\<close>
lemma l90: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x0 \<longrightarrow> (((x0 + x2) = (x0 + x1)) \<longrightarrow> (x3 = x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l90}) then () else error "oracle dependency: l90"\<close>
lemma l91: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 \<le> x1) \<longrightarrow> ((x1 = x2) \<longrightarrow> (\<forall>x5::nat. x5 < x0 \<longrightarrow> (x5 = x5)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l91}) then () else error "oracle dependency: l91"\<close>
lemma l92: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x3 < x1) \<longrightarrow> ((x1 = x2) \<longrightarrow> (x3 = x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l92}) then () else error "oracle dependency: l92"\<close>
lemma l93: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + (1::nat)) = (x1 + (1::nat))) \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> (x3 = x3)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l93}) then () else error "oracle dependency: l93"\<close>
lemma l94: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + (1::nat)) = (x1 + (1::nat))) \<longrightarrow> (x0 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l94}) then () else error "oracle dependency: l94"\<close>
lemma l95: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = x1) \<longrightarrow> (\<forall>x3::nat. ((x3 < x0) \<longrightarrow> (x3 = x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l95}) then () else error "oracle dependency: l95"\<close>
lemma l96: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x1 \<longrightarrow> ((x0 + x2) = (x2 + x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l96}) then () else error "oracle dependency: l96"\<close>
lemma l97: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x0 \<longrightarrow> (((x2 + x0) = (x1 + x0)) \<longrightarrow> ((x2 + x3) = (x1 + x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l97}) then () else error "oracle dependency: l97"\<close>
lemma l98: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x1 \<longrightarrow> (((x2 + x1) = (x2 + x0)) \<longrightarrow> ((x2 + x3) = (x2 + x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l98}) then () else error "oracle dependency: l98"\<close>
lemma l99: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((((0::nat) + x0) = x1) \<longrightarrow> (((0::nat) + x2) = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l99}) then () else error "oracle dependency: l99"\<close>
lemma l100: "(\<forall>x0::nat. ((x0 = x0) \<longrightarrow> ((\<lambda>x2::nat. if x2 < x0 then x2 else undefined) = (\<lambda>x2::nat. if x2 < x0 then x2 else undefined))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l100}) then () else error "oracle dependency: l100"\<close>
lemma l101: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((Suc x0) = (Suc x1)) \<longrightarrow> ((Suc x2) = (Suc x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l101}) then () else error "oracle dependency: l101"\<close>
lemma l102: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> ((x1 \<noteq> (0::nat)) \<longrightarrow> ((x0 = x1) \<longrightarrow> (((0::nat) mod x0) = ((0::nat) mod x1)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l102}) then () else error "oracle dependency: l102"\<close>
lemma l103: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x2 + x1) = (x2 + x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l103}) then () else error "oracle dependency: l103"\<close>
lemma l104: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = x1) \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> (x3 = x3)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l104}) then () else error "oracle dependency: l104"\<close>
lemma l105: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> (x2 = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l105}) then () else error "oracle dependency: l105"\<close>
lemma l106: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 \<le> x1) \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> (x3 = x3)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l106}) then () else error "oracle dependency: l106"\<close>
lemma l107: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x2 < x1) \<longrightarrow> (x2 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l107}) then () else error "oracle dependency: l107"\<close>
lemma l108: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l108}) then () else error "oracle dependency: l108"\<close>
lemma l109: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x1 \<longrightarrow> ((x0 + x2) = (x0 + x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l109}) then () else error "oracle dependency: l109"\<close>
lemma l110: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((x1 \<noteq> ((0::nat) mod (x0 + (1::nat)))) \<longrightarrow> ((x1 - 1) = (x1 - (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l110}) then () else error "oracle dependency: l110"\<close>
lemma l111: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - x2 + x1) mod x0) = (((x0 - x2) + x1) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l111}) then () else error "oracle dependency: l111"\<close>
lemma l112: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < (x0 + x1) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x2 - x1) = (x2 - x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l112}) then () else error "oracle dependency: l112"\<close>
lemma l113: "(\<forall>x0::nat. (\<forall>x1::bool. (\<forall>x3::nat. x3 < x0 \<longrightarrow> (\<forall>x4::nat. x4 < x0 \<longrightarrow> ((if x1 then x3 else x4) = (if x1 then x3 else x4))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l113}) then () else error "oracle dependency: l113"\<close>
lemma l114: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 div x2) = (x1 div x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l114}) then () else error "oracle dependency: l114"\<close>
lemma l115: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((\<not> (x1 < x0)) \<longrightarrow> (x1 = x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l115}) then () else error "oracle dependency: l115"\<close>
lemma l116: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. ((x2 < x0) \<longrightarrow> ((x1 = x2) \<longleftrightarrow> (x1 = x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l116}) then () else error "oracle dependency: l116"\<close>
lemma l117: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x1 = x2) \<or> (x1 < x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l117}) then () else error "oracle dependency: l117"\<close>
lemma l118: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((x1 < x0) \<longrightarrow> (x1 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l118}) then () else error "oracle dependency: l118"\<close>
lemma l119: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (x1 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l119}) then () else error "oracle dependency: l119"\<close>
lemma l120: "(\<forall>x0::nat. x0 < (1::nat) \<longrightarrow> (x0 = ((0::nat) mod (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l120}) then () else error "oracle dependency: l120"\<close>
lemma l121: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (\<forall>x1::nat. x1 < (2::nat) \<longrightarrow> (((x0 = ((0::nat) mod (2::nat))) \<longleftrightarrow> (x1 = ((0::nat) mod (2::nat)))) \<longrightarrow> (x0 = x1))))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l121}) then () else error "oracle dependency: l121"\<close>
lemma l122: "(\<forall>x0::nat. (\<forall>x1::(nat \<Rightarrow> bool). (\<forall>z1_0::nat. (if z1_0 < x0 then True else (x1 z1_0) = undefined)) \<longrightarrow> ((\<forall>x2::nat. x2 < x0 \<longrightarrow> (x1 x2)) \<longleftrightarrow> (\<forall>x2::nat. ((x2 < x0) \<longrightarrow> (x1 x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l122}) then () else error "oracle dependency: l122"\<close>
lemma l123: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l123}) then () else error "oracle dependency: l123"\<close>
lemma l124: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> ('fiber \<Rightarrow> 'fiber)). (\<forall>z3_0::nat. (if z3_0 < x0 then (x3 z3_0) \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else (x3 z3_0) = undefined)) \<longrightarrow> (\<forall>x4::nat. x4 < x0 \<longrightarrow> ((rec_nat x2 x3 (Suc x4)) = ((x3 x4) (rec_nat x2 x3 x4)))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l124}) then () else error "oracle dependency: l124"\<close>
lemma l125: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> ('fiber \<Rightarrow> 'fiber)). (\<forall>z3_0::nat. (if z3_0 < x0 then (x3 z3_0) \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else (x3 z3_0) = undefined)) \<longrightarrow> ((rec_nat x2 x3 ((0::nat) mod (x0 + (1::nat)))) = x2))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l125}) then () else error "oracle dependency: l125"\<close>
lemma l126: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::int. ((if (0::int) \<le> x2 then ((nat (abs x2)) mod x0) else ((x0 - ((nat (abs x2)) mod x0)) mod x0)) = (if ((0::int) \<le> x2) then ((nat (abs x2)) mod x0) else ((x0 - ((nat (abs x2)) mod x0)) mod x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l126}) then () else error "oracle dependency: l126"\<close>
lemma l127: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> (x1 \<le> x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l127}) then () else error "oracle dependency: l127"\<close>
lemma l128: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 \<le> x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l128}) then () else error "oracle dependency: l128"\<close>
lemma l129: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l129}) then () else error "oracle dependency: l129"\<close>
lemma l130: "(\<forall>x0::nat. (\<forall>x1::bool. (\<forall>choice3::nat. (if x1 then choice3 < x0 else choice3 = undefined) \<longrightarrow> (\<forall>choice4::nat. (if (\<not> x1) then choice4 < x0 else choice4 = undefined) \<longrightarrow> ((if x1 then choice3 else choice4) = (if x1 then choice3 else choice4))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l130}) then () else error "oracle dependency: l130"\<close>
lemma l131: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> 'fiber). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> (\<forall>x4::nat. x4 < x0 \<longrightarrow> ((if x4 = x0 then x2 else x3 x4) = (x3 x4))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l131}) then () else error "oracle dependency: l131"\<close>
lemma l132: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> 'fiber). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> ((if x0 = x0 then x2 else x3 x0) = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l132}) then () else error "oracle dependency: l132"\<close>
lemma l133: "(\<forall>x0::nat. ((x0 = ((0::nat) mod (x0 + (1::nat)))) \<longleftrightarrow> (x0 = (0::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l133}) then () else error "oracle dependency: l133"\<close>
lemma l134: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((x0 \<le> x1) \<longleftrightarrow> (x1 = x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l134}) then () else error "oracle dependency: l134"\<close>
lemma l135: "(\<forall>x0::nat. (((0::nat) mod (x0 + (2::nat))) < (x0 + (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l135}) then () else error "oracle dependency: l135"\<close>
lemma l136: "((0::nat) = ((0::nat) mod ((0::nat) + (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l136}) then () else error "oracle dependency: l136"\<close>
lemma l137: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x2 \<le> x1) \<longrightarrow> (x1 = x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l137}) then () else error "oracle dependency: l137"\<close>
lemma l138: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longleftrightarrow> ((x1 \<le> x2) \<and> (x2 \<le> x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l138}) then () else error "oracle dependency: l138"\<close>
lemma l139: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longleftrightarrow> (x1 < (Suc x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l139}) then () else error "oracle dependency: l139"\<close>
lemma l140: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> (x1 \<le> (x2 + x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l140}) then () else error "oracle dependency: l140"\<close>
lemma l141: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> (x1 \<le> (x1 + x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l141}) then () else error "oracle dependency: l141"\<close>
lemma l142: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longleftrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l142}) then () else error "oracle dependency: l142"\<close>
lemma l143: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> (x1 \<le> x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l143}) then () else error "oracle dependency: l143"\<close>
lemma l144: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l144}) then () else error "oracle dependency: l144"\<close>
lemma l145: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l145}) then () else error "oracle dependency: l145"\<close>
lemma l146: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<or> (x2 < x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l146}) then () else error "oracle dependency: l146"\<close>
lemma l147: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 \<le> x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l147}) then () else error "oracle dependency: l147"\<close>
lemma l148: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 \<le> x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l148}) then () else error "oracle dependency: l148"\<close>
lemma l149: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<or> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l149}) then () else error "oracle dependency: l149"\<close>
lemma l150: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x2 \<le> x3) \<longrightarrow> (x1 \<le> x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l150}) then () else error "oracle dependency: l150"\<close>
lemma l151: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((x1 \<le> ((0::nat) mod (x0 + (1::nat)))) \<longleftrightarrow> (x1 = ((0::nat) mod (x0 + (1::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l151}) then () else error "oracle dependency: l151"\<close>
lemma l152: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (\<not> (x2 < x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l152}) then () else error "oracle dependency: l152"\<close>
lemma l153: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> (x1 < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l153}) then () else error "oracle dependency: l153"\<close>
lemma l154: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> ((x1 \<le> x2) \<and> (x1 \<noteq> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l154}) then () else error "oracle dependency: l154"\<close>
lemma l155: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<not> (x1 < x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l155}) then () else error "oracle dependency: l155"\<close>
lemma l156: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x2 < x3) \<longrightarrow> (x1 < x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l156}) then () else error "oracle dependency: l156"\<close>
lemma l157: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> ((x2 \<le> x3) \<longrightarrow> (x1 < x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l157}) then () else error "oracle dependency: l157"\<close>
lemma l158: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x1 < x2) \<or> (x1 = x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l158}) then () else error "oracle dependency: l158"\<close>
lemma l159: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<or> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l159}) then () else error "oracle dependency: l159"\<close>
lemma l160: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<noteq> x2) \<longrightarrow> ((x1 < x2) \<or> (x2 < x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l160}) then () else error "oracle dependency: l160"\<close>
lemma l161: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> ((x2 < x3) \<longrightarrow> (x1 < x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l161}) then () else error "oracle dependency: l161"\<close>
lemma l162: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x1 < x0) \<longrightarrow> ((x2 < x0) \<longrightarrow> ((x1 \<le> x2) \<longleftrightarrow> (x1 \<le> x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l162}) then () else error "oracle dependency: l162"\<close>
lemma l163: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. ((x2 \<le> x1) \<longrightarrow> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l163}) then () else error "oracle dependency: l163"\<close>
lemma l164: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x1 < x0) \<longrightarrow> ((x2 < x0) \<longrightarrow> ((x1 < x2) \<longleftrightarrow> (x1 < x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l164}) then () else error "oracle dependency: l164"\<close>
lemma l165: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. ((x2 < x1) \<longrightarrow> (x2 < x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l165}) then () else error "oracle dependency: l165"\<close>
lemma l166: "(\<forall>x0::nat. ((1::nat) = ((1::nat) mod (x0 + (2::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l166}) then () else error "oracle dependency: l166"\<close>
lemma l167: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 < x0) \<longrightarrow> (((0::nat) mod (x0 + (1::nat))) < (Suc x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l167}) then () else error "oracle dependency: l167"\<close>
lemma l168: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (x1 = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l168}) then () else error "oracle dependency: l168"\<close>
lemma l169: "(\<forall>x0::nat. ((0::nat) = ((0::nat) mod (x0 + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l169}) then () else error "oracle dependency: l169"\<close>
lemma l170: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 mod x2) = (x1 mod x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l170}) then () else error "oracle dependency: l170"\<close>
lemma l171: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 mod x2) = (x1 mod x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l171}) then () else error "oracle dependency: l171"\<close>
lemma l172: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. ((x1 mod x2) = (x1 mod x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l172}) then () else error "oracle dependency: l172"\<close>
lemma l173: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> (((((x1 * x2) mod x0) * x3) mod x0) = ((x1 * ((x2 * x3) mod x0)) mod x0))))))"
  by ((simp only: mod_mult_left_eq mod_mult_right_eq mult.assoc; simp; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l173}) then () else error "oracle dependency: l173"\<close>
lemma l174: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x2 * x1) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l174}) then () else error "oracle dependency: l174"\<close>
lemma l175: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x1 * x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l175}) then () else error "oracle dependency: l175"\<close>
lemma l176: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x2 * ((1::nat) mod x0)) mod x0) = x2))))"
  by ((simp only: mod_mult_left_eq mod_mult_right_eq mult.assoc; simp; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l176}) then () else error "oracle dependency: l176"\<close>
lemma l177: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x2 * ((0::nat) mod x0)) mod x0) = ((0::nat) mod x0)))))"
  by ((simp only: mod_mult_left_eq mod_mult_right_eq mult.assoc; simp; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l177}) then () else error "oracle dependency: l177"\<close>
lemma l178: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x1 \<longrightarrow> ((x1 = x0) \<longrightarrow> ((x2 + x3) = (x2 + x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l178}) then () else error "oracle dependency: l178"\<close>
lemma l179: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x2 \<longrightarrow> ((x1 + x3) = (x1 + x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l179}) then () else error "oracle dependency: l179"\<close>
lemma l180: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 + x2) = (x1 + x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l180}) then () else error "oracle dependency: l180"\<close>
lemma l181: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((x0 + x1) = (x1 + x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l181}) then () else error "oracle dependency: l181"\<close>
lemma l182: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 + x0) = (x1 + x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l182}) then () else error "oracle dependency: l182"\<close>
lemma l183: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 < x0) \<longrightarrow> ((x1 + x2) = (x1 + x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l183}) then () else error "oracle dependency: l183"\<close>
lemma l184: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. x3 < x2 \<longrightarrow> ((x0 + (x1 + x3)) = ((x0 + x1) + x3))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l184}) then () else error "oracle dependency: l184"\<close>
lemma l185: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < (x0 + x1) \<longrightarrow> ((x0 \<le> x2) \<longrightarrow> ((x0 + (x2 - x0)) = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l185}) then () else error "oracle dependency: l185"\<close>
lemma l186: "(\<forall>x0::nat. ((\<lambda>x1::nat. if x1 < x0 then ((0::nat) + x1) else undefined) = (\<lambda>x1::nat. if x1 < x0 then x1 else undefined)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l186}) then () else error "oracle dependency: l186"\<close>
lemma l187: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (x2 \<noteq> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l187}) then () else error "oracle dependency: l187"\<close>
lemma l188: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longrightarrow> (x1 \<noteq> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l188}) then () else error "oracle dependency: l188"\<close>
lemma l189: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((\<not> (x1 \<le> x2)) \<longleftrightarrow> (x2 < x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l189}) then () else error "oracle dependency: l189"\<close>
lemma l190: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((\<not> (x1 < x2)) \<longleftrightarrow> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l190}) then () else error "oracle dependency: l190"\<close>
lemma l191: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<not> (x2 < ((0::nat) mod x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l191}) then () else error "oracle dependency: l191"\<close>
lemma l192: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> ((x0 mod x0) = ((0::nat) mod x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l192}) then () else error "oracle dependency: l192"\<close>
lemma l193: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x2 mod x0) = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l193}) then () else error "oracle dependency: l193"\<close>
lemma l194: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (((0::nat) mod x0) = ((0::nat) mod x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l194}) then () else error "oracle dependency: l194"\<close>
lemma l195: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (((1::nat) mod (x0 + (2::nat))) < (Suc (Suc x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l195}) then () else error "oracle dependency: l195"\<close>
lemma l196: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((((1::nat) mod x0) * x2) mod x0) = x2))))"
  by ((simp only: mod_mult_left_eq mod_mult_right_eq mult.assoc; simp; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l196}) then () else error "oracle dependency: l196"\<close>
lemma l197: "(\<forall>x0::nat. (((0::nat) < x0) \<longrightarrow> ((0::nat) < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l197}) then () else error "oracle dependency: l197"\<close>
lemma l198: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((((0::nat) mod x0) < x2) \<longleftrightarrow> (x2 \<noteq> ((0::nat) mod x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l198}) then () else error "oracle dependency: l198"\<close>
lemma l199: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (((Suc x1) - 1) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l199}) then () else error "oracle dependency: l199"\<close>
lemma l200: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((x1 \<noteq> ((0::nat) mod (x0 + (1::nat)))) \<longrightarrow> (\<forall>x3::nat. x3 < x0 \<longrightarrow> (((x1 - 1) = x3) \<longleftrightarrow> (x1 = (Suc x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l200}) then () else error "oracle dependency: l200"\<close>
lemma l201: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < (x0 + (1::nat)) \<longrightarrow> ((x1 \<noteq> ((0::nat) mod (x0 + (1::nat)))) \<longrightarrow> ((x2 \<noteq> ((0::nat) mod (x0 + (1::nat)))) \<longrightarrow> (((x1 - 1) = (x2 - 1)) \<longleftrightarrow> (x1 = x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l201}) then () else error "oracle dependency: l201"\<close>
lemma l202: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (Suc x0) \<longrightarrow> (\<forall>x2::nat. x2 < (Suc x0) \<longrightarrow> ((x1 \<noteq> ((0::nat) mod (Suc x0))) \<longrightarrow> ((x2 \<noteq> ((0::nat) mod (Suc x0))) \<longrightarrow> (((x1 - 1) \<le> (x2 - 1)) \<longleftrightarrow> (x1 \<le> x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l202}) then () else error "oracle dependency: l202"\<close>
lemma l203: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (Suc x0) \<longrightarrow> (\<forall>x2::nat. x2 < (Suc x0) \<longrightarrow> ((x1 \<noteq> ((0::nat) mod (Suc x0))) \<longrightarrow> ((x2 \<noteq> ((0::nat) mod (Suc x0))) \<longrightarrow> (((x1 - 1) < (x2 - 1)) \<longleftrightarrow> (x1 < x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l203}) then () else error "oracle dependency: l203"\<close>
lemma l204: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 < (x0 + (1::nat))) \<longrightarrow> ((x1 \<noteq> ((0::nat) mod (x0 + (1::nat)))) \<longrightarrow> ((x1 - 1) = (x1 - (1::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l204}) then () else error "oracle dependency: l204"\<close>
lemma l205: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 < (x0 + (1::nat))) \<longrightarrow> (((x1 + (1::nat)) - 1) = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l205}) then () else error "oracle dependency: l205"\<close>
lemma l206: "(\<forall>x0::nat. (\<forall>x1::nat. (((x1 + (1::nat)) < ((x0 + (1::nat)) + (1::nat))) \<longrightarrow> (((x1 + (1::nat)) \<noteq> ((0::nat) mod ((x0 + (1::nat)) + (1::nat)))) \<longrightarrow> (((x1 + (1::nat)) - 1) = x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l206}) then () else error "oracle dependency: l206"\<close>
lemma l207: "(\<forall>x0::nat. ((((1::nat) mod (x0 + (2::nat))) - 1) = ((0::nat) mod (x0 + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l207}) then () else error "oracle dependency: l207"\<close>
lemma l208: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (((Suc x1) \<noteq> ((0::nat) mod (x0 + (1::nat)))) \<longrightarrow> (((Suc x1) - 1) = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l208}) then () else error "oracle dependency: l208"\<close>
lemma l209: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. (((x0 + x2) - 1 - (x1 + x2)) = (x0 - 1 - x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l209}) then () else error "oracle dependency: l209"\<close>
lemma l210: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. (((x0 + x2) - 1 - x1) = ((x0 - 1 - x1) + x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l210}) then () else error "oracle dependency: l210"\<close>
lemma l211: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (((x0 + (1::nat)) - 1 - x1) = (Suc (x0 - 1 - x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l211}) then () else error "oracle dependency: l211"\<close>
lemma l212: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < (x0 + (1::nat)) \<longrightarrow> ((x0 = (x1 + x2)) \<longrightarrow> (((x0 + (1::nat)) - 1 - x2) = x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l212}) then () else error "oracle dependency: l212"\<close>
lemma l213: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - 1 - x1) = (x0 - 1 - x2)) \<longleftrightarrow> (x1 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l213}) then () else error "oracle dependency: l213"\<close>
lemma l214: "(\<forall>x0::nat. (((x0 + (1::nat)) - 1 - x0) = ((0::nat) mod (x0 + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l214}) then () else error "oracle dependency: l214"\<close>
lemma l215: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - 1 - x1) \<le> (x0 - 1 - x2)) \<longleftrightarrow> (x2 \<le> x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l215}) then () else error "oracle dependency: l215"\<close>
lemma l216: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - 1 - x1) < (x0 - 1 - x2)) \<longleftrightarrow> (x2 < x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l216}) then () else error "oracle dependency: l216"\<close>
lemma l217: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((x0 - 1 - (x0 - 1 - x1)) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l217}) then () else error "oracle dependency: l217"\<close>
lemma l218: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (((x0 + (1::nat)) - 1 - (Suc x1)) = (x0 - 1 - x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l218}) then () else error "oracle dependency: l218"\<close>
lemma l219: "(\<forall>x0::nat. (((x0 + (1::nat)) - 1 - ((0::nat) mod (x0 + (1::nat)))) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l219}) then () else error "oracle dependency: l219"\<close>
lemma l220: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> ('fiber \<Rightarrow> 'fiber)). (\<forall>z3_0::nat. (if z3_0 < x0 then (x3 z3_0) \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else (x3 z3_0) = undefined)) \<longrightarrow> (\<forall>x4::nat. x4 < x0 \<longrightarrow> ((rec_nat x2 (\<lambda>j. x3 (x0 - Suc j)) (x0 - x4)) = ((x3 x4) (rec_nat x2 (\<lambda>j. x3 (x0 - Suc j)) (x0 - (Suc x4)))))))))"
  proof -
    have d: "i < (n::nat) \<Longrightarrow> n-i = Suc (n-Suc i)" for i n by presburger
    show ?thesis by (intro allI impI; (subst d, assumption)?; simp)
  qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l220}) then () else error "oracle dependency: l220"\<close>
lemma l221: "(\<forall>x0::nat. (\<forall>x2::'fiber. (\<forall>x3::(nat \<Rightarrow> ('fiber \<Rightarrow> 'fiber)). (\<forall>z3_0::nat. (if z3_0 < x0 then (x3 z3_0) \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else (x3 z3_0) = undefined)) \<longrightarrow> ((rec_nat x2 (\<lambda>j. x3 (x0 - Suc j)) (x0 - x0)) = x2))))"
  proof -
    have d: "i < (n::nat) \<Longrightarrow> n-i = Suc (n-Suc i)" for i n by presburger
    show ?thesis by (intro allI impI; (subst d, assumption)?; simp)
  qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l221}) then () else error "oracle dependency: l221"\<close>
lemma l222: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. ((x2 \<le> (x1 + x2)) \<longrightarrow> (((x1 + x2) - x2) = x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l222}) then () else error "oracle dependency: l222"\<close>
lemma l223: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 < (x0 + x1)) \<longrightarrow> ((x1 \<le> x2) \<longrightarrow> ((x2 - x1) = (x2 - x1)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l223}) then () else error "oracle dependency: l223"\<close>
lemma l224: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> (((1::nat) \<le> x1) \<longrightarrow> ((Suc (x1 - (1::nat))) = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l224}) then () else error "oracle dependency: l224"\<close>
lemma l225: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (((0::nat) \<le> x1) \<longrightarrow> ((x1 - (0::nat)) = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l225}) then () else error "oracle dependency: l225"\<close>
lemma l226: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - x2 + x1) mod x0) = (((x0 - x2) + x1) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l226}) then () else error "oracle dependency: l226"\<close>
lemma l227: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::nat. (((x0 - (x3 mod x0) + x2) mod x0) = (((x0 - (x3 mod x0)) + x2) mod x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l227}) then () else error "oracle dependency: l227"\<close>
lemma l228: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - x2 + x2) mod x0) = ((0::nat) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l228}) then () else error "oracle dependency: l228"\<close>
lemma l229: "(\<forall>x1::(nat \<Rightarrow> 'fiber). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::(nat \<Rightarrow> (nat \<Rightarrow> ('fiber \<Rightarrow> 'fiber))). (\<forall>z2_0::nat. (\<forall>z3_1::nat. (if z3_1 < z2_0 then ((x2 z2_0) z3_1) \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else ((x2 z2_0) z3_1) = undefined))) \<longrightarrow> (\<forall>x3::nat. (\<forall>x4::nat. x4 < x3 \<longrightarrow> ((rec_nat (\<lambda>k. x1 (k - 1)) (\<lambda>j prev k. x2 (k - 1) j (prev (k - 1))) (Suc x4) (x3 + (1::nat))) = (((x2 x3) x4) (rec_nat (\<lambda>k. x1 (k - 1)) (\<lambda>j prev k. x2 (k - 1) j (prev (k - 1))) x4 x3)))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l229}) then () else error "oracle dependency: l229"\<close>
lemma l230: "(\<forall>x1::(nat \<Rightarrow> 'fiber). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::(nat \<Rightarrow> (nat \<Rightarrow> ('fiber \<Rightarrow> 'fiber))). (\<forall>z2_0::nat. (\<forall>z3_1::nat. (if z3_1 < z2_0 then ((x2 z2_0) z3_1) \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else ((x2 z2_0) z3_1) = undefined))) \<longrightarrow> (\<forall>x3::nat. ((rec_nat (\<lambda>k. x1 (k - 1)) (\<lambda>j prev k. x2 (k - 1) j (prev (k - 1))) ((0::nat) mod (x3 + (1::nat))) (x3 + (1::nat))) = (x1 x3)))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | (rule arg_cong; linarith; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l230}) then () else error "oracle dependency: l230"\<close>
lemma l231: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((Suc x1) = (Suc x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l231}) then () else error "oracle dependency: l231"\<close>
lemma l232: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x0 = x1) \<longrightarrow> ((Suc x2) = (Suc x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l232}) then () else error "oracle dependency: l232"\<close>
lemma l233: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (Suc x0) \<longrightarrow> (((Suc x1) = (x0 + (1::nat))) \<longleftrightarrow> (x1 = x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l233}) then () else error "oracle dependency: l233"\<close>
lemma l234: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((Suc x1) = (Suc x2)) \<longleftrightarrow> (x1 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l234}) then () else error "oracle dependency: l234"\<close>
lemma l235: "(\<forall>x0::nat. ((Suc x0) = (Suc x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l235}) then () else error "oracle dependency: l235"\<close>
lemma l236: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((Suc x1) \<le> (Suc x2)) \<longleftrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l236}) then () else error "oracle dependency: l236"\<close>
lemma l237: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((Suc x1) < (Suc x2)) \<longleftrightarrow> (x1 < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l237}) then () else error "oracle dependency: l237"\<close>
lemma l238: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 < x0) \<longrightarrow> ((Suc x1) = (x1 + (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l238}) then () else error "oracle dependency: l238"\<close>
lemma l239: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((Suc x1) \<noteq> ((0::nat) mod (x0 + (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l239}) then () else error "oracle dependency: l239"\<close>
lemma l240: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (((0::nat) mod (x0 + (1::nat))) < (Suc x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l240}) then () else error "oracle dependency: l240"\<close>
lemma l241: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((x1 \<noteq> ((0::nat) mod (x0 + (1::nat)))) \<longrightarrow> ((Suc (x1 - 1)) = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l241}) then () else error "oracle dependency: l241"\<close>
lemma l242: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((Suc (Suc x1)) \<noteq> ((1::nat) mod ((x0 + (1::nat)) + (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l242}) then () else error "oracle dependency: l242"\<close>
lemma l243: "(\<forall>x0::nat. ((Suc ((0::nat) mod (x0 + (1::nat)))) = ((1::nat) mod ((x0 + (1::nat)) + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l243}) then () else error "oracle dependency: l243"\<close>
lemma l244: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 + x2) mod x0) = ((x1 + x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l244}) then () else error "oracle dependency: l244"\<close>
lemma l245: "(\<forall>x0::nat. x0 < (1::nat) \<longrightarrow> (x0 = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l245}) then () else error "oracle dependency: l245"\<close>
lemma l246: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x2 = (0::nat)) \<longleftrightarrow> (x2 = ((0::nat) mod x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l246}) then () else error "oracle dependency: l246"\<close>
lemma l247: "(\<forall>x0::nat. (x0 = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l247}) then () else error "oracle dependency: l247"\<close>
lemma l248: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < (x0 + (1::nat)) \<longrightarrow> ((x1 \<noteq> x0) \<longrightarrow> (x1 < x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l248}) then () else error "oracle dependency: l248"\<close>
lemma l249: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 < x1) \<longrightarrow> (x0 = x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l249}) then () else error "oracle dependency: l249"\<close>
lemma l250: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x1 * x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l250}) then () else error "oracle dependency: l250"\<close>
lemma l251: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<noteq> x2) \<longleftrightarrow> (x1 \<noteq> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l251}) then () else error "oracle dependency: l251"\<close>
lemma l252: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x2 \<noteq> (0::nat)) \<longleftrightarrow> (x2 \<noteq> ((0::nat) mod x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l252}) then () else error "oracle dependency: l252"\<close>
lemma l253: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x0 - x2) mod x0) = (if (x2 = ((0::nat) mod x0)) then (0::nat) else (x0 - x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l253}) then () else error "oracle dependency: l253"\<close>
lemma l254: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. ((x2 mod x0) = (x2 mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l254}) then () else error "oracle dependency: l254"\<close>
lemma l255: "(\<forall>x0::nat. (((1::nat) mod (x0 + (2::nat))) = (1::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l255}) then () else error "oracle dependency: l255"\<close>
lemma l256: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((x0 - 1 - x1) = (x0 - (x1 + (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l256}) then () else error "oracle dependency: l256"\<close>
lemma l257: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> ((Suc x1) = (x1 + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l257}) then () else error "oracle dependency: l257"\<close>
lemma l258: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (((0::nat) mod x0) = (0::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l258}) then () else error "oracle dependency: l258"\<close>
lemma l259: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((((0::nat) mod x0) + x2) mod x0) = x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l259}) then () else error "oracle dependency: l259"\<close>
lemma l260: "(\<forall>x0::nat. ((((0::nat) mod (x0 + (1::nat))) = x0) \<longleftrightarrow> (x0 = (0::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l260}) then () else error "oracle dependency: l260"\<close>
lemma l261: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((0::nat) mod x0) \<le> x2))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l261}) then () else error "oracle dependency: l261"\<close>
lemma l262: "(\<forall>x0::nat. (((0::nat) mod (x0 + (2::nat))) < ((1::nat) mod (x0 + (2::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l262}) then () else error "oracle dependency: l262"\<close>
lemma l263: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((((0::nat) mod x0) * x2) mod x0) = ((0::nat) mod x0)))))"
  by ((simp only: mod_mult_left_eq mod_mult_right_eq mult.assoc; simp; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l263}) then () else error "oracle dependency: l263"\<close>
lemma l264: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x1 < x0) \<longrightarrow> ((x2 < x0) \<longrightarrow> ((x1 = x2) \<longleftrightarrow> (x1 = x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l264}) then () else error "oracle dependency: l264"\<close>
end
