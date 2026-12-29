theory Survey1019 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 = (0::nat)) \<longrightarrow> ((x1 = (0::nat)) \<longrightarrow> (x2 \<ge> (x0 + x1)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. ((x0 - x0) = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 \<le> x1) \<longrightarrow> ((x0 - x1) = (0::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 \<le> x1) \<longrightarrow> ((x0 - x2) \<le> (x1 - x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + x1) - x1) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((x0 + x1) - (x1 + x2)) = (x0 - x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + x1) - x0) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 - x1) - x1) = (x0 - ((2::nat) * x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. ((x0 div (0::nat)) = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::nat. ((x0 mod (0::nat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::nat. (((x0 mod (4::nat)) - (x0 mod (8::nat))) = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((x0 + x1) = (0::nat)) \<longrightarrow> ((x0 \<le> ((x1 + x2) + x0)) \<longrightarrow> (x0 \<le> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::int. ((nat (abs x0)) \<ge> (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::int. ((x0 > (0::int)) \<longrightarrow> ((int (nat (abs x0))) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::int. ((x0 = (7::int)) \<longrightarrow> ((nat (abs x0)) = (7::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::int. (\<forall>x1::int. (((nat (abs (x0 - x1))) < (3::nat)) \<longrightarrow> ((x0 < (5::int)) \<longrightarrow> ((x1 > (15::int)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::int. (((nat x0) = (0::nat)) \<longleftrightarrow> (x0 \<le> (0::int))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::int. (\<forall>x1::int. (((nat (x0 - x1)) = (0::nat)) \<longleftrightarrow> (x0 \<le> x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. (\<forall>x4::nat. (\<forall>x5::nat. (\<forall>x6::nat. (\<forall>x7::nat. (\<forall>x8::nat. (\<forall>x9::nat. (((((((((((x0 - x1) - x2) - x3) - x4) - x5) - x6) - x7) - x8) - x9) = (0::nat)) \<longrightarrow> (x0 \<le> ((((((((x1 + x2) + x3) + x4) + x5) + x6) + x7) + x8) + x9)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. (\<forall>x4::nat. (\<forall>x5::nat. (\<forall>x6::nat. (\<forall>x7::nat. (\<forall>x8::nat. (\<forall>x9::nat. (((((((((((x0 - x1) - x2) - x3) - x4) - x5) - x6) - x7) - x8) - x9) = (0::nat)) \<longrightarrow> (x0 \<le> ((((((((x1 + x2) + x3) + x4) + x5) + x6) + x7) + x8) + x9)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x0::nat. (\<forall>x1::nat. (((((2::nat) * x0) + ((3::nat) * x1)) = (0::nat)) \<longrightarrow> (((2::nat) dvd (((3::nat) * x1) + (1::nat))) \<longrightarrow> False))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>x0::int. (\<forall>x1::int. ((((x0 ^ (1::nat)) - x1) = (0::int)) \<longrightarrow> (x1 = x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x0::nat. (\<forall>x1::nat. ((((x0 ^ (1::nat)) - x1) = (0::nat)) \<longrightarrow> ((x1 \<le> x0) \<longrightarrow> (x1 = x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x0::int. (\<forall>x1::int. ((((x0 ^ (0::nat)) - x1) = (0::int)) \<longrightarrow> (x1 = (1::int)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::nat. (\<forall>x1::nat. ((((x0 ^ (0::nat)) + x1) = (0::nat)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::nat. (\<forall>x1::nat. (x0 = ((x0 + x1) - x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>x0::nat. (\<forall>x1::nat. (x0 = ((x0 + x1) - x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>x0::int. (\<forall>x1::int. (x0 = ((x0 + x1) - x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>x0::nat. (\<forall>x1::nat. (x0 = ((x0 + ((2::nat) ^ x1)) - ((2::nat) ^ x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>x0::nat. (\<forall>x1::nat. (((2::nat) ^ x0) = ((((2::nat) ^ x0) + x1) - x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((x0 + ((2::nat) * x1)) = (0::nat)) \<longrightarrow> ((((x1 + x2) + x1) = (0::nat)) \<longrightarrow> (x0 = x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 ^ x0) = (((x2 ^ x0) + x1) - x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>x0::nat. ((0::nat) \<le> ((2::nat) ^ x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>A0::'a0 set. (\<forall>x1::(nat \<Rightarrow> 'a0). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> A0 else f z = undefined)}) \<longrightarrow> (\<forall>x2::nat. (\<forall>x3::nat. ((x2 \<le> (x3 + (1::nat))) \<longrightarrow> ((x2 > x3) \<longrightarrow> ((x1 x2) = (x1 (x3 + (1::nat))))))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | (rule arg_cong; linarith; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>x0::nat. ((x0 \<le> (2::nat)) \<longrightarrow> ((x0 \<noteq> (0::nat)) \<longrightarrow> ((x0 \<noteq> (1::nat)) \<longrightarrow> ((x0 \<noteq> (2::nat)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>x0::nat. (\<forall>x1::nat. ((((x0 div (2::nat)) + x1) = (3::nat)) \<longrightarrow> ((x0 = (5::nat)) \<longrightarrow> (x1 = (1::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>x0::nat. (\<forall>x1::nat. ((((x0 mod (2::nat)) + x1) = (3::nat)) \<longrightarrow> ((x0 = (5::nat)) \<longrightarrow> (x1 = (2::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = (x1 div (2::nat))) \<longrightarrow> (((x1 mod (2::nat)) = (0::nat)) \<longrightarrow> (x1 = ((2::nat) * x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>x0::nat. ((x0 - (0::nat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
end
