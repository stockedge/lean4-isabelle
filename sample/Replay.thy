theory Replay imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
datatype bridge_data0 = BridgeC0_0 "nat" | BridgeC0_1 bridge_data0 bridge_data0
datatype bridge_data1 = BridgeC1_0 (bridge_field1_0: "nat") (bridge_field1_1: "nat")
lemma l0: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 + x1) = (x1 + x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule add.commute)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 mod x2) = (x1 mod x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x1 * x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longleftrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> (x1 < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 + x2) mod x0) = ((x1 + x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. ((x0 < (100::nat)) \<longrightarrow> ((x0 + (0::nat)) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::nat. x0 < (100::nat) \<longrightarrow> ((x0 + (0::nat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. ((x0 < (150::nat)) \<longrightarrow> ((x0 + (0::nat)) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (x0 \<longrightarrow> (x1 \<longrightarrow> (x2 \<longrightarrow> ((x0 \<and> x1) \<and> (x1 \<and> (x2 \<and> x0)))))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule impI)
  apply (rule conjI)
  apply (rule conjI)
  apply (assumption | simp)
  apply (assumption | simp)
  apply (rule conjI)
  apply (assumption | simp)
  apply (rule conjI)
  apply (assumption | simp)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + x1) > (10::nat)) \<longrightarrow> ((x0 < (5::nat)) \<longrightarrow> ((x1 < (5::nat)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x0::int. (\<forall>x1::int. (\<forall>x2::int. (\<forall>x3::int. (\<forall>x4::int. ((((((((2::int) * x0) + x1) + x2) + x3) + x4) = (4::int)) \<longrightarrow> ((((((x0 + ((2::int) * x1)) + x2) + x3) + x4) = (5::int)) \<longrightarrow> ((((((x0 + x1) + ((2::int) * x2)) + x3) + x4) = (6::int)) \<longrightarrow> ((((((x0 + x1) + x2) + ((2::int) * x3)) + x4) = (7::int)) \<longrightarrow> ((((((x0 + x1) + x2) + x3) + ((2::int) * x4)) = (8::int)) \<longrightarrow> (x4 = (3::int))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>x0::int. (\<forall>x1::int. (\<forall>x2::int. (\<forall>x3::int. (\<forall>x4::int. ((((((((2::int) * x0) + x1) + x2) + x3) + x4) = (4::int)) \<longrightarrow> ((((((x0 + ((2::int) * x1)) + x2) + x3) + x4) = (5::int)) \<longrightarrow> ((((((x0 + x1) + ((2::int) * x2)) + x3) + x4) = (6::int)) \<longrightarrow> ((((((x0 + x1) + x2) + ((2::int) * x3)) + x4) = (7::int)) \<longrightarrow> (((((((x0 + x1) + x2) + x3) + ((2::int) * x4)) = (8::int)) \<or> (x4 = (3::int))) \<longrightarrow> (x4 = (3::int))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x0::int. ((x0 > (0::int)) \<longrightarrow> (((x0 - (2::int)) \<le> (((x0 div (3::int)) + (x0 div (2::int))) + (x0 div (2::int)))) \<and> ((((x0 div (3::int)) + (x0 div (4::int))) + (x0 div (5::int))) \<le> x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x0::int. (((0::int) \<le> (((2::int) * x0) + (1::int))) \<longrightarrow> (((((2::int) * x0) + (1::int)) \<le> (0::int)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + x1) > (10::nat)) \<longrightarrow> ((((2::nat) * x0) < (11::nat)) \<longrightarrow> ((x1 < (5::nat)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::nat. (\<forall>x1::nat. (((((2::nat) * x0) + ((4::nat) * x1)) = (5::nat)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>x0::nat. (\<forall>x1::nat. (((((6::nat) * x0) + ((7::nat) * x1)) = (5::nat)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((((x0 - x1) - x2) = (0::nat)) \<longrightarrow> ((x0 > (x1 + x2)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>x0::nat. (\<forall>x1::nat. ((((x0 div (2::nat)) - (x1 div (3::nat))) < (1::nat)) \<longrightarrow> ((((3::nat) * x0) \<ge> (((2::nat) * x1) + (4::nat))) \<longrightarrow> False))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>x0::nat. ((1::int) < ((((1::int) + (int (x0 + (1::nat)))) + (2::int)) div (2::int))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>x0::nat. (((10000::nat) dvd x0) \<longrightarrow> ((\<not> ((100::nat) dvd x0)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>x0::nat. (((x0 mod (1024::nat)) - (x0 mod (2048::nat))) = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 < x1) \<longrightarrow> (x0 \<le> x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (erule less_imp_le)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 * x1) - (0::nat)) = (x1 * x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>x0::nat. ((max x0 x0) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>x0::int. (((- x0) mod (3::int)) \<ge> (0::int)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>x0::nat. ((Suc x0) \<noteq> (0::nat)))"
  apply (rule allI)
  apply (rule Suc_not_Zero)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<and> x1) \<longrightarrow> (x1 \<and> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule conjI)
  apply (erule conjunct2)
  apply (erule conjunct1)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>x0::(nat \<Rightarrow> bool). ((\<forall>x1::nat. (x0 x1)) \<longrightarrow> (x0 (0::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "((\<lambda>x0::nat. x0) = (\<lambda>x0::nat. x0))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(\<forall>x0::bool. (\<forall>x1::bool. (x0 \<longrightarrow> (x0 \<or> x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule disjI1)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(\<forall>x0::(nat \<Rightarrow> bool). (\<forall>x1::nat. ((x0 x1) \<longrightarrow> (\<exists>x3::nat. (x0 x3)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<or> x1) \<longrightarrow> (x1 \<or> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (erule disjE)
  apply (rule disjI2)
  apply (assumption)
  apply (rule disjI1)
  apply (assumption)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>x1::nat. (\<exists>x2::nat. (x2 = (x0 x1)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule exI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<and> x1) = (x1 \<and> x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(\<forall>x0::bool. ((x0 \<or> (\<not> x0)) = True))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "(\<forall>x0::(nat list). (\<forall>x1::(nat list). ((length (x0 @ x1)) = ((length x0) + (length x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "(\<forall>x0::(nat list). ((x0 @ ([]::nat list)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "(\<forall>x0::nat. ((length (x0 # ([]::nat list))) = (1::nat)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "(\<forall>x0::(nat list). ((rev (rev x0)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "(\<forall>x0::nat. ((x0 ^ (2::nat)) = (x0 * x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "(\<forall>x0::nat. ((Some x0) \<noteq> (None::nat option)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "(\<forall>x0::nat. (((x0 + x0) + (x0 + x0)) = ((x0 + x0) + (x0 + x0))))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "(\<forall>x0::nat. (x0 = x0))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (x1 = x1)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<exists>x2::'a0. x2 \<in> A0 \<and> (x2 = x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (rule conjI[rotated])
  apply (rule refl)
  apply (assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>A2::'a2 set. (\<forall>x3::'a2. x3 \<in> A2 \<longrightarrow> ((x1 = x1) \<and> (x3 = x3))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule conjI)
  apply (rule refl | simp)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "(\<not> (\<forall>A0::'a0 set. (\<exists>x1::'a0. x1 \<in> A0 \<and> True)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 list). x1 \<in> (lists A0) \<longrightarrow> ((x1 @ ([]::'a0 list)) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "(\<forall>A0::'a0 set. (\<forall>A1::'a1 set. (\<forall>x2::('a0 \<Rightarrow> 'a1). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A1 else f z = undefined)}) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<exists>x4::'a1. x4 \<in> A1 \<and> (x4 = (x2 x3)))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (rule conjI[rotated])
  apply (rule refl)
  apply (assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "(\<forall>x0::nat. x0 < (3::nat) \<longrightarrow> ((x0 = (0::nat)) \<or> ((x0 = (1::nat)) \<or> (x0 = (2::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "((0::nat) \<noteq> (1::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "(\<forall>x0::nat. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((BridgeC0_0 x0) \<noteq> (BridgeC0_1 x1 x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "(\<forall>x0::nat. (\<forall>x1::nat. (((BridgeC0_0 x0) = (BridgeC0_0 x1)) \<longrightarrow> (x0 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "(\<forall>x0::bridge_data1. ((BridgeC1_0 (bridge_field1_0 x0) (bridge_field1_1 x0)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(\<forall>x0::nat. (\<forall>x1::nat. ((bridge_field1_0 (BridgeC1_0 x0 x1)) = x0)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>x1::nat. (\<forall>x2::nat. ((x1 = x2) \<longrightarrow> ((x0 x1) = (x0 x2))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule arg_cong)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> ((x1 \<longrightarrow> x0) \<longrightarrow> (x0 \<longleftrightarrow> x1)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule iffI)
  apply (rule mp)
  apply (assumption | simp)
  apply (assumption)
  apply (rule mp)
  apply (assumption | simp)
  apply (assumption)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = x1) \<longrightarrow> (x1 = x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule HOL.sym)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 = x1) \<longrightarrow> ((x1 = x2) \<longrightarrow> (x0 = x2))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule HOL.trans)
  apply (assumption | simp)
  apply (assumption | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 = x1) = True) \<longleftrightarrow> (x0 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "(\<forall>x0::bool. (\<forall>x1::nat. ((if x0 then x1 else x1) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "(\<forall>x0::bool. (\<forall>x2::nat. ((if x0 then x2 else x2) = x2)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "(((((255::nat) mod (2 ^ (8::nat))) + ((1::nat) mod (2 ^ (8::nat)))) mod (2 ^ (8::nat))) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "(\<forall>x0::(nat \<times> bool). (((fst x0), (snd x0)) = x0))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "(\<forall>x0::nat. x0 < 2 ^ (8::nat) \<longrightarrow> (((x0 + ((0::nat) mod (2 ^ (8::nat)))) mod (2 ^ (8::nat))) = x0))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "(\<forall>x0::nat. x0 < 2 ^ (8::nat) \<longrightarrow> (((x0 * ((1::nat) mod (2 ^ (8::nat)))) mod (2 ^ (8::nat))) = x0))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "(\<forall>x0::nat. x0 < 2 ^ (8::nat) \<longrightarrow> (((x0 + (2 ^ (8::nat)) - x0) mod (2 ^ (8::nat))) = ((0::nat) mod (2 ^ (8::nat)))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "(\<forall>x0::nat. ((if (x0 = (0::nat)) then (1::nat) else (1::nat)) = (1::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "(\<forall>x0::nat. ((nat (int x0)) = x0))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
lemma l80: "((nat (- (3::int))) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l80}) then () else error "oracle dependency: l80"\<close>
lemma l81: "((sgn (- (2::int)) * ((5::int) div (abs (- (2::int))))) = (- (2::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l81}) then () else error "oracle dependency: l81"\<close>
lemma l82: "(((- (5::int)) mod (abs (- (2::int)))) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l82}) then () else error "oracle dependency: l82"\<close>
lemma l83: "(((5::int) div (- (2::int))) = (- (3::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l83}) then () else error "oracle dependency: l83"\<close>
lemma l84: "(((5::int) mod (- (2::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l84}) then () else error "oracle dependency: l84"\<close>
lemma l85: "(((- (2::int)) ^ (3::nat)) = (- (8::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l85}) then () else error "oracle dependency: l85"\<close>
lemma l86: "(\<forall>x0::int. ((sgn (0::int) * (x0 div (abs (0::int)))) = (0::int)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l86}) then () else error "oracle dependency: l86"\<close>
lemma l87: "(\<forall>x0::int. ((x0 mod (abs (0::int))) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l87}) then () else error "oracle dependency: l87"\<close>
lemma l88: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((((int x2) ^ (x0 + (1::nat))) + (((int (x0 + (1::nat))) * ((int x2) ^ ((x0 + (1::nat)) - (1::nat)))) * ((int x1) - (int x2)))) \<le> (((int x2) + ((int x1) - (int x2))) ^ (x0 + (1::nat)))) \<longrightarrow> ((((x0 + (1::nat)) * x1) * (x2 ^ x0)) \<le> ((x1 ^ (x0 + (1::nat))) + ((x0 * x2) * (x2 ^ x0))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l88}) then () else error "oracle dependency: l88"\<close>
lemma l89: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((((int x2) ^ (x0 + (1::nat))) + (((int (x0 + (1::nat))) * ((int x2) ^ ((x0 + (1::nat)) - (1::nat)))) * ((int x1) - (int x2)))) \<le> (((int x2) + ((int x1) - (int x2))) ^ (x0 + (1::nat)))) \<longrightarrow> ((((x0 + (1::nat)) * x1) * (x2 ^ x0)) \<le> ((x1 ^ (x0 + (1::nat))) + ((x0 * x2) * (x2 ^ x0))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l89}) then () else error "oracle dependency: l89"\<close>
lemma l90: "((sgn (- (7::int)) * sgn (3::int) * (abs (- (7::int)) div abs (3::int))) = (- (2::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l90}) then () else error "oracle dependency: l90"\<close>
lemma l91: "((sgn (- (7::int)) * (abs (- (7::int)) mod abs (3::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l91}) then () else error "oracle dependency: l91"\<close>
lemma l92: "((sgn (7::int) * (abs (7::int) mod abs (0::int))) = (7::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l92}) then () else error "oracle dependency: l92"\<close>
lemma l93: "((nat (abs (- (7::int)))) = (7::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l93}) then () else error "oracle dependency: l93"\<close>
lemma l94: "((min (3::int) (- (1::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l94}) then () else error "oracle dependency: l94"\<close>
lemma l95: "((max (- (2::int)) (- (1::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l95}) then () else error "oracle dependency: l95"\<close>
lemma l96: "((min (4::nat) (2::nat)) = (2::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l96}) then () else error "oracle dependency: l96"\<close>
lemma l97: "((max (4::nat) (2::nat)) = (4::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l97}) then () else error "oracle dependency: l97"\<close>
lemma l98: "(\<forall>x0::int. ((x0 = x0) = True))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l98}) then () else error "oracle dependency: l98"\<close>
lemma l99: "(\<forall>x0::int. ((x0 < x0) = False))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l99}) then () else error "oracle dependency: l99"\<close>
lemma l100: "(((3::rat) * (2::rat)) = (6::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l100}) then () else error "oracle dependency: l100"\<close>
lemma l101: "(((3::rat) + (2::rat)) = (5::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l101}) then () else error "oracle dependency: l101"\<close>
lemma l102: "(((3::rat) - (2::rat)) = (1::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l102}) then () else error "oracle dependency: l102"\<close>
lemma l103: "(((6::rat) / (2::rat)) = (3::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l103}) then () else error "oracle dependency: l103"\<close>
lemma l104: "(\<forall>x0::rat. ((x0 = ((3::rat) * (2::rat))) \<longrightarrow> (x0 = (6::rat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l104}) then () else error "oracle dependency: l104"\<close>
lemma l105: "((let u = (((128::nat) mod (2 ^ (8::nat)))::nat); m = (2 ^ (8::nat)::nat) in if 2 * u < m then int u else int u - int m) = (- (128::int)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l105}) then () else error "oracle dependency: l105"\<close>
lemma l106: "((2 * ((0::nat) mod (2 ^ (0::nat))) \<ge> (2 ^ (0::nat)::nat)) = False)"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l106}) then () else error "oracle dependency: l106"\<close>
lemma l107: "(((((5::nat) mod (2 ^ (3::nat))) div (2 ^ (2::nat))) mod 2 = (1::nat)) = True)"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l107}) then () else error "oracle dependency: l107"\<close>
lemma l108: "(((3::nat) < (3::nat) \<and> ((((5::nat) mod (2 ^ (3::nat))) div (2 ^ ((3::nat) - 1 - (3::nat)))) mod 2 = (1::nat))) = False)"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l108}) then () else error "oracle dependency: l108"\<close>
lemma l109: "((nat ((let u = (((15::nat) mod (2 ^ (4::nat)))::nat); m = (2 ^ (4::nat)::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ (8::nat)::int))) = ((255::nat) mod (2 ^ (8::nat))))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l109}) then () else error "oracle dependency: l109"\<close>
lemma l110: "((((15::nat) mod (2 ^ (4::nat))) mod (2 ^ (8::nat))) = ((15::nat) mod (2 ^ (8::nat))))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l110}) then () else error "oracle dependency: l110"\<close>
lemma l111: "((((15::nat) mod (2 ^ (4::nat))) mod (2 ^ (2::nat))) = ((3::nat) mod (2 ^ (2::nat))))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l111}) then () else error "oracle dependency: l111"\<close>
lemma l112: "(((((13::nat) mod (2 ^ (4::nat))) div (2 ^ (1::nat))) mod (2 ^ (2::nat))) = ((2::nat) mod (2 ^ (2::nat))))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l112}) then () else error "oracle dependency: l112"\<close>
lemma l113: "((nat ((- (2::int)) mod (2 ^ (4::nat)::int))) = ((14::nat) mod (2 ^ (4::nat))))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l113}) then () else error "oracle dependency: l113"\<close>
lemma l114: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < 2 ^ x0 \<longrightarrow> (x1 = x1)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l114}) then () else error "oracle dependency: l114"\<close>
lemma l115: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ([]::nat list)))) = ((2::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l115}) then () else error "oracle dependency: l115"\<close>
lemma l116: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ([]::nat list)) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l116}) then () else error "oracle dependency: l116"\<close>
lemma l117: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ([]::nat list)))) = ((2::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l117}) then () else error "oracle dependency: l117"\<close>
lemma l118: "(\<forall>x0::nat. (\<forall>x1::(nat list). length x1 = x0 \<longrightarrow> ((length x1) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l118}) then () else error "oracle dependency: l118"\<close>
lemma l119: "(\<forall>x0::nat. (\<forall>x1::(nat list). length x1 = x0 \<longrightarrow> (\<exists>x2::(nat list). length x2 = x0 \<and> (x2 = x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (rule conjI[rotated])
  apply (rule refl)
  apply (assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l119}) then () else error "oracle dependency: l119"\<close>
lemma l120: "((if (2::nat) < length ((1::nat) # ((2::nat) # ([]::nat list))) then Some (((1::nat) # ((2::nat) # ([]::nat list))) ! (2::nat)) else None) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l120}) then () else error "oracle dependency: l120"\<close>
lemma l121: "((((1::nat) # ((2::nat) # ([]::nat list))) ! (1::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l121}) then () else error "oracle dependency: l121"\<close>
lemma l122: "((list_update ((1::nat) # ((2::nat) # ([]::nat list))) (1::nat) (Suc (((1::nat) # ((2::nat) # ([]::nat list))) ! (1::nat)))) = ((1::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l122}) then () else error "oracle dependency: l122"\<close>
lemma l123: "((list_update ((1::nat) # ((2::nat) # ([]::nat list))) (3::nat) (Suc (((1::nat) # ((2::nat) # ([]::nat list))) ! (3::nat)))) = ((1::nat) # ((2::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l123}) then () else error "oracle dependency: l123"\<close>
lemma l124: "((drop (1::nat) (take (5::nat) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))) = ((2::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l124}) then () else error "oracle dependency: l124"\<close>
lemma l125: "(\<forall>x0::(nat list). ((length (x0 @ [(3::nat)])) = ((length x0) + (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l125}) then () else error "oracle dependency: l125"\<close>
lemma l126: "((length ([12354,128512]::nat list)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l126}) then () else error "oracle dependency: l126"\<close>
lemma l127: "(([101,769]::nat list) \<noteq> ([233]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l127}) then () else error "oracle dependency: l127"\<close>
lemma l128: "((([12354]::nat list) @ [(128512::nat)]) = ([12354,128512]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l128}) then () else error "oracle dependency: l128"\<close>
lemma l129: "((([]::nat list) = []) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l129}) then () else error "oracle dependency: l129"\<close>
lemma l130: "((([128512]::nat list) = ([12354]::nat list)) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l130}) then () else error "oracle dependency: l130"\<close>
lemma l131: "(\<forall>x0::(nat list). x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) \<longrightarrow> ((x0 @ ([]::nat list)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l131}) then () else error "oracle dependency: l131"\<close>
lemma l132: "(\<forall>x0::nat. x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} \<longrightarrow> (x0 = x0))"
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l132}) then () else error "oracle dependency: l132"\<close>
lemma l133: "((([97,98,99]::nat list) @ ([100,101,102]::nat list)) = ([97,98,99,100,101,102]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l133}) then () else error "oracle dependency: l133"\<close>
lemma l134: "True"
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l134}) then () else error "oracle dependency: l134"\<close>
lemma l135: "(\<forall>x0::nat. (\<forall>x1::nat. (x1 < x0) \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l135}) then () else error "oracle dependency: l135"\<close>
lemma l136: "(\<not> (\<exists>x0::nat. (x0 < (0::nat)) \<and> True))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l136}) then () else error "oracle dependency: l136"\<close>
lemma l137: "(\<forall>x0::(nat \<Rightarrow> bool). (\<forall>x1::nat. (x0 x1) \<longrightarrow> (\<forall>x2::nat. (x0 x2) \<longrightarrow> ((x1 = x2) \<longrightarrow> (x1 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l137}) then () else error "oracle dependency: l137"\<close>
lemma l138: "(\<forall>x0::nat. (\<forall>x1::nat. (x1 < x0 \<and> (x1 \<noteq> (0::nat))) \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l138}) then () else error "oracle dependency: l138"\<close>
lemma l139: "(\<forall>x0::nat. (((0::nat) < x0) \<longrightarrow> ((0::nat) = (0::nat))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l139}) then () else error "oracle dependency: l139"\<close>
lemma l140: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 < x0) \<and> ((0::nat) < x1)) \<longrightarrow> ((0::nat) < x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l140}) then () else error "oracle dependency: l140"\<close>
lemma l141: "(\<forall>x0::nat. (\<forall>x1::nat. (x1 < x0) \<longrightarrow> (\<exists>x2::nat. (x2 < x0) \<and> (x2 = x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (rule conjI[rotated])
  apply (rule refl)
  apply (assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l141}) then () else error "oracle dependency: l141"\<close>
lemma l142: "(\<forall>x0::int. ((x0 < (0::int)) \<and> (x0 > (0::int))) \<longrightarrow> False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l142}) then () else error "oracle dependency: l142"\<close>
lemma l143: "(\<forall>x0::int. (\<forall>x1::int. ((x0 < x1) \<longrightarrow> (\<forall>x3::int. ((x1 \<le> x3) \<and> (x3 \<le> x0)) \<longrightarrow> False))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l143}) then () else error "oracle dependency: l143"\<close>
lemma l144: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (x1 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l144}) then () else error "oracle dependency: l144"\<close>
lemma l145: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::(nat \<Rightarrow> nat). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> ((x1 = x2) \<longrightarrow> ((x3 x1) = (x3 x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l145}) then () else error "oracle dependency: l145"\<close>
lemma l146: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::(nat \<Rightarrow> nat). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> ((x1 = x2) \<longrightarrow> ((x3 x1) = (x3 x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l146}) then () else error "oracle dependency: l146"\<close>
lemma l147: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::(nat \<Rightarrow> nat). (\<forall>z2_0::nat. (if z2_0 < (x0 + (1::nat)) then True else (x2 z2_0) = undefined)) \<longrightarrow> ((x2 (Suc x1)) = (if ((x1 + (1::nat)) < (x0 + (1::nat))) then (x2 (x1 + (1::nat))) else (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l147}) then () else error "oracle dependency: l147"\<close>
lemma l148: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::(nat \<Rightarrow> nat). (\<forall>z2_0::nat. (if z2_0 < x0 then True else (x2 z2_0) = undefined)) \<longrightarrow> (((min x1 (x0 - (1::nat))) < x0) \<longrightarrow> ((x2 (min x1 (x0 - (1::nat)))) = (x2 x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l148}) then () else error "oracle dependency: l148"\<close>
lemma l149: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>z0_0::nat. (x0 z0_0) < (z0_0 + (1::nat))) \<longrightarrow> (\<forall>x1::nat. ((x0 x1) < (x1 + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l149}) then () else error "oracle dependency: l149"\<close>
lemma l150: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>z0_0::nat. (if z0_0 < (0::nat) then True else (x0 z0_0) = undefined)) \<longrightarrow> (\<forall>x1::(nat \<Rightarrow> nat). (\<forall>z1_0::nat. (if z1_0 < (0::nat) then True else (x1 z1_0) = undefined)) \<longrightarrow> (x0 = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l150}) then () else error "oracle dependency: l150"\<close>
lemma l151: "((\<lambda>x0::nat. if x0 < (2::nat) then x0 else undefined) = (\<lambda>x0::nat. if x0 < (2::nat) then x0 else undefined))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l151}) then () else error "oracle dependency: l151"\<close>
lemma l152: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((x0 * (2 ^ x1)), (x0 div (2 ^ x1)))))) = ((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((x0 * (2 ^ x1)), (x0 div (2 ^ x1)))))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l152}) then () else error "oracle dependency: l152"\<close>
lemma l153: "(\<forall>x0::nat. x0 < 2 ^ (4::nat) \<longrightarrow> (\<forall>x1::nat. x1 < 2 ^ (4::nat) \<longrightarrow> (((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), (((2 ^ (4::nat)) - 1 - x0), ((((2 ^ (4::nat)) - x1) mod (2 ^ (4::nat))), (x0 = x1)))))) = ((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), (((2 ^ (4::nat)) - 1 - x0), ((((2 ^ (4::nat)) - x1) mod (2 ^ (4::nat))), (x0 = x1)))))))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l153}) then () else error "oracle dependency: l153"\<close>
lemma l154: "((((((3::nat) mod (2 ^ (4::nat))) * (2 ^ ((5::nat) mod (2 ^ (3::nat))))) mod (2 ^ (4::nat))), ((((12::nat) mod (2 ^ (4::nat))) div (2 ^ ((2::nat) mod (2 ^ (3::nat))))), (((((9::nat) mod (2 ^ (4::nat))) * (2 ^ (1::nat))) mod (2 ^ (4::nat))), (((15::nat) mod (2 ^ (4::nat))) div (2 ^ (4::nat)))))) = ((0::nat), ((3::nat), ((2::nat), (0::nat)))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l154}) then () else error "oracle dependency: l154"\<close>
lemma l155: "(\<forall>x0::nat. (\<forall>x1::(nat \<times> nat). ((fst x1) < x0 \<and> (snd x1) < 2 ^ (5::nat)) \<longrightarrow> ((fst x1) < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l155}) then () else error "oracle dependency: l155"\<close>
lemma l156: "(\<forall>x0::nat. (\<forall>x1::(((nat \<times> nat) option) list). (\<forall>z1_0::((nat \<times> nat) option). z1_0 \<in> set x1 \<longrightarrow> (\<forall>z1_1::(nat \<times> nat). z1_0 = Some z1_1 \<longrightarrow> (fst z1_1) < x0)) \<longrightarrow> ((rev (rev x1)) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l156}) then () else error "oracle dependency: l156"\<close>
lemma l157: "(\<forall>x0::(nat \<times> nat). (snd x0) < (0::nat) \<longrightarrow> False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l157}) then () else error "oracle dependency: l157"\<close>
lemma l158: "(\<forall>x0::nat. (\<forall>x1::(nat list). ((\<forall>z1_0::nat. z1_0 \<in> set x1 \<longrightarrow> z1_0 < 2 ^ x0) \<and> length x1 = (3::nat)) \<longrightarrow> ((length x1) = (3::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l158}) then () else error "oracle dependency: l158"\<close>
lemma l159: "(\<forall>x0::nat. (([]::nat list) = ([]::nat list)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l159}) then () else error "oracle dependency: l159"\<close>
lemma l160: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::(nat list). (\<forall>z2_0::nat. z2_0 \<in> set x2 \<longrightarrow> z2_0 < x0) \<longrightarrow> ((x1 \<in> set (rev x2)) \<longleftrightarrow> (x1 \<in> set x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l160}) then () else error "oracle dependency: l160"\<close>
lemma l161: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::('a0 list). x2 \<in> (lists A0) \<longrightarrow> ((x1 \<in> set x2) \<longleftrightarrow> (x1 \<in> set x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l161}) then () else error "oracle dependency: l161"\<close>
lemma l162: "(\<forall>x0::nat. (\<not> (x0 \<in> set ([]::nat list))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l162}) then () else error "oracle dependency: l162"\<close>
lemma l163: "(((((255::nat) mod (2 ^ 8::nat)) + ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) = ((0::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l163}) then () else error "oracle dependency: l163"\<close>
lemma l164: "(((((0::nat) mod (2 ^ 16::nat)) + (2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) = ((65535::nat) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l164}) then () else error "oracle dependency: l164"\<close>
lemma l165: "((nat ((let u = ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l165}) then () else error "oracle dependency: l165"\<close>
lemma l166: "((let u = (((((127::nat) mod (2 ^ 8::nat)) + ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) < (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l166}) then () else error "oracle dependency: l166"\<close>
lemma l167: "(\<forall>x0::nat. x0 < 2 ^ 64 \<longrightarrow> (x0 < ((2::nat) ^ (64::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l167}) then () else error "oracle dependency: l167"\<close>
lemma l168: "((((((300::nat) mod (2 ^ 32::nat)) * ((2::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) mod (2 ^ 8)) = ((88::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l168}) then () else error "oracle dependency: l168"\<close>
lemma l169: "((nat (abs (let u = ((2 ^ 7::nat)::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 8::nat)) = (2 ^ 7::nat))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l169}) then () else error "oracle dependency: l169"\<close>
lemma l170: "((nat (abs (let u = ((2 ^ 15::nat)::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 16::nat)) = (2 ^ 15::nat))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l170}) then () else error "oracle dependency: l170"\<close>
lemma l171: "((nat (abs (let u = ((2 ^ 31::nat)::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 32::nat)) = (2 ^ 31::nat))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l171}) then () else error "oracle dependency: l171"\<close>
lemma l172: "((nat (abs (let u = ((2 ^ 63::nat)::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 64::nat)) = (2 ^ 63::nat))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l172}) then () else error "oracle dependency: l172"\<close>
lemma l173: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l173}) then () else error "oracle dependency: l173"\<close>
lemma l174: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l174}) then () else error "oracle dependency: l174"\<close>
lemma l175: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l175}) then () else error "oracle dependency: l175"\<close>
lemma l176: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l176}) then () else error "oracle dependency: l176"\<close>
lemma l177: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l177}) then () else error "oracle dependency: l177"\<close>
lemma l178: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l178}) then () else error "oracle dependency: l178"\<close>
lemma l179: "((((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l179}) then () else error "oracle dependency: l179"\<close>
lemma l180: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l180}) then () else error "oracle dependency: l180"\<close>
lemma l181: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l181}) then () else error "oracle dependency: l181"\<close>
lemma l182: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l182}) then () else error "oracle dependency: l182"\<close>
lemma l183: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l183}) then () else error "oracle dependency: l183"\<close>
lemma l184: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l184}) then () else error "oracle dependency: l184"\<close>
lemma l185: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l185}) then () else error "oracle dependency: l185"\<close>
lemma l186: "((((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l186}) then () else error "oracle dependency: l186"\<close>
lemma l187: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l187}) then () else error "oracle dependency: l187"\<close>
lemma l188: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l188}) then () else error "oracle dependency: l188"\<close>
lemma l189: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l189}) then () else error "oracle dependency: l189"\<close>
lemma l190: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l190}) then () else error "oracle dependency: l190"\<close>
lemma l191: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l191}) then () else error "oracle dependency: l191"\<close>
lemma l192: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l192}) then () else error "oracle dependency: l192"\<close>
lemma l193: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l193}) then () else error "oracle dependency: l193"\<close>
lemma l194: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l194}) then () else error "oracle dependency: l194"\<close>
lemma l195: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l195}) then () else error "oracle dependency: l195"\<close>
lemma l196: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l196}) then () else error "oracle dependency: l196"\<close>
lemma l197: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l197}) then () else error "oracle dependency: l197"\<close>
lemma l198: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l198}) then () else error "oracle dependency: l198"\<close>
lemma l199: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l199}) then () else error "oracle dependency: l199"\<close>
lemma l200: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))"
  unfolding Let_def
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l200}) then () else error "oracle dependency: l200"\<close>
lemma l201: "(((((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat))) \<or> ((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) \<and> ((((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat))) \<or> ((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l201}) then () else error "oracle dependency: l201"\<close>
lemma l202: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))) \<and> (((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l202}) then () else error "oracle dependency: l202"\<close>
lemma l203: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))) \<and> (((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l203}) then () else error "oracle dependency: l203"\<close>
lemma l204: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l204}) then () else error "oracle dependency: l204"\<close>
lemma l205: "(((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat))) \<or> ((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) \<and> ((((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat))) \<or> ((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l205}) then () else error "oracle dependency: l205"\<close>
lemma l206: "(((\<forall>x0::nat. x0 < 2 ^ 32 \<longrightarrow> (x0 < (2 ^ 32::nat)))) \<and> ((\<forall>x0::nat. x0 < 2 ^ 64 \<longrightarrow> (x0 < (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l206}) then () else error "oracle dependency: l206"\<close>
lemma l207: "(((((32::nat) = (32::nat)) \<or> ((32::nat) = (64::nat)))) \<and> ((((64::nat) = (32::nat)) \<or> ((64::nat) = (64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l207}) then () else error "oracle dependency: l207"\<close>
lemma l208: "(((42::nat) mod (2 ^ 8::nat)) = ((42::nat) mod (2 ^ 8::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l208}) then () else error "oracle dependency: l208"\<close>
lemma l209: "(((42::nat) mod (2 ^ 16::nat)) = ((42::nat) mod (2 ^ 16::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l209}) then () else error "oracle dependency: l209"\<close>
lemma l210: "(((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l210}) then () else error "oracle dependency: l210"\<close>
lemma l211: "(((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l211}) then () else error "oracle dependency: l211"\<close>
lemma l212: "(((((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))) \<and> ((((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l212}) then () else error "oracle dependency: l212"\<close>
lemma l213: "(((42::nat) mod (2 ^ 8::nat)) = ((42::nat) mod (2 ^ (8::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l213}) then () else error "oracle dependency: l213"\<close>
lemma l214: "(((42::nat) mod (2 ^ 16::nat)) = ((42::nat) mod (2 ^ (16::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l214}) then () else error "oracle dependency: l214"\<close>
lemma l215: "(((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ (32::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l215}) then () else error "oracle dependency: l215"\<close>
lemma l216: "(((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ (64::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l216}) then () else error "oracle dependency: l216"\<close>
lemma l217: "(((((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ (32::nat))))) \<and> ((((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ (64::nat))))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l217}) then () else error "oracle dependency: l217"\<close>
lemma l218: "(((42::nat) mod (2 ^ (8::nat))) = ((42::nat) mod (2 ^ 8::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l218}) then () else error "oracle dependency: l218"\<close>
lemma l219: "(((42::nat) mod (2 ^ (16::nat))) = ((42::nat) mod (2 ^ 16::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l219}) then () else error "oracle dependency: l219"\<close>
lemma l220: "(((42::nat) mod (2 ^ (32::nat))) = ((42::nat) mod (2 ^ 32::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l220}) then () else error "oracle dependency: l220"\<close>
lemma l221: "(((42::nat) mod (2 ^ (64::nat))) = ((42::nat) mod (2 ^ 64::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l221}) then () else error "oracle dependency: l221"\<close>
lemma l222: "(((((42::nat) mod (2 ^ (32::nat))) = ((42::nat) mod (2 ^ 32::nat)))) \<and> ((((42::nat) mod (2 ^ (64::nat))) = ((42::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l222}) then () else error "oracle dependency: l222"\<close>
lemma l223: "((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) = ((255::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l223}) then () else error "oracle dependency: l223"\<close>
lemma l224: "((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) = ((255::nat) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l224}) then () else error "oracle dependency: l224"\<close>
lemma l225: "((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) = ((65535::nat) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l225}) then () else error "oracle dependency: l225"\<close>
lemma l226: "((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) = ((65535::nat) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l226}) then () else error "oracle dependency: l226"\<close>
lemma l227: "((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((4294967295::nat) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l227}) then () else error "oracle dependency: l227"\<close>
lemma l228: "((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((4294967295::nat) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l228}) then () else error "oracle dependency: l228"\<close>
lemma l229: "((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l229}) then () else error "oracle dependency: l229"\<close>
lemma l230: "((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l230}) then () else error "oracle dependency: l230"\<close>
lemma l231: "((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((18446744073709551615::nat) mod (2 ^ 32::nat)))) \<and> (((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l231}) then () else error "oracle dependency: l231"\<close>
lemma l232: "((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((18446744073709551615::nat) mod (2 ^ 32::nat)))) \<and> (((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l232}) then () else error "oracle dependency: l232"\<close>
lemma l233: "(((42::nat) mod (2 ^ 8::nat)) = ((42::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l233}) then () else error "oracle dependency: l233"\<close>
lemma l234: "(((42::nat) mod (2 ^ 16::nat)) = ((42::nat) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l234}) then () else error "oracle dependency: l234"\<close>
lemma l235: "(((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l235}) then () else error "oracle dependency: l235"\<close>
lemma l236: "(((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l236}) then () else error "oracle dependency: l236"\<close>
lemma l237: "(((((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))) \<and> ((((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l237}) then () else error "oracle dependency: l237"\<close>
lemma l238: "(((nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * sgn (let u = (((3::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) div abs (let u = (((3::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int))), (nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod abs (let u = (((3::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int)))) = ((((2 ^ 8::nat) - ((2::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)), (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l238}) then () else error "oracle dependency: l238"\<close>
lemma l239: "(((nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * sgn (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) div abs (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int))), (nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod abs (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int)))) = (((0::nat) mod (2 ^ 8::nat)), (((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l239}) then () else error "oracle dependency: l239"\<close>
lemma l240: "(((nat (((let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) div (2 ^ ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) mod 8))) mod (2 ^ 8::int))), (((((1::nat) mod (2 ^ 8::nat)) * (2 ^ (((9::nat) mod (2 ^ 8::nat)) mod 8))) mod (2 ^ 8::nat)), (((12::nat) mod (2 ^ 8::nat)) div (2 ^ (((10::nat) mod (2 ^ 8::nat)) mod 8))))) = ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)), (((2::nat) mod (2 ^ 8::nat)), ((3::nat) mod (2 ^ 8::nat)))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l240}) then () else error "oracle dependency: l240"\<close>
lemma l241: "(\<forall>x0::nat. x0 < 2 ^ 16 \<longrightarrow> (\<forall>x1::nat. x1 < 2 ^ 16 \<longrightarrow> (((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((2 ^ 16::nat) - 1 - x0)))) = ((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((2 ^ 16::nat) - 1 - x0)))))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l241}) then () else error "oracle dependency: l241"\<close>
lemma l242: "(((((13::nat) mod (2 ^ (8::nat))) div ((5::nat) mod (2 ^ (8::nat)))), ((((13::nat) mod (2 ^ (8::nat))) mod ((5::nat) mod (2 ^ (8::nat)))), ((((7::nat) mod (2 ^ 32::nat)) div ((0::nat) mod (2 ^ 32::nat))), (((7::nat) mod (2 ^ 32::nat)) mod ((0::nat) mod (2 ^ 32::nat)))))) = (((2::nat) mod (2 ^ (8::nat))), (((3::nat) mod (2 ^ (8::nat))), (((0::nat) mod (2 ^ 32::nat)), ((7::nat) mod (2 ^ 32::nat))))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l242}) then () else error "oracle dependency: l242"\<close>
lemma l243: "(((10::nat) mod (3::nat)) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l243}) then () else error "oracle dependency: l243"\<close>
end
