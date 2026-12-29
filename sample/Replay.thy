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
lemma l1: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 mod x2) = (x1 mod x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l2: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 * x2) mod x0) = ((x1 * x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l3: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 \<le> x2) \<longleftrightarrow> (x1 \<le> x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 < x2) \<longleftrightarrow> (x1 < x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l5: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (((x1 + x2) mod x0) = ((x1 + x2) mod x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l6: "(\<forall>x0::nat. ((x0 < (100::nat)) \<longrightarrow> ((x0 + (0::nat)) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l7: "(\<forall>x0::nat. x0 < (100::nat) \<longrightarrow> ((x0 + (0::nat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l8: "(\<forall>x0::nat. ((x0 < (150::nat)) \<longrightarrow> ((x0 + (0::nat)) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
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
lemma l10: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l11: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l12: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l13: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l14: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l15: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l16: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l17: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l18: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption | simp)
  done
lemma l19: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + x1) > (10::nat)) \<longrightarrow> ((x0 < (5::nat)) \<longrightarrow> ((x1 < (5::nat)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l20: "(\<forall>x0::int. (\<forall>x1::int. (\<forall>x2::int. (\<forall>x3::int. (\<forall>x4::int. ((((((((2::int) * x0) + x1) + x2) + x3) + x4) = (4::int)) \<longrightarrow> ((((((x0 + ((2::int) * x1)) + x2) + x3) + x4) = (5::int)) \<longrightarrow> ((((((x0 + x1) + ((2::int) * x2)) + x3) + x4) = (6::int)) \<longrightarrow> ((((((x0 + x1) + x2) + ((2::int) * x3)) + x4) = (7::int)) \<longrightarrow> ((((((x0 + x1) + x2) + x3) + ((2::int) * x4)) = (8::int)) \<longrightarrow> (x4 = (3::int))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l21: "(\<forall>x0::int. (\<forall>x1::int. (\<forall>x2::int. (\<forall>x3::int. (\<forall>x4::int. ((((((((2::int) * x0) + x1) + x2) + x3) + x4) = (4::int)) \<longrightarrow> ((((((x0 + ((2::int) * x1)) + x2) + x3) + x4) = (5::int)) \<longrightarrow> ((((((x0 + x1) + ((2::int) * x2)) + x3) + x4) = (6::int)) \<longrightarrow> ((((((x0 + x1) + x2) + ((2::int) * x3)) + x4) = (7::int)) \<longrightarrow> (((((((x0 + x1) + x2) + x3) + ((2::int) * x4)) = (8::int)) \<or> (x4 = (3::int))) \<longrightarrow> (x4 = (3::int))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l22: "(\<forall>x0::int. ((x0 > (0::int)) \<longrightarrow> (((x0 - (2::int)) \<le> (((x0 div (3::int)) + (x0 div (2::int))) + (x0 div (2::int)))) \<and> ((((x0 div (3::int)) + (x0 div (4::int))) + (x0 div (5::int))) \<le> x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l23: "(\<forall>x0::int. (((0::int) \<le> (((2::int) * x0) + (1::int))) \<longrightarrow> (((((2::int) * x0) + (1::int)) \<le> (0::int)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l24: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + x1) > (10::nat)) \<longrightarrow> ((((2::nat) * x0) < (11::nat)) \<longrightarrow> ((x1 < (5::nat)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l25: "(\<forall>x0::nat. (\<forall>x1::nat. (((((2::nat) * x0) + ((4::nat) * x1)) = (5::nat)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l26: "(\<forall>x0::nat. (\<forall>x1::nat. (((((6::nat) * x0) + ((7::nat) * x1)) = (5::nat)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l27: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((((x0 - x1) - x2) = (0::nat)) \<longrightarrow> ((x0 > (x1 + x2)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l28: "(\<forall>x0::nat. (\<forall>x1::nat. ((((x0 div (2::nat)) - (x1 div (3::nat))) < (1::nat)) \<longrightarrow> ((((3::nat) * x0) \<ge> (((2::nat) * x1) + (4::nat))) \<longrightarrow> False))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l29: "(\<forall>x0::nat. ((1::int) < ((((1::int) + (int (x0 + (1::nat)))) + (2::int)) div (2::int))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
lemma l30: "(\<forall>x0::nat. (((10000::nat) dvd x0) \<longrightarrow> ((\<not> ((100::nat) dvd x0)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l31: "(\<forall>x0::nat. (((x0 mod (1024::nat)) - (x0 mod (2048::nat))) = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l32: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 < x1) \<longrightarrow> (x0 \<le> x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (erule less_imp_le)
  done
lemma l33: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 * x1) - (0::nat)) = (x1 * x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l34: "(\<forall>x0::nat. ((max x0 x0) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l35: "(\<forall>x0::int. (((- x0) mod (3::int)) \<ge> (0::int)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l36: "(\<forall>x0::nat. ((Suc x0) \<noteq> (0::nat)))"
  apply (rule allI)
  apply (rule Suc_not_Zero)
  done
lemma l37: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<and> x1) \<longrightarrow> (x1 \<and> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule conjI)
  apply (erule conjunct2)
  apply (erule conjunct1)
  done
lemma l38: "(\<forall>x0::(nat \<Rightarrow> bool). ((\<forall>x1::nat. (x0 x1)) \<longrightarrow> (x0 (0::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l39: "((\<lambda>x0::nat. x0) = (\<lambda>x0::nat. x0))"
  apply (rule refl | simp)
  done
lemma l40: "(\<forall>x0::bool. (\<forall>x1::bool. (x0 \<longrightarrow> (x0 \<or> x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule disjI1)
  apply (assumption | simp)
  done
lemma l41: "(\<forall>x0::(nat \<Rightarrow> bool). (\<forall>x1::nat. ((x0 x1) \<longrightarrow> (\<exists>x3::nat. (x0 x3)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (assumption | simp)
  done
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
lemma l43: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>x1::nat. (\<exists>x2::nat. (x2 = (x0 x1)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule exI)
  apply (rule refl | simp)
  done
lemma l44: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<and> x1) = (x1 \<and> x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l45: "(\<forall>x0::bool. ((x0 \<or> (\<not> x0)) = True))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l46: "(\<forall>x0::(nat list). (\<forall>x1::(nat list). ((length (x0 @ x1)) = ((length x0) + (length x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l47: "(\<forall>x0::(nat list). ((x0 @ ([]::nat list)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l48: "(\<forall>x0::nat. ((length (x0 # ([]::nat list))) = (1::nat)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l49: "(\<forall>x0::(nat list). ((rev (rev x0)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l50: "(\<forall>x0::nat. ((x0 ^ (2::nat)) = (x0 * x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l51: "(\<forall>x0::nat. ((Some x0) \<noteq> (None::nat option)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l52: "(\<forall>x0::nat. (((x0 + x0) + (x0 + x0)) = ((x0 + x0) + (x0 + x0))))"
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l53: "(\<forall>x0::nat. (x0 = x0))"
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l54: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (x1 = x1)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
lemma l55: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<exists>x2::'a0. x2 \<in> A0 \<and> (x2 = x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (rule conjI[rotated])
  apply (rule refl)
  apply (assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
  done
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
lemma l57: "(\<not> (\<forall>A0::'a0 set. (\<exists>x1::'a0. x1 \<in> A0 \<and> True)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l58: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 list). x1 \<in> (lists A0) \<longrightarrow> ((x1 @ ([]::'a0 list)) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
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
lemma l60: "(\<forall>x0::nat. x0 < (3::nat) \<longrightarrow> ((x0 = (0::nat)) \<or> ((x0 = (1::nat)) \<or> (x0 = (2::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l61: "((0::nat) \<noteq> (1::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l62: "(\<forall>x0::nat. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((BridgeC0_0 x0) \<noteq> (BridgeC0_1 x1 x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l63: "(\<forall>x0::nat. (\<forall>x1::nat. (((BridgeC0_0 x0) = (BridgeC0_0 x1)) \<longrightarrow> (x0 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l64: "(\<forall>x0::bridge_data1. ((BridgeC1_0 (bridge_field1_0 x0) (bridge_field1_1 x0)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l65: "(\<forall>x0::nat. (\<forall>x1::nat. ((bridge_field1_0 (BridgeC1_0 x0 x1)) = x0)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l66: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>x1::nat. (\<forall>x2::nat. ((x1 = x2) \<longrightarrow> ((x0 x1) = (x0 x2))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule arg_cong)
  apply (assumption | simp)
  done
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
lemma l68: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = x1) \<longrightarrow> (x1 = x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule HOL.sym)
  apply (assumption | simp)
  done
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
lemma l70: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 = x1) = True) \<longleftrightarrow> (x0 = x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l71: "(\<forall>x0::bool. (\<forall>x1::nat. ((if x0 then x1 else x1) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l72: "(\<forall>x0::bool. (\<forall>x2::nat. ((if x0 then x2 else x2) = x2)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l73: "(((((255::nat) mod (2 ^ (8::nat))) + ((1::nat) mod (2 ^ (8::nat)))) mod (2 ^ (8::nat))) = (0::nat))"
  apply (rule refl | simp)
  done
lemma l74: "(\<forall>x0::(nat \<times> bool). (((fst x0), (snd x0)) = x0))"
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l75: "(\<forall>x0::nat. x0 < 2 ^ (8::nat) \<longrightarrow> (((x0 + ((0::nat) mod (2 ^ (8::nat)))) mod (2 ^ (8::nat))) = x0))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l76: "(\<forall>x0::nat. x0 < 2 ^ (8::nat) \<longrightarrow> (((x0 * ((1::nat) mod (2 ^ (8::nat)))) mod (2 ^ (8::nat))) = x0))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l77: "(\<forall>x0::nat. x0 < 2 ^ (8::nat) \<longrightarrow> (((x0 + (2 ^ (8::nat)) - x0) mod (2 ^ (8::nat))) = ((0::nat) mod (2 ^ (8::nat)))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l78: "(\<forall>x0::nat. ((if (x0 = (0::nat)) then (1::nat) else (1::nat)) = (1::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l79: "(\<forall>x0::nat. ((nat (int x0)) = x0))"
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l80: "((nat (- (3::int))) = (0::nat))"
  apply (rule refl | simp)
  done
lemma l81: "((sgn (- (2::int)) * ((5::int) div (abs (- (2::int))))) = (- (2::int)))"
  apply (rule refl | simp)
  done
lemma l82: "(((- (5::int)) mod (abs (- (2::int)))) = (1::int))"
  apply (rule refl | simp)
  done
lemma l83: "(((5::int) div (- (2::int))) = (- (3::int)))"
  apply (rule refl | simp)
  done
lemma l84: "(((5::int) mod (- (2::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
lemma l85: "(((- (2::int)) ^ (3::nat)) = (- (8::int)))"
  apply (rule refl | simp)
  done
lemma l86: "(\<forall>x0::int. ((sgn (0::int) * (x0 div (abs (0::int)))) = (0::int)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l87: "(\<forall>x0::int. ((x0 mod (abs (0::int))) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l88: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((((int x2) ^ (x0 + (1::nat))) + (((int (x0 + (1::nat))) * ((int x2) ^ ((x0 + (1::nat)) - (1::nat)))) * ((int x1) - (int x2)))) \<le> (((int x2) + ((int x1) - (int x2))) ^ (x0 + (1::nat)))) \<longrightarrow> ((((x0 + (1::nat)) * x1) * (x2 ^ x0)) \<le> ((x1 ^ (x0 + (1::nat))) + ((x0 * x2) * (x2 ^ x0))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
lemma l89: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((((int x2) ^ (x0 + (1::nat))) + (((int (x0 + (1::nat))) * ((int x2) ^ ((x0 + (1::nat)) - (1::nat)))) * ((int x1) - (int x2)))) \<le> (((int x2) + ((int x1) - (int x2))) ^ (x0 + (1::nat)))) \<longrightarrow> ((((x0 + (1::nat)) * x1) * (x2 ^ x0)) \<le> ((x1 ^ (x0 + (1::nat))) + ((x0 * x2) * (x2 ^ x0))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
lemma l90: "((sgn (- (7::int)) * sgn (3::int) * (abs (- (7::int)) div abs (3::int))) = (- (2::int)))"
  apply (rule refl | simp)
  done
lemma l91: "((sgn (- (7::int)) * (abs (- (7::int)) mod abs (3::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
lemma l92: "((sgn (7::int) * (abs (7::int) mod abs (0::int))) = (7::int))"
  apply (rule refl | simp)
  done
lemma l93: "((nat (abs (- (7::int)))) = (7::nat))"
  apply (rule refl | simp)
  done
lemma l94: "((min (3::int) (- (1::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
lemma l95: "((max (- (2::int)) (- (1::int))) = (- (1::int)))"
  apply (rule refl | simp)
  done
lemma l96: "((min (4::nat) (2::nat)) = (2::nat))"
  apply (rule refl | simp)
  done
lemma l97: "((max (4::nat) (2::nat)) = (4::nat))"
  apply (rule refl | simp)
  done
lemma l98: "(\<forall>x0::int. ((x0 = x0) = True))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l99: "(\<forall>x0::int. ((x0 < x0) = False))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l100: "(((3::rat) * (2::rat)) = (6::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l101: "(((3::rat) + (2::rat)) = (5::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l102: "(((3::rat) - (2::rat)) = (1::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l103: "(((6::rat) / (2::rat)) = (3::rat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l104: "(\<forall>x0::rat. ((x0 = ((3::rat) * (2::rat))) \<longrightarrow> (x0 = (6::rat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l105: "((let u = (((128::nat) mod (2 ^ (8::nat)))::nat); m = (2 ^ (8::nat)::nat) in if 2 * u < m then int u else int u - int m) = (- (128::int)))"
  apply (rule refl | simp)
  done
lemma l106: "((2 * ((0::nat) mod (2 ^ (0::nat))) \<ge> (2 ^ (0::nat)::nat)) = False)"
  apply (rule refl | simp)
  done
lemma l107: "(((((5::nat) mod (2 ^ (3::nat))) div (2 ^ (2::nat))) mod 2 = (1::nat)) = True)"
  apply (rule refl | simp)
  done
lemma l108: "(((3::nat) < (3::nat) \<and> ((((5::nat) mod (2 ^ (3::nat))) div (2 ^ ((3::nat) - 1 - (3::nat)))) mod 2 = (1::nat))) = False)"
  apply (rule refl | simp)
  done
lemma l109: "((nat ((let u = (((15::nat) mod (2 ^ (4::nat)))::nat); m = (2 ^ (4::nat)::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ (8::nat)::int))) = ((255::nat) mod (2 ^ (8::nat))))"
  apply (rule refl | simp)
  done
lemma l110: "((((15::nat) mod (2 ^ (4::nat))) mod (2 ^ (8::nat))) = ((15::nat) mod (2 ^ (8::nat))))"
  apply (rule refl | simp)
  done
lemma l111: "((((15::nat) mod (2 ^ (4::nat))) mod (2 ^ (2::nat))) = ((3::nat) mod (2 ^ (2::nat))))"
  apply (rule refl | simp)
  done
lemma l112: "(((((13::nat) mod (2 ^ (4::nat))) div (2 ^ (1::nat))) mod (2 ^ (2::nat))) = ((2::nat) mod (2 ^ (2::nat))))"
  apply (rule refl | simp)
  done
lemma l113: "((nat ((- (2::int)) mod (2 ^ (4::nat)::int))) = ((14::nat) mod (2 ^ (4::nat))))"
  apply (rule refl | simp)
  done
lemma l114: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < 2 ^ x0 \<longrightarrow> (x1 = x1)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
lemma l115: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ([]::nat list)))) = ((2::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l116: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ([]::nat list)) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l117: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ([]::nat list)))) = ((2::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l118: "(\<forall>x0::nat. (\<forall>x1::(nat list). length x1 = x0 \<longrightarrow> ((length x1) = x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l119: "(\<forall>x0::nat. (\<forall>x1::(nat list). length x1 = x0 \<longrightarrow> (\<exists>x2::(nat list). length x2 = x0 \<and> (x2 = x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (rule conjI[rotated])
  apply (rule refl)
  apply (assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
  done
lemma l120: "((if (2::nat) < length ((1::nat) # ((2::nat) # ([]::nat list))) then Some (((1::nat) # ((2::nat) # ([]::nat list))) ! (2::nat)) else None) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l121: "((((1::nat) # ((2::nat) # ([]::nat list))) ! (1::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l122: "((list_update ((1::nat) # ((2::nat) # ([]::nat list))) (1::nat) (Suc (((1::nat) # ((2::nat) # ([]::nat list))) ! (1::nat)))) = ((1::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l123: "((list_update ((1::nat) # ((2::nat) # ([]::nat list))) (3::nat) (Suc (((1::nat) # ((2::nat) # ([]::nat list))) ! (3::nat)))) = ((1::nat) # ((2::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l124: "((drop (1::nat) (take (5::nat) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))) = ((2::nat) # ((3::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l125: "(\<forall>x0::(nat list). ((length (x0 @ [(3::nat)])) = ((length x0) + (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l126: "((length ([12354,128512]::nat list)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l127: "(([101,769]::nat list) \<noteq> ([233]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l128: "((([12354]::nat list) @ [(128512::nat)]) = ([12354,128512]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l129: "((([]::nat list) = []) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l130: "((([128512]::nat list) = ([12354]::nat list)) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l131: "(\<forall>x0::(nat list). x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) \<longrightarrow> ((x0 @ ([]::nat list)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l132: "(\<forall>x0::nat. x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} \<longrightarrow> (x0 = x0))"
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
lemma l133: "((([97,98,99]::nat list) @ ([100,101,102]::nat list)) = ([97,98,99,100,101,102]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l134: "True"
  apply (rule TrueI)
  done
lemma l135: "(\<forall>x0::nat. (\<forall>x1::nat. (x1 < x0) \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l136: "(\<not> (\<exists>x0::nat. (x0 < (0::nat)) \<and> True))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l137: "(\<forall>x0::(nat \<Rightarrow> bool). (\<forall>x1::nat. (x0 x1) \<longrightarrow> (\<forall>x2::nat. (x0 x2) \<longrightarrow> ((x1 = x2) \<longrightarrow> (x1 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l138: "(\<forall>x0::nat. (\<forall>x1::nat. (x1 < x0 \<and> (x1 \<noteq> (0::nat))) \<longrightarrow> (x1 < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l139: "(\<forall>x0::nat. (((0::nat) < x0) \<longrightarrow> ((0::nat) = (0::nat))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
lemma l140: "(\<forall>x0::nat. (\<forall>x1::nat. ((x1 < x0) \<and> ((0::nat) < x1)) \<longrightarrow> ((0::nat) < x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l141: "(\<forall>x0::nat. (\<forall>x1::nat. (x1 < x0) \<longrightarrow> (\<exists>x2::nat. (x2 < x0) \<and> (x2 = x1))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule exI)
  apply (rule conjI[rotated])
  apply (rule refl)
  apply (assumption | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
  done
lemma l142: "(\<forall>x0::int. ((x0 < (0::int)) \<and> (x0 > (0::int))) \<longrightarrow> False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l143: "(\<forall>x0::int. (\<forall>x1::int. ((x0 < x1) \<longrightarrow> (\<forall>x3::int. ((x1 \<le> x3) \<and> (x3 \<le> x0)) \<longrightarrow> False))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l144: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> ((x1 = x2) \<longrightarrow> (x1 = x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l145: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::(nat \<Rightarrow> nat). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> ((x1 = x2) \<longrightarrow> ((x3 x1) = (x3 x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l146: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::nat. x2 < x0 \<longrightarrow> (\<forall>x3::(nat \<Rightarrow> nat). (\<forall>z3_0::nat. (if z3_0 < x0 then True else (x3 z3_0) = undefined)) \<longrightarrow> ((x1 = x2) \<longrightarrow> ((x3 x1) = (x3 x2)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l147: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::(nat \<Rightarrow> nat). (\<forall>z2_0::nat. (if z2_0 < (x0 + (1::nat)) then True else (x2 z2_0) = undefined)) \<longrightarrow> ((x2 (Suc x1)) = (if ((x1 + (1::nat)) < (x0 + (1::nat))) then (x2 (x1 + (1::nat))) else (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l148: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::(nat \<Rightarrow> nat). (\<forall>z2_0::nat. (if z2_0 < x0 then True else (x2 z2_0) = undefined)) \<longrightarrow> (((min x1 (x0 - (1::nat))) < x0) \<longrightarrow> ((x2 (min x1 (x0 - (1::nat)))) = (x2 x1))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l149: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>z0_0::nat. (x0 z0_0) < (z0_0 + (1::nat))) \<longrightarrow> (\<forall>x1::nat. ((x0 x1) < (x1 + (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l150: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>z0_0::nat. (if z0_0 < (0::nat) then True else (x0 z0_0) = undefined)) \<longrightarrow> (\<forall>x1::(nat \<Rightarrow> nat). (\<forall>z1_0::nat. (if z1_0 < (0::nat) then True else (x1 z1_0) = undefined)) \<longrightarrow> (x0 = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l151: "((\<lambda>x0::nat. if x0 < (2::nat) then x0 else undefined) = (\<lambda>x0::nat. if x0 < (2::nat) then x0 else undefined))"
  apply (rule refl | simp)
  done
lemma l152: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((x0 * (2 ^ x1)), (x0 div (2 ^ x1)))))) = ((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((x0 * (2 ^ x1)), (x0 div (2 ^ x1)))))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l153: "(\<forall>x0::nat. x0 < 2 ^ (4::nat) \<longrightarrow> (\<forall>x1::nat. x1 < 2 ^ (4::nat) \<longrightarrow> (((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), (((2 ^ (4::nat)) - 1 - x0), ((((2 ^ (4::nat)) - x1) mod (2 ^ (4::nat))), (x0 = x1)))))) = ((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), (((2 ^ (4::nat)) - 1 - x0), ((((2 ^ (4::nat)) - x1) mod (2 ^ (4::nat))), (x0 = x1)))))))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
lemma l154: "((((((3::nat) mod (2 ^ (4::nat))) * (2 ^ ((5::nat) mod (2 ^ (3::nat))))) mod (2 ^ (4::nat))), ((((12::nat) mod (2 ^ (4::nat))) div (2 ^ ((2::nat) mod (2 ^ (3::nat))))), (((((9::nat) mod (2 ^ (4::nat))) * (2 ^ (1::nat))) mod (2 ^ (4::nat))), (((15::nat) mod (2 ^ (4::nat))) div (2 ^ (4::nat)))))) = ((0::nat), ((3::nat), ((2::nat), (0::nat)))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l155: "(\<forall>x0::nat. (\<forall>x1::(nat \<times> nat). ((fst x1) < x0 \<and> (snd x1) < 2 ^ (5::nat)) \<longrightarrow> ((fst x1) < x0)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l156: "(\<forall>x0::nat. (\<forall>x1::(((nat \<times> nat) option) list). (\<forall>z1_0::((nat \<times> nat) option). z1_0 \<in> set x1 \<longrightarrow> (\<forall>z1_1::(nat \<times> nat). z1_0 = Some z1_1 \<longrightarrow> (fst z1_1) < x0)) \<longrightarrow> ((rev (rev x1)) = x1)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l157: "(\<forall>x0::(nat \<times> nat). (snd x0) < (0::nat) \<longrightarrow> False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l158: "(\<forall>x0::nat. (\<forall>x1::(nat list). ((\<forall>z1_0::nat. z1_0 \<in> set x1 \<longrightarrow> z1_0 < 2 ^ x0) \<and> length x1 = (3::nat)) \<longrightarrow> ((length x1) = (3::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l159: "(\<forall>x0::nat. (([]::nat list) = ([]::nat list)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
lemma l160: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < x0 \<longrightarrow> (\<forall>x2::(nat list). (\<forall>z2_0::nat. z2_0 \<in> set x2 \<longrightarrow> z2_0 < x0) \<longrightarrow> ((x1 \<in> set (rev x2)) \<longleftrightarrow> (x1 \<in> set x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l161: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::('a0 list). x2 \<in> (lists A0) \<longrightarrow> ((x1 \<in> set x2) \<longleftrightarrow> (x1 \<in> set x2)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l162: "(\<forall>x0::nat. (\<not> (x0 \<in> set ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l163: "(((((255::nat) mod (2 ^ 8::nat)) + ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) = ((0::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
lemma l164: "(((((0::nat) mod (2 ^ 16::nat)) + (2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) = ((65535::nat) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
lemma l165: "((nat ((let u = ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
lemma l166: "((let u = (((((127::nat) mod (2 ^ 8::nat)) + ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) < (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l167: "(\<forall>x0::nat. x0 < 2 ^ 64 \<longrightarrow> (x0 < ((2::nat) ^ (64::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l168: "((((((300::nat) mod (2 ^ 32::nat)) * ((2::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) mod (2 ^ 8)) = ((88::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
lemma l169: "((nat (abs (let u = ((2 ^ 7::nat)::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 8::nat)) = (2 ^ 7::nat))"
  apply (rule refl | simp)
  done
lemma l170: "((nat (abs (let u = ((2 ^ 15::nat)::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 16::nat)) = (2 ^ 15::nat))"
  apply (rule refl | simp)
  done
lemma l171: "((nat (abs (let u = ((2 ^ 31::nat)::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 32::nat)) = (2 ^ 31::nat))"
  apply (rule refl | simp)
  done
lemma l172: "((nat (abs (let u = ((2 ^ 63::nat)::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ 64::nat)) = (2 ^ 63::nat))"
  apply (rule refl | simp)
  done
lemma l173: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
lemma l174: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
lemma l175: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
lemma l176: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
lemma l177: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
lemma l178: "((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  apply (rule refl | simp)
  done
lemma l179: "((((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 8::nat) - ((2147483649::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l180: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
lemma l181: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
lemma l182: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
lemma l183: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
lemma l184: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
lemma l185: "((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))"
  apply (rule refl | simp)
  done
lemma l186: "((((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 16::nat) - ((2147483649::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))::nat); m = (2 ^ 16::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l187: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
lemma l188: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
lemma l189: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
lemma l190: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
lemma l191: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
lemma l192: "((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))"
  apply (rule refl | simp)
  done
lemma l193: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l194: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l195: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
lemma l196: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
lemma l197: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
lemma l198: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
lemma l199: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
lemma l200: "((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
lemma l201: "(((((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat))) \<or> ((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = (((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) \<and> ((((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat))) \<or> ((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))))"
  by ((simp; fail) | auto)
lemma l202: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))) \<and> (((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 8::int))) = (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)))))"
  by ((simp; fail) | auto)
lemma l203: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))) \<and> (((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 16::int))) = (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)))))"
  by ((simp; fail) | auto)
lemma l204: "((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))) \<and> (((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 32::int))) = ((2147483647::nat) mod (2 ^ 32::nat)))))"
  by ((simp; fail) | auto)
lemma l205: "(((((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat))) \<or> ((nat ((let u = ((((2 ^ 32::nat) - ((2147483649::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))::nat); m = (2 ^ 32::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) \<and> ((((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = ((2147483647::nat) mod (2 ^ 64::nat))) \<or> ((nat ((let u = ((((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))::nat); m = (2 ^ 64::nat) in if 2 * u < m then int u else int u - int m) mod (2 ^ 64::int))) = (((2 ^ 64::nat) - ((2147483649::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))))"
  by ((simp; fail) | auto)
lemma l206: "(((\<forall>x0::nat. x0 < 2 ^ 32 \<longrightarrow> (x0 < (2 ^ 32::nat)))) \<and> ((\<forall>x0::nat. x0 < 2 ^ 64 \<longrightarrow> (x0 < (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l207: "(((((32::nat) = (32::nat)) \<or> ((32::nat) = (64::nat)))) \<and> ((((64::nat) = (32::nat)) \<or> ((64::nat) = (64::nat)))))"
  by ((simp; fail) | auto)
lemma l208: "(((42::nat) mod (2 ^ 8::nat)) = ((42::nat) mod (2 ^ 8::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l209: "(((42::nat) mod (2 ^ 16::nat)) = ((42::nat) mod (2 ^ 16::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l210: "(((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l211: "(((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l212: "(((((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))) \<and> ((((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l213: "(((42::nat) mod (2 ^ 8::nat)) = ((42::nat) mod (2 ^ (8::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l214: "(((42::nat) mod (2 ^ 16::nat)) = ((42::nat) mod (2 ^ (16::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l215: "(((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ (32::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l216: "(((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ (64::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l217: "(((((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ (32::nat))))) \<and> ((((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ (64::nat))))))"
  by ((simp; fail) | auto)
lemma l218: "(((42::nat) mod (2 ^ (8::nat))) = ((42::nat) mod (2 ^ 8::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l219: "(((42::nat) mod (2 ^ (16::nat))) = ((42::nat) mod (2 ^ 16::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l220: "(((42::nat) mod (2 ^ (32::nat))) = ((42::nat) mod (2 ^ 32::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l221: "(((42::nat) mod (2 ^ (64::nat))) = ((42::nat) mod (2 ^ 64::nat)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l222: "(((((42::nat) mod (2 ^ (32::nat))) = ((42::nat) mod (2 ^ 32::nat)))) \<and> ((((42::nat) mod (2 ^ (64::nat))) = ((42::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l223: "((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) = ((255::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
lemma l224: "((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) = ((255::nat) mod (2 ^ 8::nat)))"
  by ((simp; fail) | auto)
lemma l225: "((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) = ((65535::nat) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
lemma l226: "((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) = ((65535::nat) mod (2 ^ 16::nat)))"
  by ((simp; fail) | auto)
lemma l227: "((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((4294967295::nat) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
lemma l228: "((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((4294967295::nat) mod (2 ^ 32::nat)))"
  by ((simp; fail) | auto)
lemma l229: "((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))"
  apply (rule refl | simp)
  done
lemma l230: "((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))"
  by ((simp; fail) | auto)
lemma l231: "((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((18446744073709551615::nat) mod (2 ^ 32::nat)))) \<and> (((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l232: "((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) = ((18446744073709551615::nat) mod (2 ^ 32::nat)))) \<and> (((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) = ((18446744073709551615::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l233: "(((42::nat) mod (2 ^ 8::nat)) = ((42::nat) mod (2 ^ 8::nat)))"
  apply (rule refl | simp)
  done
lemma l234: "(((42::nat) mod (2 ^ 16::nat)) = ((42::nat) mod (2 ^ 16::nat)))"
  apply (rule refl | simp)
  done
lemma l235: "(((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))"
  apply (rule refl | simp)
  done
lemma l236: "(((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))"
  apply (rule refl | simp)
  done
lemma l237: "(((((42::nat) mod (2 ^ 32::nat)) = ((42::nat) mod (2 ^ 32::nat)))) \<and> ((((42::nat) mod (2 ^ 64::nat)) = ((42::nat) mod (2 ^ 64::nat)))))"
  by ((simp; fail) | auto)
lemma l238: "(((nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * sgn (let u = (((3::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) div abs (let u = (((3::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int))), (nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod abs (let u = (((3::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int)))) = ((((2 ^ 8::nat) - ((2::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)), (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l239: "(((nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * sgn (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) div abs (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int))), (nat ((sgn (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) * (abs (let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) mod abs (let u = (((0::nat) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m))) mod (2 ^ 8::int)))) = (((0::nat) mod (2 ^ 8::nat)), (((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l240: "(((nat (((let u = ((((2 ^ 8::nat) - ((7::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))::nat); m = (2 ^ 8::nat) in if 2 * u < m then int u else int u - int m) div (2 ^ ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) mod 8))) mod (2 ^ 8::int))), (((((1::nat) mod (2 ^ 8::nat)) * (2 ^ (((9::nat) mod (2 ^ 8::nat)) mod 8))) mod (2 ^ 8::nat)), (((12::nat) mod (2 ^ 8::nat)) div (2 ^ (((10::nat) mod (2 ^ 8::nat)) mod 8))))) = ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)), (((2::nat) mod (2 ^ 8::nat)), ((3::nat) mod (2 ^ 8::nat)))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l241: "(\<forall>x0::nat. x0 < 2 ^ 16 \<longrightarrow> (\<forall>x1::nat. x1 < 2 ^ 16 \<longrightarrow> (((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((2 ^ 16::nat) - 1 - x0)))) = ((x0 AND x1), ((x0 OR x1), ((x0 XOR x1), ((2 ^ 16::nat) - 1 - x0)))))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
lemma l242: "(((((13::nat) mod (2 ^ (8::nat))) div ((5::nat) mod (2 ^ (8::nat)))), ((((13::nat) mod (2 ^ (8::nat))) mod ((5::nat) mod (2 ^ (8::nat)))), ((((7::nat) mod (2 ^ 32::nat)) div ((0::nat) mod (2 ^ 32::nat))), (((7::nat) mod (2 ^ 32::nat)) mod ((0::nat) mod (2 ^ 32::nat)))))) = (((2::nat) mod (2 ^ (8::nat))), (((3::nat) mod (2 ^ (8::nat))), (((0::nat) mod (2 ^ 32::nat)), ((7::nat) mod (2 ^ 32::nat))))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
lemma l243: "(((10::nat) mod (3::nat)) = (1::nat))"
  apply (rule refl | simp)
  done
end
