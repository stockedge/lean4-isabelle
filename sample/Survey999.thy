theory Survey999 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
datatype bridge_data0 = BridgeC0_0 "nat" | BridgeC0_1 "nat" bridge_data0 | BridgeC0_2 "bool" | BridgeC0_3 bridge_data0 bridge_data0
datatype bridge_data1 = BridgeC1_0 "nat" | BridgeC1_1
lemma bridge_eq_true: "P \<Longrightarrow> P = True" for P
  by blast
lemma bridge_eq_false: "\<not> P \<Longrightarrow> P = False" for P
  by blast
lemma l0: "(\<forall>x0::(nat \<Rightarrow> bridge_data1). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::nat. (((x0 x1) = (BridgeC1_0 (5::nat))) \<longrightarrow> ((case (x0 x1) of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)) = (0::nat)))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. (\<forall>x1::nat. ((\<not> (((2::nat) div (2 ^ (if x1 = 0 then (0::nat) else 1))) mod 2 = (1::nat))) \<longrightarrow> ((x1 = (Suc x0)) \<longrightarrow> False))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (\<forall>x1::nat. ((\<not> (((2::nat) div (2 ^ (if x1 = 0 then (0::nat) else 1))) mod 2 = (1::nat))) \<longrightarrow> ((x1 = (x0 + (5::nat))) \<longrightarrow> False))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. ((\<not> (((2::nat) div (2 ^ (if x0 = 0 then (0::nat) else 1))) mod 2 = (1::nat))) \<longrightarrow> ((x0 = (5::nat)) \<longrightarrow> False)))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::bridge_data0. (\<forall>x1::nat. ((\<not> (((5::nat) div (2 ^ (case x0 of BridgeC0_0 _ => (0::nat) | BridgeC0_1 _ _ => (1::nat) | BridgeC0_2 _ => (2::nat) | BridgeC0_3 _ _ => (3::nat)))) mod 2 = (1::nat))) \<longrightarrow> ((x0 = (BridgeC0_0 x1)) \<longrightarrow> False))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::bridge_data1. (\<forall>x1::bridge_data1. ((x0 = (BridgeC1_0 (10::nat))) \<longrightarrow> ((x1 = (BridgeC1_1)) \<longrightarrow> ((case x0 of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)) \<noteq> (case x1 of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::bridge_data1. (\<forall>x1::bridge_data1. (\<forall>x2::bridge_data1. ((x0 = x1) \<longrightarrow> ((x1 = x2) \<longrightarrow> ((x2 = (BridgeC1_0 (7::nat))) \<longrightarrow> ((case x0 of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)) = (0::nat))))))))"
  apply (rule impI | rule allI)
  apply (rule impI | rule allI)
  apply (rule impI | rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule impI)
  apply (rule ccontr)
  apply (rule iffD1)
  apply (rule HOL.trans)
  apply (rule HOL.sym)
  apply (rule bridge_eq_true)
  apply (rule arg_cong)
  apply (rule HOL.trans)
  apply (rule HOL.trans)
  apply (assumption | simp)
  apply (assumption | simp)
  apply (assumption | simp)
  apply (rule bridge_eq_false)
  apply (assumption | simp)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::bridge_data1. ((x0 = (BridgeC1_0 (3::nat))) \<longrightarrow> (((case x0 of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)) = (1::nat)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::(nat option). ((x0 = (Some (42::nat))) \<longrightarrow> ((if x0 = None then (0::nat) else 1) = (1::nat))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule ccontr)
  apply (rule iffD1)
  apply (rule HOL.trans)
  apply (rule HOL.sym)
  apply (rule bridge_eq_true)
  apply (rule arg_cong)
  apply (assumption | simp)
  apply (rule bridge_eq_false)
  apply (assumption | simp)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::(nat option). ((x0 = (None::nat option)) \<longrightarrow> ((if x0 = None then (0::nat) else 1) = (0::nat))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule ccontr)
  apply (rule iffD1)
  apply (rule HOL.trans)
  apply (rule HOL.sym)
  apply (rule bridge_eq_true)
  apply (rule arg_cong)
  apply (assumption | simp)
  apply (rule bridge_eq_false)
  apply (assumption | simp)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::(nat option). (\<forall>x1::(nat option). ((x0 = (Some (5::nat))) \<longrightarrow> ((x1 = (None::nat option)) \<longrightarrow> (((if x0 = None then (0::nat) else 1) = (if x1 = None then (0::nat) else 1)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::(nat \<Rightarrow> bridge_data1). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::nat. (((case (x0 x1) of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)) > (5::nat)) \<longrightarrow> (((x0 x1) = (BridgeC1_0 (5::nat))) \<longrightarrow> False))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::nat. ((x0 = (0::nat)) \<longrightarrow> ((x1 = (1::nat)) \<longrightarrow> (((x0 = (0::nat)) \<longrightarrow> (x2 = (0::nat))) \<longrightarrow> (((x1 = (Suc (0::nat))) \<longrightarrow> (x3 = (1::nat))) \<longrightarrow> ((x2 = x3) \<longrightarrow> False)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::nat. ((x0 = (5::nat)) \<longrightarrow> (\<forall>x2::nat. (((x0 = ((4::nat) + (1::nat))) \<longrightarrow> (x2 = (0::nat))) \<longrightarrow> (x2 = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::bridge_data1. ((x0 = (BridgeC1_1)) \<longrightarrow> ((((case x0 of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)) + (1::nat)) = (1::nat)) \<longrightarrow> False)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::(nat list). (\<forall>x1::(nat list). ((x0 = ([]::nat list)) \<longrightarrow> ((x1 = ((0::nat) # ([]::nat list))) \<longrightarrow> (((if x0 = [] then (0::nat) else 1) = (if x1 = [] then (0::nat) else 1)) \<longrightarrow> False)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::(nat + bool). ((x0 = (Inl (5::nat) :: (nat + bool))) \<longrightarrow> ((case x0 of Inl _ => (0::nat) | Inr _ => 1) = (0::nat))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule ccontr)
  apply (rule iffD1)
  apply (rule HOL.trans)
  apply (rule HOL.sym)
  apply (rule bridge_eq_true)
  apply (rule arg_cong)
  apply (assumption | simp)
  apply (rule bridge_eq_false)
  apply (assumption | simp)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::(nat + bool). ((x0 = (Inr True :: (nat + bool))) \<longrightarrow> ((case x0 of Inl _ => (0::nat) | Inr _ => 1) = (1::nat))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule ccontr)
  apply (rule iffD1)
  apply (rule HOL.trans)
  apply (rule HOL.sym)
  apply (rule bridge_eq_true)
  apply (rule arg_cong)
  apply (assumption | simp)
  apply (rule bridge_eq_false)
  apply (assumption | simp)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((\<not> (((1::nat) div (2 ^ (0::nat))) mod 2 = (1::nat))) \<longrightarrow> False)"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::(nat \<Rightarrow> bridge_data1). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::nat. ((\<not> (((1::nat) div (2 ^ (case (x0 x1) of BridgeC1_0 _ => (0::nat) | BridgeC1_1 => (1::nat)))) mod 2 = (1::nat))) \<longrightarrow> (((x0 x1) = (BridgeC1_0 (5::nat))) \<longrightarrow> False))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 = (4::nat)) \<longrightarrow> (((x0 = (4::nat)) \<longrightarrow> (x1 = (0::nat))) \<longrightarrow> (x1 = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>A1::'a1 set. (\<forall>A2::'a2 set. (\<forall>x3::nat. (\<forall>x4::nat. (True \<longrightarrow> (((x0 x3) = (x4 + (1::nat))) \<longrightarrow> (\<forall>x7::nat. (\<forall>x8::'a2. x8 \<in> A2 \<longrightarrow> (\<forall>x9::nat. ((((x0 x3) = (Suc x4)) \<longrightarrow> (x7 = (1::nat))) \<longrightarrow> (x7 = (1::nat)))))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x0::(nat \<Rightarrow> bridge_data1). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::(nat \<Rightarrow> nat). (\<forall>A2::'a2 set. (\<forall>A3::'a3 set. (\<forall>x4::nat. (\<forall>x5::nat. (\<forall>x6::nat. ((((x1 x4) mod (2::nat)) = (0::nat)) \<longrightarrow> (((x6 mod (2::nat)) = (0::nat)) \<longrightarrow> (((x6 mod (2::nat)) = (0::nat)) \<longrightarrow> (True \<longrightarrow> (((x0 x4) = (x0 x5)) \<longrightarrow> (((x1 x4) = (x6 + (2::nat))) \<longrightarrow> (\<forall>x13::nat. (\<forall>x14::'a3. x14 \<in> A3 \<longrightarrow> (\<forall>x15::nat. ((((x1 x4) = (x6 + (2::nat))) \<longrightarrow> (x13 = (1::nat))) \<longrightarrow> (x13 = (1::nat)))))))))))))))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
end
