theory Survey562 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
definition bridge_indices :: "nat \<Rightarrow> nat list" where
  "bridge_indices n = [0..<n]"
lemma bridge_indices_length [simp]: "length (bridge_indices n) = n"
  by (simp add: bridge_indices_def)
lemma bridge_indices_small [simp]: "n \<le> 64 \<Longrightarrow> bridge_indices n = [0..<n]"
  by (simp add: bridge_indices_def)
lemma l0: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((map the (filter (\<lambda>v. v \<noteq> None) (map (\<lambda>x0::nat. (if (((x0 mod (2::nat)) = (0::nat)) = True) then (Some (x0 * (10::nat))) else (None::nat option))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))) = ((20::nat) # ((40::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((foldl (\<lambda>x0::nat. (\<lambda>x1::nat. (x0 + x1))) (0::nat) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = (6::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((3::nat) - (1::nat)))) = ((1::nat) # ((2::nat) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((3::nat) - (1::nat)))) = ((1::nat) # ((2::nat) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((5::nat) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((map (\<lambda>ri::nat. (3::nat) + ri) (bridge_indices ((3::nat) - (3::nat)))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (3::nat)) - (1::nat)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (3::nat)) - (1::nat)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (4::nat)) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((map (\<lambda>ri::nat. (3::nat) + ri) (bridge_indices ((Suc (3::nat)) - (3::nat)))) = ((3::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "((foldl (\<lambda>x0::nat. (\<lambda>x1::nat. (x0 * x1))) (1::nat) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = (24::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "((map (\<lambda>ri::nat. (5::nat) + ri) (bridge_indices ((Suc (3::nat)) - (5::nat)))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((5::nat) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((0::nat) - (0::nat)))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (4::nat)) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (0::nat)) - (0::nat)))) = ((0::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((Suc (4::nat)) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((Suc (4::nat)) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "((map (\<lambda>ri::nat. (Suc (3::nat)) + ri) (bridge_indices ((Suc (3::nat)) - (Suc (3::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "((map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((Suc (5::nat)) - (Suc (0::nat))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((5::nat) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "((foldl (\<lambda>x0::nat. (\<lambda>x1::nat. (x0 + x1))) (0::nat) ([]::nat list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((5::nat) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "((map (\<lambda>ri::nat. (Suc (3::nat)) + ri) (bridge_indices ((3::nat) - (Suc (3::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "((map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((5::nat) - (Suc (0::nat))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "((map (\<lambda>x0::nat. (x0 * (10::nat))) (filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))))) = ((20::nat) # ((40::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) (map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "((map (\<lambda>x0::nat. (x0 + (1::nat))) (map (\<lambda>x0::nat. (x0 * (2::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))) = ((3::nat) # ((5::nat) # ((7::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "((map (\<lambda>x0::nat. (x0 * (2::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((4::nat) # ((6::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "((map (\<lambda>x0::nat. (x0 + (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((11::nat) # ((12::nat) # ((13::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ([]::nat list)) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "((takeWhile (\<lambda>x0::nat. (x0 < (4::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "((takeWhile (\<lambda>x0::nat. (x0 < (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "((takeWhile (\<lambda>x0::nat. (x0 < (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "((dropWhile (\<lambda>x0::nat. (x0 < (4::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((4::nat) # ((5::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "((dropWhile (\<lambda>x0::nat. (x0 < (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "((dropWhile (\<lambda>x0::nat. (x0 < (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "((zip ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) ((10::nat) # ((20::nat) # ((30::nat) # ([]::nat list))))) = (((1::nat), (10::nat)) # (((2::nat), (20::nat)) # (((3::nat), (30::nat)) # ([]::(nat \<times> nat) list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "((zip ((1::nat) # ((2::nat) # ([]::nat list))) ((10::nat) # ((20::nat) # ((30::nat) # ([]::nat list))))) = (((1::nat), (10::nat)) # (((2::nat), (20::nat)) # ([]::(nat \<times> nat) list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "((zip ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) ([]::nat list)) = ([]::(nat \<times> nat) list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
end
