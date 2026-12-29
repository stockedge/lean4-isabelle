theory Survey562 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
primrec bridge_contains :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "bridge_contains p [] = (p = [])"
| "bridge_contains p (x # xs) = (take (length p) (x # xs) = p \<or> bridge_contains p xs)"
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
lemma l2: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((4::nat) - (1::nat))))) in (let x2 = (x1 :: nat) in x2))) = (6::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (3::nat) + ri) (bridge_indices ((3::nat) - (3::nat))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((0::nat) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((1::nat) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (4::nat)) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (10::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (3::nat)) - (1::nat))))) in (let x2 = (x1 :: nat) in x2))) = (6::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (3::nat) + ri) (bridge_indices ((Suc (3::nat)) - (3::nat))))) in (let x2 = (x1 :: nat) in x2))) = (3::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (5::nat) + ri) (bridge_indices ((Suc (3::nat)) - (5::nat))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((5::nat) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (10::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((1::nat) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "((map the (filter (\<lambda>v. v \<noteq> None) (map (\<lambda>x0::nat. (if (((x0 mod (2::nat)) = (0::nat)) = True) then (Some (x0 * (10::nat))) else (None::nat option))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))) = ((20::nat) # ((40::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((0::nat) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (4::nat)) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (10::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (0::nat)) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (1::nat)) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (1::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((Suc (4::nat)) - (Suc (0::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (10::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((Suc (1::nat)) - (Suc (0::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (1::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (3::nat)) + ri) (bridge_indices ((Suc (3::nat)) - (Suc (3::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((Suc (5::nat)) - (Suc (1::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (14::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((5::nat) - (Suc (0::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (10::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((1::nat) - (Suc (0::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "((foldl (\<lambda>x0::nat. (\<lambda>x1::nat. (x0 + x1))) (0::nat) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = (6::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (3::nat)) + ri) (bridge_indices ((3::nat) - (Suc (3::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (0::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((5::nat) - (Suc (1::nat)))))) in (let x2 = (x1 :: nat) in x2))) = (9::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((3::nat) - (1::nat)))) = ((1::nat) # ((2::nat) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((3::nat) - (1::nat)))) = ((1::nat) # ((2::nat) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((5::nat) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "((map (\<lambda>ri::nat. (3::nat) + ri) (bridge_indices ((3::nat) - (3::nat)))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (3::nat)) - (1::nat)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "((map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (3::nat)) - (1::nat)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (4::nat)) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "((map (\<lambda>ri::nat. (3::nat) + ri) (bridge_indices ((Suc (3::nat)) - (3::nat)))) = ((3::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "((foldl (\<lambda>x0::nat. (\<lambda>x1::nat. (x0 * x1))) (1::nat) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = (24::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "((map (\<lambda>ri::nat. (5::nat) + ri) (bridge_indices ((Suc (3::nat)) - (5::nat)))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((5::nat) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((0::nat) - (0::nat)))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (4::nat)) - (0::nat)))) = ((0::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "((map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((Suc (0::nat)) - (0::nat)))) = ((0::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((Suc (4::nat)) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((Suc (4::nat)) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "((map (\<lambda>ri::nat. (Suc (3::nat)) + ri) (bridge_indices ((Suc (3::nat)) - (Suc (3::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "((map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((Suc (5::nat)) - (Suc (0::nat))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((5::nat) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "((foldl (\<lambda>x0::nat. (\<lambda>x1::nat. (x0 + x1))) (0::nat) ([]::nat list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "((map (\<lambda>ri::nat. (Suc (1::nat)) + ri) (bridge_indices ((5::nat) - (Suc (1::nat))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "((map (\<lambda>ri::nat. (Suc (3::nat)) + ri) (bridge_indices ((3::nat) - (Suc (3::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "((map (\<lambda>ri::nat. (Suc (0::nat)) + ri) (bridge_indices ((5::nat) - (Suc (0::nat))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "((map (\<lambda>x0::nat. (x0 * (10::nat))) (filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))))) = ((20::nat) # ((40::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) (map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "((map (\<lambda>x0::nat. (x0 + (1::nat))) (map (\<lambda>x0::nat. (x0 * (2::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))) = ((3::nat) # ((5::nat) # ((7::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "(((98::nat) \<in> set ([97,98,99]::nat list)) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "(((100::nat) \<in> set ([97,98,99]::nat list)) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "((\<exists>x0\<in>set ([104,101,108,108,111]::nat list). (x0 = (108::nat))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "((if ([49,57,50]::nat list) = [] then None else Some (foldl (\<lambda>n c. n * 10 + (c - 48)) (0::nat) ([49,57,50]::nat list))) = (Some (192::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "((if ([48]::nat list) = [] then None else Some (foldl (\<lambda>n c. n * 10 + (c - 48)) (0::nat) ([48]::nat list))) = (Some (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "((if ([]::nat list) = [] then None else Some (foldl (\<lambda>n c. n * 10 + (c - 48)) (0::nat) ([]::nat list))) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "((foldl (\<lambda>x0::nat. (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 + (1::nat)) else undefined)) (0::nat) ([104,101,108,108,111]::nat list)) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "((filter (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (bridge_contains ([106,111,104,110]::nat list) x0) else undefined) (drop (0::nat) (take (length ([]::(nat list) list)) ([]::(nat list) list)))) = ([]::(nat list) list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "((filter (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (bridge_contains ([120,120,120]::nat list) x0) else undefined) (drop (0::nat) (take (length (([120,120,120]::nat list) # (([97,115,100]::nat list) # (([120,120,121]::nat list) # (([106,111,104,110,32,100,111,101]::nat list) # (([120,120,120,65,65,65]::nat list) # (([120,120,120]::nat list) # ([]::(nat list) list)))))))) (([120,120,120]::nat list) # (([97,115,100]::nat list) # (([120,120,121]::nat list) # (([106,111,104,110,32,100,111,101]::nat list) # (([120,120,120,65,65,65]::nat list) # (([120,120,120]::nat list) # ([]::(nat list) list)))))))))) = (([120,120,120]::nat list) # (([120,120,120,65,65,65]::nat list) # (([120,120,120]::nat list) # ([]::(nat list) list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "((filter (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (bridge_contains ([120,120]::nat list) x0) else undefined) (drop (0::nat) (take (length (([120,120,120]::nat list) # (([97,115,100]::nat list) # (([97,97,97,120,120,121]::nat list) # (([106,111,104,110,32,100,111,101]::nat list) # (([120,120,120,65,65,65]::nat list) # (([120,120,120]::nat list) # ([]::(nat list) list)))))))) (([120,120,120]::nat list) # (([97,115,100]::nat list) # (([97,97,97,120,120,121]::nat list) # (([106,111,104,110,32,100,111,101]::nat list) # (([120,120,120,65,65,65]::nat list) # (([120,120,120]::nat list) # ([]::(nat list) list)))))))))) = (([120,120,120]::nat list) # (([97,97,97,120,120,121]::nat list) # (([120,120,120,65,65,65]::nat list) # (([120,120,120]::nat list) # ([]::(nat list) list))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "((filter (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (bridge_contains ([114,117,110]::nat list) x0) else undefined) (drop (0::nat) (take (length (([103,114,117,110,116]::nat list) # (([116,114,117,109,112,101,116]::nat list) # (([112,114,117,110,101]::nat list) # (([103,114,117,101,115,111,109,101]::nat list) # ([]::(nat list) list)))))) (([103,114,117,110,116]::nat list) # (([116,114,117,109,112,101,116]::nat list) # (([112,114,117,110,101]::nat list) # (([103,114,117,101,115,111,109,101]::nat list) # ([]::(nat list) list)))))))) = (([103,114,117,110,116]::nat list) # (([112,114,117,110,101]::nat list) # ([]::(nat list) list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "((map (\<lambda>x0::nat. (x0 * (2::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((4::nat) # ((6::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "((map (\<lambda>x0::nat. (x0 + (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((11::nat) # ((12::nat) # ((13::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ([]::nat list)) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "((takeWhile (\<lambda>x0::nat. (x0 < (4::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "((takeWhile (\<lambda>x0::nat. (x0 < (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "((takeWhile (\<lambda>x0::nat. (x0 < (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "((dropWhile (\<lambda>x0::nat. (x0 < (4::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((4::nat) # ((5::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "((dropWhile (\<lambda>x0::nat. (x0 < (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
lemma l80: "((dropWhile (\<lambda>x0::nat. (x0 < (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l80}) then () else error "oracle dependency: l80"\<close>
lemma l81: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l81}) then () else error "oracle dependency: l81"\<close>
lemma l82: "((zip ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) ((10::nat) # ((20::nat) # ((30::nat) # ([]::nat list))))) = (((1::nat), (10::nat)) # (((2::nat), (20::nat)) # (((3::nat), (30::nat)) # ([]::(nat \<times> nat) list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l82}) then () else error "oracle dependency: l82"\<close>
lemma l83: "((zip ((1::nat) # ((2::nat) # ([]::nat list))) ((10::nat) # ((20::nat) # ((30::nat) # ([]::nat list))))) = (((1::nat), (10::nat)) # (((2::nat), (20::nat)) # ([]::(nat \<times> nat) list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l83}) then () else error "oracle dependency: l83"\<close>
lemma l84: "((zip ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) ([]::nat list)) = ([]::(nat \<times> nat) list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l84}) then () else error "oracle dependency: l84"\<close>
lemma l85: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((5::nat) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (10::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l85}) then () else error "oracle dependency: l85"\<close>
end
