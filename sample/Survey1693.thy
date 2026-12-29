theory Survey1693 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
definition bridge_indices :: "nat \<Rightarrow> nat list" where
  "bridge_indices n = [0..<n]"
lemma bridge_indices_length [simp]: "length (bridge_indices n) = n"
  by (simp add: bridge_indices_def)
lemma bridge_indices_small [simp]: "n \<le> 64 \<Longrightarrow> bridge_indices n = [0..<n]"
  by (simp add: bridge_indices_def)
lemma l0: "(((5::nat) - (1::nat)) = (4::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((map (\<lambda>ri::nat. ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 8::nat)) - (((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 8::nat)) + ri)) (bridge_indices ((((3::nat) mod (2 ^ 8::nat)) + 1) - ((1::nat) mod (2 ^ 8::nat))))) = (((1::nat) mod (2 ^ 8::nat)) # (((2::nat) mod (2 ^ 8::nat)) # (((3::nat) mod (2 ^ 8::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((map (\<lambda>ri::nat. (((250::nat) mod (2 ^ 8::nat)) + ri)) (bridge_indices ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) - ((250::nat) mod (2 ^ 8::nat))))) = (((250::nat) mod (2 ^ 8::nat)) # (((251::nat) mod (2 ^ 8::nat)) # (((252::nat) mod (2 ^ 8::nat)) # (((253::nat) mod (2 ^ 8::nat)) # (((254::nat) mod (2 ^ 8::nat)) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices (((2::nat) mod (2 ^ 8::nat)) - (0::nat)))) = (((0::nat) mod (2 ^ 8::nat)) # (((1::nat) mod (2 ^ 8::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((map (\<lambda>ri::nat. (((255::nat) mod (2 ^ 8::nat)) + ri)) (bridge_indices ((2 ^ 8::nat) - ((255::nat) mod (2 ^ 8::nat))))) = (((255::nat) mod (2 ^ 8::nat)) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((length (map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices ((2 ^ 8::nat) - (0::nat))))) = (256::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 16::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 16::nat)) - ((1::nat) mod (2 ^ 16::nat))))) = (((1::nat) mod (2 ^ 16::nat)) # (((2::nat) mod (2 ^ 16::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((map (\<lambda>ri::nat. ((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 16::nat)) - (((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 16::nat)) + ri)) (bridge_indices ((((3::nat) mod (2 ^ 16::nat)) + 1) - ((1::nat) mod (2 ^ 16::nat))))) = (((1::nat) mod (2 ^ 16::nat)) # (((2::nat) mod (2 ^ 16::nat)) # (((3::nat) mod (2 ^ 16::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((map (\<lambda>ri::nat. ((((2 ^ 16::nat) - ((4::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + ri)) (bridge_indices ((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) - (((2 ^ 16::nat) - ((4::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))))) = ((((2 ^ 16::nat) - ((4::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # ((((2 ^ 16::nat) - ((3::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # ((((2 ^ 16::nat) - ((2::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices (((2::nat) mod (2 ^ 16::nat)) - (0::nat)))) = (((0::nat) mod (2 ^ 16::nat)) # (((1::nat) mod (2 ^ 16::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "((map (\<lambda>ri::nat. (((((((2::nat) mod (2 ^ 16::nat)) ^ (16::nat)) mod (2 ^ 16::nat)) + (2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + ri)) (bridge_indices ((2 ^ 16::nat) - ((((((2::nat) mod (2 ^ 16::nat)) ^ (16::nat)) mod (2 ^ 16::nat)) + (2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat))))) = (((((((2::nat) mod (2 ^ 16::nat)) ^ (16::nat)) mod (2 ^ 16::nat)) + (2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "((length (map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices ((2 ^ 16::nat) - (0::nat))))) = ((2::nat) ^ (16::nat)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 32::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 32::nat)) - ((1::nat) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "((map (\<lambda>ri::nat. ((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 32::nat)) - (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 32::nat)) + ri)) (bridge_indices ((((3::nat) mod (2 ^ 32::nat)) + 1) - ((1::nat) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # (((3::nat) mod (2 ^ 32::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((map (\<lambda>ri::nat. ((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + ri)) (bridge_indices ((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) - (((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) = ((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((3::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((2::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices (((2::nat) mod (2 ^ 32::nat)) - (0::nat)))) = (((0::nat) mod (2 ^ 32::nat)) # (((1::nat) mod (2 ^ 32::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((map (\<lambda>ri::nat. (((((((2::nat) mod (2 ^ 32::nat)) ^ (32::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + ri)) (bridge_indices ((2 ^ 32::nat) - ((((((2::nat) mod (2 ^ 32::nat)) ^ (32::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) = (((((((2::nat) mod (2 ^ 32::nat)) ^ (32::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(((2 ^ 32::nat) - (0::nat)) = ((2::nat) ^ (32::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 64::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 64::nat)) - ((1::nat) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "((map (\<lambda>ri::nat. ((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 64::nat)) - (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 64::nat)) + ri)) (bridge_indices ((((3::nat) mod (2 ^ 64::nat)) + 1) - ((1::nat) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # (((3::nat) mod (2 ^ 64::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "((map (\<lambda>ri::nat. ((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + ri)) (bridge_indices ((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) - (((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) = ((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((3::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((2::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "((map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices (((2::nat) mod (2 ^ 64::nat)) - (0::nat)))) = (((0::nat) mod (2 ^ 64::nat)) # (((1::nat) mod (2 ^ 64::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "((map (\<lambda>ri::nat. (((((((2::nat) mod (2 ^ 64::nat)) ^ (64::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + ri)) (bridge_indices ((2 ^ 64::nat) - ((((((2::nat) mod (2 ^ 64::nat)) ^ (64::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) = (((((((2::nat) mod (2 ^ 64::nat)) ^ (64::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(((2 ^ 64::nat) - (0::nat)) = ((2::nat) ^ (64::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "((((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 32::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 32::nat)) - ((1::nat) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # ([]::nat list))))) \<and> (((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 64::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 64::nat)) - ((1::nat) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "((((map (\<lambda>ri::nat. ((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 32::nat)) - (((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) = ([]::nat list))) \<and> (((map (\<lambda>ri::nat. ((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 64::nat)) - (((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) = ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "((((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 32::nat)) + ri)) (bridge_indices ((((3::nat) mod (2 ^ 32::nat)) + 1) - ((1::nat) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # (((3::nat) mod (2 ^ 32::nat)) # ([]::nat list)))))) \<and> (((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 64::nat)) + ri)) (bridge_indices ((((3::nat) mod (2 ^ 64::nat)) + 1) - ((1::nat) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # (((3::nat) mod (2 ^ 64::nat)) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "((((map (\<lambda>ri::nat. ((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + ri)) (bridge_indices ((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) - (((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) = ((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((3::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((2::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ([]::nat list)))))) \<and> (((map (\<lambda>ri::nat. ((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + ri)) (bridge_indices ((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) - (((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) = ((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((3::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((2::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "((((map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices (((2::nat) mod (2 ^ 32::nat)) - (0::nat)))) = (((0::nat) mod (2 ^ 32::nat)) # (((1::nat) mod (2 ^ 32::nat)) # ([]::nat list))))) \<and> (((map (\<lambda>ri::nat. ((0::nat) + ri)) (bridge_indices (((2::nat) mod (2 ^ 64::nat)) - (0::nat)))) = (((0::nat) mod (2 ^ 64::nat)) # (((1::nat) mod (2 ^ 64::nat)) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "((((map (\<lambda>ri::nat. (((((((2::nat) mod (2 ^ 32::nat)) ^ (32::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + ri)) (bridge_indices ((2 ^ 32::nat) - ((((((2::nat) mod (2 ^ 32::nat)) ^ (32::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat))))) = (((((((2::nat) mod (2 ^ 32::nat)) ^ (32::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ([]::nat list)))) \<and> (((map (\<lambda>ri::nat. (((((((2::nat) mod (2 ^ 64::nat)) ^ (64::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + ri)) (bridge_indices ((2 ^ 64::nat) - ((((((2::nat) mod (2 ^ 64::nat)) ^ (64::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat))))) = (((((((2::nat) mod (2 ^ 64::nat)) ^ (64::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(((((2 ^ 32::nat) - (0::nat)) = ((2::nat) ^ (32::nat)))) \<and> ((((2 ^ 64::nat) - (0::nat)) = ((2::nat) ^ (64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices (((((3::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) - ((((1::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))))) = (((1::nat) mod (2 ^ 8::nat)) # (((2::nat) mod (2 ^ 8::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "((map (\<lambda>ri::nat. (((((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices (((((3::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) - (((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))))) = ((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) # (((0::nat) mod (2 ^ 8::nat)) # (((1::nat) mod (2 ^ 8::nat)) # (((2::nat) mod (2 ^ 8::nat)) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices ((((((3::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) + 1) - ((((1::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))))) = (((1::nat) mod (2 ^ 8::nat)) # (((2::nat) mod (2 ^ 8::nat)) # (((3::nat) mod (2 ^ 8::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "((map (\<lambda>ri::nat. ((((((250::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices ((((((2 ^ 8::nat) - ((1::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) - ((((250::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))))) = (((250::nat) mod (2 ^ 8::nat)) # (((251::nat) mod (2 ^ 8::nat)) # (((252::nat) mod (2 ^ 8::nat)) # (((253::nat) mod (2 ^ 8::nat)) # (((254::nat) mod (2 ^ 8::nat)) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "((map (\<lambda>ri::nat. ((((((127::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices (((((128::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) - ((((127::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "((map (\<lambda>ri::nat. (((0::nat) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices ((((((2 ^ 8::nat) - ((127::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) - (0::nat)))) = ((((2 ^ 8::nat) - ((128::nat) mod (2 ^ 8::nat))) mod (2 ^ 8::nat)) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "((map (\<lambda>ri::nat. ((((((127::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat)) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices ((2 ^ 8::nat) - ((((127::nat) mod (2 ^ 8::nat)) + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))))) = (((127::nat) mod (2 ^ 8::nat)) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "((length (map (\<lambda>ri::nat. (((0::nat) + ri + (2 ^ (8 - 1)::nat)) mod (2 ^ 8::nat))) (bridge_indices ((2 ^ 8::nat) - (0::nat))))) = (256::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) + ri + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))) (bridge_indices (((((3::nat) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) - ((((1::nat) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))))) = (((1::nat) mod (2 ^ 16::nat)) # (((2::nat) mod (2 ^ 16::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "((map (\<lambda>ri::nat. (((((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) + ri + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))) (bridge_indices (((((3::nat) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) - (((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))))) = ((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # (((0::nat) mod (2 ^ 16::nat)) # (((1::nat) mod (2 ^ 16::nat)) # (((2::nat) mod (2 ^ 16::nat)) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) + ri + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))) (bridge_indices ((((((3::nat) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) + 1) - ((((1::nat) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))))) = (((1::nat) mod (2 ^ 16::nat)) # (((2::nat) mod (2 ^ 16::nat)) # (((3::nat) mod (2 ^ 16::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "((map (\<lambda>ri::nat. (((((((2 ^ 16::nat) - ((4::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) + ri + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))) (bridge_indices ((((((2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) - (((((2 ^ 16::nat) - ((4::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))))) = ((((2 ^ 16::nat) - ((4::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # ((((2 ^ 16::nat) - ((3::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # ((((2 ^ 16::nat) - ((2::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "((map (\<lambda>ri::nat. ((((((((((2::nat) mod (2 ^ 16::nat)) ^ (15::nat)) mod (2 ^ 16::nat)) + (2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) + ri + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))) (bridge_indices (((((((2::nat) mod (2 ^ 16::nat)) ^ (15::nat)) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) - ((((((((2::nat) mod (2 ^ 16::nat)) ^ (15::nat)) mod (2 ^ 16::nat)) + (2 ^ 16::nat) - ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "((map (\<lambda>ri::nat. (((0::nat) + ri + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))) (bridge_indices ((((((2 ^ 15::nat) + ((1::nat) mod (2 ^ 16::nat))) mod (2 ^ 16::nat)) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) - (0::nat)))) = ((2 ^ 15::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "((map (\<lambda>ri::nat. ((((((2 ^ 15::nat) - 1) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat)) + ri + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))) (bridge_indices ((2 ^ 16::nat) - ((((2 ^ 15::nat) - 1) + (2 ^ (16 - 1)::nat)) mod (2 ^ 16::nat))))) = (((2 ^ 15::nat) - 1) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "(((2 ^ 16::nat) - (0::nat)) = ((2::nat) ^ (16::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices (((((3::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - ((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "((map (\<lambda>ri::nat. (((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices (((((3::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - (((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = ((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # (((0::nat) mod (2 ^ 32::nat)) # (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((((((3::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + 1) - ((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # (((3::nat) mod (2 ^ 32::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "((map (\<lambda>ri::nat. (((((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - (((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = ((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((3::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((2::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "((map (\<lambda>ri::nat. ((((((((((2::nat) mod (2 ^ 32::nat)) ^ (31::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices (((((((2::nat) mod (2 ^ 32::nat)) ^ (31::nat)) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - ((((((((2::nat) mod (2 ^ 32::nat)) ^ (31::nat)) mod (2 ^ 32::nat)) + (2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "((map (\<lambda>ri::nat. (((0::nat) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((((((2 ^ 31::nat) + ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - (0::nat)))) = ((2 ^ 31::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "((map (\<lambda>ri::nat. ((((((2 ^ 31::nat) - 1) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((2 ^ 32::nat) - ((((2 ^ 31::nat) - 1) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = (((2 ^ 31::nat) - 1) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(((2 ^ 32::nat) - (0::nat)) = ((2::nat) ^ (32::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices (((((3::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - ((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "((map (\<lambda>ri::nat. (((((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices (((((3::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - (((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = ((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # (((0::nat) mod (2 ^ 64::nat)) # (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "((map (\<lambda>ri::nat. ((- (2::int)) + int ri)) (bridge_indices (nat ((3::int) - (- (2::int)))))) = ((- (2::int)) # ((- (1::int)) # ((0::int) # ((1::int) # ((2::int) # ([]::int list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((((((3::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + 1) - ((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # (((3::nat) mod (2 ^ 64::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "((map (\<lambda>ri::nat. (((((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - (((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = ((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((3::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((2::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "((map (\<lambda>ri::nat. ((((((((((2::nat) mod (2 ^ 64::nat)) ^ (63::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices (((((((2::nat) mod (2 ^ 64::nat)) ^ (63::nat)) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - ((((((((2::nat) mod (2 ^ 64::nat)) ^ (63::nat)) mod (2 ^ 64::nat)) + (2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = ([]::nat list))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "((map (\<lambda>ri::nat. (((0::nat) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((((((2 ^ 63::nat) + ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - (0::nat)))) = ((2 ^ 63::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "((map (\<lambda>ri::nat. ((((((2 ^ 63::nat) - 1) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((2 ^ 64::nat) - ((((2 ^ 63::nat) - 1) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = (((2 ^ 63::nat) - 1) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(((2 ^ 64::nat) - (0::nat)) = ((2::nat) ^ (64::nat)))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "((((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices (((((3::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - ((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # ([]::nat list))))) \<and> (((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices (((((3::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - ((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # ([]::nat list))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "((((map (\<lambda>ri::nat. (((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices (((((3::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - (((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = ((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # (((0::nat) mod (2 ^ 32::nat)) # (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # ([]::nat list))))))) \<and> (((map (\<lambda>ri::nat. (((((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices (((((3::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - (((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = ((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # (((0::nat) mod (2 ^ 64::nat)) # (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # ([]::nat list))))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "((((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((((((3::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + 1) - ((((1::nat) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = (((1::nat) mod (2 ^ 32::nat)) # (((2::nat) mod (2 ^ 32::nat)) # (((3::nat) mod (2 ^ 32::nat)) # ([]::nat list)))))) \<and> (((map (\<lambda>ri::nat. ((((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((((((3::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + 1) - ((((1::nat) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = (((1::nat) mod (2 ^ 64::nat)) # (((2::nat) mod (2 ^ 64::nat)) # (((3::nat) mod (2 ^ 64::nat)) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "((((map (\<lambda>ri::nat. (((((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((((((2 ^ 32::nat) - ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - (((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = ((((2 ^ 32::nat) - ((4::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((3::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ((((2 ^ 32::nat) - ((2::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) # ([]::nat list)))))) \<and> (((map (\<lambda>ri::nat. (((((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((((((2 ^ 64::nat) - ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - (((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = ((((2 ^ 64::nat) - ((4::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((3::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ((((2 ^ 64::nat) - ((2::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "((map (\<lambda>ri::nat. ((- (2::int)) + int ri)) (bridge_indices (nat (((3::int) + 1) - (- (2::int)))))) = ((- (2::int)) # ((- (1::int)) # ((0::int) # ((1::int) # ((2::int) # ((3::int) # ([]::int list))))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "((((map (\<lambda>ri::nat. (((0::nat) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((((((2 ^ (32 - 1)::nat) + ((1::nat) mod (2 ^ 32::nat))) mod (2 ^ 32::nat)) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) - (0::nat)))) = ((2 ^ (32 - 1)::nat) # ([]::nat list)))) \<and> (((map (\<lambda>ri::nat. (((0::nat) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((((((2 ^ (64 - 1)::nat) + ((1::nat) mod (2 ^ 64::nat))) mod (2 ^ 64::nat)) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) - (0::nat)))) = ((2 ^ (64 - 1)::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "((((map (\<lambda>ri::nat. ((((((2 ^ (32 - 1)::nat) - 1) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat)) + ri + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))) (bridge_indices ((2 ^ 32::nat) - ((((2 ^ (32 - 1)::nat) - 1) + (2 ^ (32 - 1)::nat)) mod (2 ^ 32::nat))))) = (((2 ^ (32 - 1)::nat) - 1) # ([]::nat list)))) \<and> (((map (\<lambda>ri::nat. ((((((2 ^ (64 - 1)::nat) - 1) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat)) + ri + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))) (bridge_indices ((2 ^ 64::nat) - ((((2 ^ (64 - 1)::nat) - 1) + (2 ^ (64 - 1)::nat)) mod (2 ^ 64::nat))))) = (((2 ^ (64 - 1)::nat) - 1) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "(((((2 ^ 32::nat) - (0::nat)) = ((2::nat) ^ (32::nat)))) \<and> ((((2 ^ 64::nat) - (0::nat)) = ((2::nat) ^ (64::nat)))))"
  by ((simp; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "((map (\<lambda>ri::nat. (((1::nat) mod (2 ^ 8::nat)) + ri)) (bridge_indices (((3::nat) mod (2 ^ 8::nat)) - ((1::nat) mod (2 ^ 8::nat))))) = (((1::nat) mod (2 ^ 8::nat)) # (((2::nat) mod (2 ^ 8::nat)) # ([]::nat list))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
end
