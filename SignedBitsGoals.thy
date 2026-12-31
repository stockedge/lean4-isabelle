(* Exact propositions from the pinned grind_bitvec2 survey output. *)
lemma l140: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < 2 ^ x0 \<longrightarrow> (((x1 div (2 ^ (x0 - (1::nat)))) mod 2 = (1::nat)) = (((2::nat) ^ (x0 - (1::nat))) \<le> x1))))"
  by (((rule allI | rule impI)+; simp only: bridge_bit_last_iff; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))

lemma l256: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < 2 ^ x0 \<longrightarrow> ((2 * x1 \<ge> (2 ^ x0::nat)) = ((x1 div (2 ^ (x0 - (1::nat)))) mod 2 = (1::nat)))))"
  by (((rule allI | rule impI)+; simp only: bridge_bit_at bridge_msb_bit; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))

lemma l133: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < 2 ^ x0 \<longrightarrow> (\<forall>x2::nat. (((x1 div (2 ^ x2)) mod 2 = (1::nat)) = ((x2 < x0) \<and> (((x0 - (1::nat)) - x2) < x0 \<and> ((x1 div (2 ^ (x0 - 1 - ((x0 - (1::nat)) - x2)))) mod 2 = (1::nat))))))))"
  by (((rule allI | rule impI)+; (rule bridge_bit_reverse_index, assumption)) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))

lemma l583: "(\<forall>x0::nat. (\<forall>x1::nat. x1 < 2 ^ x0 \<longrightarrow> ((let u = ((nat (abs (let u = (x1::nat); m = (2 ^ x0::nat) in if 2 * u < m then int u else int u - int m)) mod (2 ^ x0))::nat); m = (2 ^ x0::nat) in if 2 * u < m then int u else int u - int m) = (if (x1 = (((2::nat) ^ (x0 - 1)) mod (2 ^ x0))) then (let u = ((((2::nat) ^ (x0 - 1)) mod (2 ^ x0))::nat); m = (2 ^ x0::nat) in if 2 * u < m then int u else int u - int m) else (int (nat (abs (let u = (x1::nat); m = (2 ^ x0::nat) in if 2 * u < m then int u else int u - int m))))))))"
  by (((rule allI | rule impI)+; simp add: Let_def bridge_signed_nat_inline bridge_signed_abs_pow; fail) | ((rule allI | rule impI)+; simp add: Let_def bridge_signed_nat_inline bridge_signed_abs_pow bridge_signed_nat_abs_mod bridge_signed_abs_half_pow; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?))

lemma l125: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < 2 ^ x0 \<longrightarrow> (\<forall>x3::nat. x3 < 2 ^ x0 \<longrightarrow> ((((x2 AND x3) div (2 ^ x1)) mod 2 = (1::nat)) = (((x2 div (2 ^ x1)) mod 2 = (1::nat)) \<and> ((x3 div (2 ^ x1)) mod 2 = (1::nat))))))))"
  by (((rule allI | rule impI)+; simp only: bridge_bit_and_at; blast; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))

lemma l147: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < 2 ^ x0 \<longrightarrow> (\<forall>x3::nat. x3 < 2 ^ x0 \<longrightarrow> ((((x2 OR x3) div (2 ^ x1)) mod 2 = (1::nat)) = (((x2 div (2 ^ x1)) mod 2 = (1::nat)) \<or> ((x3 div (2 ^ x1)) mod 2 = (1::nat))))))))"
  by (((rule allI | rule impI)+; simp only: bridge_bit_or_at; blast; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))

lemma l174: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < 2 ^ x0 \<longrightarrow> (\<forall>x3::nat. x3 < 2 ^ x0 \<longrightarrow> ((x1 < x0 \<and> (((x2 AND x3) div (2 ^ (x0 - 1 - x1))) mod 2 = (1::nat))) = ((x1 < x0 \<and> ((x2 div (2 ^ (x0 - 1 - x1))) mod 2 = (1::nat))) \<and> (x1 < x0 \<and> ((x3 div (2 ^ (x0 - 1 - x1))) mod 2 = (1::nat)))))))))"
  by (((rule allI | rule impI)+; simp only: bridge_bit_and_at; blast; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))

lemma l191: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. x2 < 2 ^ x0 \<longrightarrow> (\<forall>x3::nat. x3 < 2 ^ x0 \<longrightarrow> ((x1 < x0 \<and> (((x2 OR x3) div (2 ^ (x0 - 1 - x1))) mod 2 = (1::nat))) = ((x1 < x0 \<and> ((x2 div (2 ^ (x0 - 1 - x1))) mod 2 = (1::nat))) \<or> (x1 < x0 \<and> ((x3 div (2 ^ (x0 - 1 - x1))) mod 2 = (1::nat)))))))))"
  by (((rule allI | rule impI)+; simp only: bridge_bit_or_at; blast; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
