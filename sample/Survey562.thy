theory Survey562 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
primrec bridge_contains :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "bridge_contains p [] = (p = [])"
| "bridge_contains p (x # xs) = (take (length p) (x # xs) = p \<or> bridge_contains p xs)"
lemma bridge_floor_neg_one [simp]: "floor (-1::rat) = -1"
  using floor_of_int[where 'a=rat and z="-1"] by simp
lemma bridge_floor_pos [simp]: "floor ((numeral m::rat) / numeral n) = numeral m div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k="numeral m" and l="numeral n"] by simp
lemma bridge_floor_neg [simp]: "floor (- ((numeral m::rat) / numeral n)) = (- numeral m) div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k="- numeral m" and l="numeral n"] by simp
lemma bridge_floor_unit [simp]: "floor ((1::rat) / numeral n) = 1 div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k=1 and l="numeral n"] by simp
lemma bridge_floor_nunit [simp]: "floor (- ((1::rat) / numeral n)) = (-1) div numeral n"
  using floor_divide_of_int_eq[where 'a=rat and k="-1" and l="numeral n"] by simp
definition bridge_indices :: "nat \<Rightarrow> nat list" where
  "bridge_indices n = [0..<n]"
lemma bridge_indices_length [simp]: "length (bridge_indices n) = n"
  by (simp add: bridge_indices_def)
lemma bridge_indices_small [simp]: "n \<le> 64 \<Longrightarrow> bridge_indices n = [0..<n]"
  by (simp add: bridge_indices_def)
lemma bridge_foldr_guard:
  assumes "xs \<in> lists A" "z \<in> B" "\<And>x y. x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> f x y \<in> B"
  shows "foldr (\<lambda>x. if x \<in> A then (\<lambda>y. if y \<in> B then f x y else undefined) else undefined) xs z = foldr f xs z"
proof -
  have closed: "ts \<in> lists A \<Longrightarrow> foldr f ts z \<in> B" for ts
    by (induction ts) (auto intro: assms)
  show ?thesis using assms(1) by (induction xs) (auto simp: closed)
qed
lemma bridge_foldl_guard:
  assumes "xs \<in> lists A" "z \<in> B" "\<And>x y. x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> f y x \<in> B"
  shows "foldl (\<lambda>y. if y \<in> B then (\<lambda>x. if x \<in> A then f y x else undefined) else undefined) z xs = foldl f z xs"
  using assms(1,2) by (induction xs arbitrary: z) (auto intro: assms(3))
lemma bridge_foldr_map: "foldr (\<lambda>x y. f x # y) xs z = map f xs @ z"
  by (induction xs) auto
lemma bridge_foldr_filter: "foldr (\<lambda>x y. if p x then f x # y else y) xs z = map f (filter p xs) @ z"
  by (induction xs) auto
lemma bridge_foldl_map: "foldl (\<lambda>y x. f x # y) z xs = rev (map f xs) @ z"
  by (induction xs arbitrary: z) auto
lemma bridge_foldr_concat: "foldr (\<lambda>x y. f x @ y) xs z = concat (map f xs) @ z"
  by (induction xs) auto
lemma bridge_foldl_concat: "foldl (\<lambda>y x. y @ f x) z xs = z @ concat (map f xs)"
  by (induction xs arbitrary: z) auto
lemma bridge_foldr_rev: "foldr (\<lambda>x y. y @ f x) xs z = z @ concat (rev (map f xs))"
  by (induction xs) auto
lemma bridge_foldl_rev: "foldl (\<lambda>y x. f x @ y) z xs = concat (rev (map f xs)) @ z"
  by (induction xs arbitrary: z) auto
lemmas bridge_folds = bridge_foldr_guard bridge_foldl_guard bridge_foldr_map bridge_foldr_filter
  bridge_foldl_map bridge_foldr_concat bridge_foldl_concat bridge_foldr_rev bridge_foldl_rev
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
lemma l64: "((if (([]::nat list) = ([]::nat list)) then ([]::nat list list) else ((map (\<lambda>k. take k ([]::nat list)) (drop (1::nat) (bridge_indices (length ([]::nat list))))) @ [([]::nat list)])) = [])"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "(((if (([97,115,100,102,103,104]::nat list) = ([]::nat list)) then ([]::nat list list) else ((map (\<lambda>k. take k ([97,115,100,102,103,104]::nat list)) (drop (1::nat) (bridge_indices (length ([97,115,100,102,103,104]::nat list))))) @ [([97,115,100,102,103,104]::nat list)])) = ([([97]::nat list),([97,115]::nat list),([97,115,100]::nat list),([97,115,100,102]::nat list),([97,115,100,102,103]::nat list),([97,115,100,102,103,104]::nat list)]::nat list list)) = True)"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(((if (([87,87,87]::nat list) = ([]::nat list)) then ([]::nat list list) else ((map (\<lambda>k. take k ([87,87,87]::nat list)) (drop (1::nat) (bridge_indices (length ([87,87,87]::nat list))))) @ [([87,87,87]::nat list)])) = ([([87]::nat list),([87,87]::nat list),([87,87,87]::nat list)]::nat list list)) = True)"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((1::rat) # ((2::rat) # ((3::rat) # ([]::rat list)))))) = (14::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) (((10::rat) / (10 ^ (1::nat))) # ((2::rat) # ((3::rat) # ([]::rat list)))))) = (14::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((1::rat) # ((3::rat) # ((5::rat) # ((7::rat) # ([]::rat list))))))) = (84::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) (((14::rat) / (10 ^ (1::nat))) # (((42::rat) / (10 ^ (1::nat))) # ((0::rat) # ([]::rat list)))))) = (29::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((- ((24::rat) / (10 ^ (1::nat)))) # ((1::rat) # ((1::rat) # ([]::rat list)))))) = (6::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((100::rat) # ((1::rat) # ((15::rat) # ((2::rat) # ([]::rat list))))))) = (10230::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((10000::rat) # ((10000::rat) # ([]::rat list))))) = (200000000::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((- ((14::rat) / (10 ^ (1::nat)))) # (((46::rat) / (10 ^ (1::nat))) # (((63::rat) / (10 ^ (1::nat))) # ([]::rat list)))))) = (75::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((- ((14::rat) / (10 ^ (1::nat)))) # (((179::rat) / (10 ^ (1::nat))) # (((189::rat) / (10 ^ (1::nat))) # (((199::rat) / (10 ^ (1::nat))) # ([]::rat list))))))) = (1086::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((0::rat) # ([]::rat list)))) = (0::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((- (1::rat)) # ([]::rat list)))) = (1::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
lemma l80: "((sum_list (map (\<lambda>x0::rat. ((ceiling x0) ^ (2::nat))) ((- (1::rat)) # ((1::rat) # ((0::rat) # ([]::rat list)))))) = (2::int))"
  by (simp add: ceiling_def)
ML \<open>if null (Thm_Deps.all_oracles @{thms l80}) then () else error "oracle dependency: l80"\<close>
lemma l81: "((if ((\<exists>x0\<in>set ([65,115,68,102]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([65,115,68,102]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([65,115,68,102]::nat list)))) = ([97,83,100,70]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l81}) then () else error "oracle dependency: l81"\<close>
lemma l82: "((if ((\<exists>x0\<in>set ([49,50,51,52]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([49,50,51,52]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([49,50,51,52]::nat list)))) = ([52,51,50,49]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l82}) then () else error "oracle dependency: l82"\<close>
lemma l83: "((if ((\<exists>x0\<in>set ([97,98]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([97,98]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([97,98]::nat list)))) = ([65,66]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l83}) then () else error "oracle dependency: l83"\<close>
lemma l84: "((if ((\<exists>x0\<in>set ([35,97,64,67]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([35,97,64,67]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([35,97,64,67]::nat list)))) = ([35,65,64,99]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l84}) then () else error "oracle dependency: l84"\<close>
lemma l85: "((if ((\<exists>x0\<in>set ([35,65,115,100,102,87,94,52,53]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([35,65,115,100,102,87,94,52,53]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([35,65,115,100,102,87,94,52,53]::nat list)))) = ([35,97,83,68,70,119,94,52,53]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l85}) then () else error "oracle dependency: l85"\<close>
lemma l86: "((if ((\<exists>x0\<in>set ([35,54,64,50]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([35,54,64,50]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([35,54,64,50]::nat list)))) = ([50,64,54,35]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l86}) then () else error "oracle dependency: l86"\<close>
lemma l87: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l87}) then () else error "oracle dependency: l87"\<close>
lemma l88: "((if ((\<exists>x0\<in>set ([35,36,97,94,68]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([35,36,97,94,68]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([35,36,97,94,68]::nat list)))) = ([35,36,65,94,100]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l88}) then () else error "oracle dependency: l88"\<close>
lemma l89: "((if ((\<exists>x0\<in>set ([35,99,99,99]::nat list). ((65 \<le> x0 \<and> x0 \<le> 90) \<or> (97 \<le> x0 \<and> x0 \<le> 122))) = True) then (map (\<lambda>x0::nat. if x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (if ((65 \<le> x0 \<and> x0 \<le> 90) = True) then (if (65 \<le> x0 \<and> x0 \<le> 90) then x0 + 32 else x0) else (if ((97 \<le> x0 \<and> x0 \<le> 122) = True) then (if (97 \<le> x0 \<and> x0 \<le> 122) then x0 - 32 else x0) else x0)) else undefined) ([35,99,99,99]::nat list)) else (foldl (\<lambda>x0::(nat list). if x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (\<lambda>x1::nat. if x1 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} then (x0 @ [x1]) else undefined) else undefined) ([]::nat list) (rev ([35,99,99,99]::nat list)))) = ([35,67,67,67]::nat list))"
  by ((intro allI impI; simp add: bridge_folds; fail) | ((auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l89}) then () else error "oracle dependency: l89"\<close>
lemma l90: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((5::nat) # ([]::nat list))) > (0::nat)) then (let x2 = ((((5::nat) # ([]::nat list)) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((5::nat) # ([]::nat list))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l90}) then () else error "oracle dependency: l90"\<close>
lemma l91: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l91}) then () else error "oracle dependency: l91"\<close>
lemma l92: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((3::nat) # ((2::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((3::nat) # ((2::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((3::nat) # ((2::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l92}) then () else error "oracle dependency: l92"\<close>
lemma l93: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ([]::nat list)))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ([]::nat list))))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ([]::nat list)))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l93}) then () else error "oracle dependency: l93"\<close>
lemma l94: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ((7::nat) # ([]::nat list))))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ((7::nat) # ([]::nat list)))))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ((7::nat) # ([]::nat list))))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l94}) then () else error "oracle dependency: l94"\<close>
lemma l95: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((3::nat) # ((2::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ((7::nat) # ([]::nat list))))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((3::nat) # ((2::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ((7::nat) # ([]::nat list)))))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((3::nat) # ((2::nat) # ((4::nat) # ((5::nat) # ((6::nat) # ((7::nat) # ([]::nat list))))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l95}) then () else error "oracle dependency: l95"\<close>
lemma l96: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ([]::nat list)) > (0::nat)) then (let x2 = ((([]::nat list) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ([]::nat list)))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l96}) then () else error "oracle dependency: l96"\<close>
lemma l97: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ([]::nat list))) > (0::nat)) then (let x2 = ((((1::nat) # ([]::nat list)) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ([]::nat list))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l97}) then () else error "oracle dependency: l97"\<close>
lemma l98: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l98}) then () else error "oracle dependency: l98"\<close>
lemma l99: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((3::nat) # ((2::nat) # ((1::nat) # ([]::nat list))))) > (0::nat)) then (let x2 = ((((3::nat) # ((2::nat) # ((1::nat) # ([]::nat list)))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((3::nat) # ((2::nat) # ((1::nat) # ([]::nat list))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l99}) then () else error "oracle dependency: l99"\<close>
lemma l100: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((2::nat) # ((2::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((2::nat) # ((2::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((2::nat) # ((2::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l100}) then () else error "oracle dependency: l100"\<close>
lemma l101: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l101}) then () else error "oracle dependency: l101"\<close>
lemma l102: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((2::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))) > (0::nat)) then (let x2 = ((((1::nat) # ((2::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((2::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l102}) then () else error "oracle dependency: l102"\<close>
lemma l103: "((let x0 = ((\<lambda>x0::unit. True) :: (unit \<Rightarrow> bool)) in (if ((length ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) > (0::nat)) then (let x2 = ((((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list))))) ! (0::nat)) :: nat) in (let x3 = (False :: bool) in (let x4 = (snd (foldl (\<lambda>state4 x4. if fst state4 then state4 else let x5 = snd state4 in (let x6 = ((snd x5) :: (nat \<times> bool)) in (let x7 = ((fst x6) :: nat) in (let x8 = ((snd x6) :: bool) in (if x7 < x4 then (let x9 = (x4 :: nat) in (let x10 = (False :: bool) in (False, ((None::bool option), (x9, x10))))) else if x7 = x4 then (if (x8 = True) then (True, ((Some False), (x7, x8))) else (let x9 = (True :: bool) in (False, ((None::bool option), (x7, x9))))) else (True, ((Some False), (x7, x8)))))))) (False, ((None::bool option), (x2, x3))) (drop (1::nat) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))))) in (let x5 = ((fst x4) :: (bool option)) in (case x5 of None => (x0 ()) | Some item6 => item6))))) else (x0 ()))) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l103}) then () else error "oracle dependency: l103"\<close>
lemma l104: "((let x0 = (([]::nat list) :: (nat list)) in (let x1 = (foldl (\<lambda>x2 x1. (if ((x1 mod (2::nat)) = (0::nat)) then ((foldl (\<lambda>x4 x3. (x4 * x3)) (1::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2) else ((foldl (\<lambda>x4 x3. (x4 + x3)) (0::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2))) x0 (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (5::nat)) - (1::nat))))) in (let x2 = (x1 :: (nat list)) in (rev x2)))) = ((1::nat) # ((2::nat) # ((6::nat) # ((24::nat) # ((15::nat) # ([]::nat list)))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l104}) then () else error "oracle dependency: l104"\<close>
lemma l105: "((let x0 = (([]::nat list) :: (nat list)) in (let x1 = (foldl (\<lambda>x2 x1. (if ((x1 mod (2::nat)) = (0::nat)) then ((foldl (\<lambda>x4 x3. (x4 * x3)) (1::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2) else ((foldl (\<lambda>x4 x3. (x4 + x3)) (0::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2))) x0 (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (7::nat)) - (1::nat))))) in (let x2 = (x1 :: (nat list)) in (rev x2)))) = ((1::nat) # ((2::nat) # ((6::nat) # ((24::nat) # ((15::nat) # ((720::nat) # ((28::nat) # ([]::nat list)))))))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l105}) then () else error "oracle dependency: l105"\<close>
lemma l106: "((let x0 = (([]::nat list) :: (nat list)) in (let x1 = (foldl (\<lambda>x2 x1. (if ((x1 mod (2::nat)) = (0::nat)) then ((foldl (\<lambda>x4 x3. (x4 * x3)) (1::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2) else ((foldl (\<lambda>x4 x3. (x4 + x3)) (0::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2))) x0 (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (1::nat)) - (1::nat))))) in (let x2 = (x1 :: (nat list)) in (rev x2)))) = ((1::nat) # ([]::nat list)))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l106}) then () else error "oracle dependency: l106"\<close>
lemma l107: "((let x0 = (([]::nat list) :: (nat list)) in (let x1 = (foldl (\<lambda>x2 x1. (if ((x1 mod (2::nat)) = (0::nat)) then ((foldl (\<lambda>x4 x3. (x4 * x3)) (1::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2) else ((foldl (\<lambda>x4 x3. (x4 + x3)) (0::nat) (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc x1) - (1::nat))))) # x2))) x0 (map (\<lambda>ri::nat. (1::nat) + ri) (bridge_indices ((Suc (3::nat)) - (1::nat))))) in (let x2 = (x1 :: (nat list)) in (rev x2)))) = ((1::nat) # ((2::nat) # ((6::nat) # ([]::nat list)))))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l107}) then () else error "oracle dependency: l107"\<close>
lemma l108: "((let x0 = ((sort (((10::rat) / (10 ^ (1::nat))) # (((20::rat) / (10 ^ (1::nat))) # (((39::rat) / (10 ^ (1::nat))) # (((40::rat) / (10 ^ (1::nat))) # (((50::rat) / (10 ^ (1::nat))) # (((22::rat) / (10 ^ (1::nat))) # ([]::rat list)))))))) :: (rat list)) in (let x1 = (snd (foldl (\<lambda>state1 x1. if fst state1 then state1 else let x2 = snd state1 in (let x4 = (x2 :: ((bool option) \<times> unit)) in (if ((abs ((x0 ! (x1 + (1::nat))) - (x0 ! x1))) < ((3::rat) / (10 ^ (1::nat)))) then (True, ((Some True), ())) else (False, ((None::bool option), ()))))) (False, ((None::bool option), ())) (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices (((length x0) - (1::nat)) - (0::nat)))))) in (let x2 = (x1 :: ((bool option) \<times> unit)) in (case (fst x2) of None => False | Some item3 => item3)))) = True)"
  by (simp only: bridge_indices_def; code_simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l108}) then () else error "oracle dependency: l108"\<close>
lemma l109: "((map (\<lambda>x0::nat. (x0 * (2::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((2::nat) # ((4::nat) # ((6::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l109}) then () else error "oracle dependency: l109"\<close>
lemma l110: "((let x0 = ((sort (((10::rat) / (10 ^ (1::nat))) # (((20::rat) / (10 ^ (1::nat))) # (((39::rat) / (10 ^ (1::nat))) # (((40::rat) / (10 ^ (1::nat))) # (((50::rat) / (10 ^ (1::nat))) # (((22::rat) / (10 ^ (1::nat))) # ([]::rat list)))))))) :: (rat list)) in (let x1 = (snd (foldl (\<lambda>state1 x1. if fst state1 then state1 else let x2 = snd state1 in (let x4 = (x2 :: ((bool option) \<times> unit)) in (if ((abs ((x0 ! (x1 + (1::nat))) - (x0 ! x1))) < ((5::rat) / (10 ^ (2::nat)))) then (True, ((Some True), ())) else (False, ((None::bool option), ()))))) (False, ((None::bool option), ())) (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices (((length x0) - (1::nat)) - (0::nat)))))) in (let x2 = (x1 :: ((bool option) \<times> unit)) in (case (fst x2) of None => False | Some item3 => item3)))) = False)"
  by (simp only: bridge_indices_def; code_simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l110}) then () else error "oracle dependency: l110"\<close>
lemma l111: "((let x0 = ((sort (((10::rat) / (10 ^ (1::nat))) # (((20::rat) / (10 ^ (1::nat))) # (((59::rat) / (10 ^ (1::nat))) # (((40::rat) / (10 ^ (1::nat))) # (((50::rat) / (10 ^ (1::nat))) # ([]::rat list))))))) :: (rat list)) in (let x1 = (snd (foldl (\<lambda>state1 x1. if fst state1 then state1 else let x2 = snd state1 in (let x4 = (x2 :: ((bool option) \<times> unit)) in (if ((abs ((x0 ! (x1 + (1::nat))) - (x0 ! x1))) < ((95::rat) / (10 ^ (2::nat)))) then (True, ((Some True), ())) else (False, ((None::bool option), ()))))) (False, ((None::bool option), ())) (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices (((length x0) - (1::nat)) - (0::nat)))))) in (let x2 = (x1 :: ((bool option) \<times> unit)) in (case (fst x2) of None => False | Some item3 => item3)))) = True)"
  by (simp only: bridge_indices_def; code_simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l111}) then () else error "oracle dependency: l111"\<close>
lemma l112: "((let x0 = ((sort (((10::rat) / (10 ^ (1::nat))) # (((20::rat) / (10 ^ (1::nat))) # (((59::rat) / (10 ^ (1::nat))) # (((40::rat) / (10 ^ (1::nat))) # (((50::rat) / (10 ^ (1::nat))) # ([]::rat list))))))) :: (rat list)) in (let x1 = (snd (foldl (\<lambda>state1 x1. if fst state1 then state1 else let x2 = snd state1 in (let x4 = (x2 :: ((bool option) \<times> unit)) in (if ((abs ((x0 ! (x1 + (1::nat))) - (x0 ! x1))) < ((8::rat) / (10 ^ (1::nat)))) then (True, ((Some True), ())) else (False, ((None::bool option), ()))))) (False, ((None::bool option), ())) (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices (((length x0) - (1::nat)) - (0::nat)))))) in (let x2 = (x1 :: ((bool option) \<times> unit)) in (case (fst x2) of None => False | Some item3 => item3)))) = False)"
  by (simp only: bridge_indices_def; code_simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l112}) then () else error "oracle dependency: l112"\<close>
lemma l113: "((let x0 = ((sort (((10::rat) / (10 ^ (1::nat))) # (((20::rat) / (10 ^ (1::nat))) # (((30::rat) / (10 ^ (1::nat))) # (((40::rat) / (10 ^ (1::nat))) # (((50::rat) / (10 ^ (1::nat))) # (((20::rat) / (10 ^ (1::nat))) # ([]::rat list)))))))) :: (rat list)) in (let x1 = (snd (foldl (\<lambda>state1 x1. if fst state1 then state1 else let x2 = snd state1 in (let x4 = (x2 :: ((bool option) \<times> unit)) in (if ((abs ((x0 ! (x1 + (1::nat))) - (x0 ! x1))) < ((1::rat) / (10 ^ (1::nat)))) then (True, ((Some True), ())) else (False, ((None::bool option), ()))))) (False, ((None::bool option), ())) (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices (((length x0) - (1::nat)) - (0::nat)))))) in (let x2 = (x1 :: ((bool option) \<times> unit)) in (case (fst x2) of None => False | Some item3 => item3)))) = True)"
  by (simp only: bridge_indices_def; code_simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l113}) then () else error "oracle dependency: l113"\<close>
lemma l114: "((let x0 = ((sort (((11::rat) / (10 ^ (1::nat))) # (((22::rat) / (10 ^ (1::nat))) # (((31::rat) / (10 ^ (1::nat))) # (((41::rat) / (10 ^ (1::nat))) # (((51::rat) / (10 ^ (1::nat))) # ([]::rat list))))))) :: (rat list)) in (let x1 = (snd (foldl (\<lambda>state1 x1. if fst state1 then state1 else let x2 = snd state1 in (let x4 = (x2 :: ((bool option) \<times> unit)) in (if ((abs ((x0 ! (x1 + (1::nat))) - (x0 ! x1))) < ((10::rat) / (10 ^ (1::nat)))) then (True, ((Some True), ())) else (False, ((None::bool option), ()))))) (False, ((None::bool option), ())) (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices (((length x0) - (1::nat)) - (0::nat)))))) in (let x2 = (x1 :: ((bool option) \<times> unit)) in (case (fst x2) of None => False | Some item3 => item3)))) = True)"
  by (simp only: bridge_indices_def; code_simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l114}) then () else error "oracle dependency: l114"\<close>
lemma l115: "((let x0 = ((sort (((11::rat) / (10 ^ (1::nat))) # (((22::rat) / (10 ^ (1::nat))) # (((31::rat) / (10 ^ (1::nat))) # (((41::rat) / (10 ^ (1::nat))) # (((51::rat) / (10 ^ (1::nat))) # ([]::rat list))))))) :: (rat list)) in (let x1 = (snd (foldl (\<lambda>state1 x1. if fst state1 then state1 else let x2 = snd state1 in (let x4 = (x2 :: ((bool option) \<times> unit)) in (if ((abs ((x0 ! (x1 + (1::nat))) - (x0 ! x1))) < ((5::rat) / (10 ^ (1::nat)))) then (True, ((Some True), ())) else (False, ((None::bool option), ()))))) (False, ((None::bool option), ())) (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices (((length x0) - (1::nat)) - (0::nat)))))) in (let x2 = (x1 :: ((bool option) \<times> unit)) in (case (fst x2) of None => False | Some item3 => item3)))) = False)"
  by (simp only: bridge_indices_def; code_simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l115}) then () else error "oracle dependency: l115"\<close>
lemma l116: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l116}) then () else error "oracle dependency: l116"\<close>
lemma l117: "(((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l117}) then () else error "oracle dependency: l117"\<close>
lemma l118: "(([]::nat list) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l118}) then () else error "oracle dependency: l118"\<close>
lemma l119: "((map (\<lambda>x0::nat. (x0 + (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((11::nat) # ((12::nat) # ((13::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l119}) then () else error "oracle dependency: l119"\<close>
lemma l120: "((map (\<lambda>x0::nat. (x0 + (1::nat))) ([]::nat list)) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l120}) then () else error "oracle dependency: l120"\<close>
lemma l121: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l121}) then () else error "oracle dependency: l121"\<close>
lemma l122: "((concat (map (\<lambda>x0::nat. (replicate x0 x0)) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))) = ((1::nat) # ((2::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((3::nat) # ([]::nat list))))))))"
  by (simp add: eval_nat_numeral)
ML \<open>if null (Thm_Deps.all_oracles @{thms l122}) then () else error "oracle dependency: l122"\<close>
lemma l123: "((concat (map (\<lambda>x0::nat. (x0 # ((x0 * (10::nat)) # ([]::nat list)))) ((1::nat) # ((2::nat) # ([]::nat list))))) = ((1::nat) # ((10::nat) # ((2::nat) # ((20::nat) # ([]::nat list))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l123}) then () else error "oracle dependency: l123"\<close>
lemma l124: "((concat (map (\<lambda>x0::nat. (x0 # ([]::nat list))) ([]::nat list))) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l124}) then () else error "oracle dependency: l124"\<close>
lemma l125: "((takeWhile (\<lambda>x0::nat. (x0 < (4::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l125}) then () else error "oracle dependency: l125"\<close>
lemma l126: "((takeWhile (\<lambda>x0::nat. (x0 < (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l126}) then () else error "oracle dependency: l126"\<close>
lemma l127: "((takeWhile (\<lambda>x0::nat. (x0 < (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l127}) then () else error "oracle dependency: l127"\<close>
lemma l128: "((dropWhile (\<lambda>x0::nat. (x0 < (4::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((4::nat) # ((5::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l128}) then () else error "oracle dependency: l128"\<close>
lemma l129: "((dropWhile (\<lambda>x0::nat. (x0 < (1::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l129}) then () else error "oracle dependency: l129"\<close>
lemma l130: "((dropWhile (\<lambda>x0::nat. (x0 < (10::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) = ([]::nat list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l130}) then () else error "oracle dependency: l130"\<close>
lemma l131: "((filter (\<lambda>x0::nat. ((x0 mod (2::nat)) = (0::nat))) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ([]::nat list)))))) = ((2::nat) # ((4::nat) # ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l131}) then () else error "oracle dependency: l131"\<close>
lemma l132: "((zip ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) ((10::nat) # ((20::nat) # ((30::nat) # ([]::nat list))))) = (((1::nat), (10::nat)) # (((2::nat), (20::nat)) # (((3::nat), (30::nat)) # ([]::(nat \<times> nat) list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l132}) then () else error "oracle dependency: l132"\<close>
lemma l133: "((zip ((1::nat) # ((2::nat) # ([]::nat list))) ((10::nat) # ((20::nat) # ((30::nat) # ([]::nat list))))) = (((1::nat), (10::nat)) # (((2::nat), (20::nat)) # ([]::(nat \<times> nat) list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l133}) then () else error "oracle dependency: l133"\<close>
lemma l134: "((zip ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list)))) ([]::nat list)) = ([]::(nat \<times> nat) list))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l134}) then () else error "oracle dependency: l134"\<close>
lemma l135: "((foldl (\<lambda>x0::int. (\<lambda>x1::int. (x0 + x1))) (0::int) (map (\<lambda>x0::(int \<times> int). ((fst x0) * (snd x0))) (zip ((1::int) # ((2::int) # ((3::int) # ([]::int list)))) ((4::int) # ((5::int) # ((6::int) # ([]::int list))))))) = (32::int))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l135}) then () else error "oracle dependency: l135"\<close>
lemma l136: "((foldl (\<lambda>x0::int. (\<lambda>x1::int. (x0 + x1))) (0::int) (map (\<lambda>x0::(int \<times> int). ((fst x0) * (snd x0))) (zip ((1::int) # ((0::int) # ((- (1::int)) # ([]::int list)))) ((1::int) # ((1::int) # ((1::int) # ([]::int list))))))) = (0::int))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l136}) then () else error "oracle dependency: l136"\<close>
lemma l137: "((foldl (\<lambda>x0::int. (\<lambda>x1::int. (x0 + x1))) (0::int) (map (\<lambda>x0::(int \<times> int). ((fst x0) * (snd x0))) (zip ([]::int list) ([]::int list)))) = (0::int))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l137}) then () else error "oracle dependency: l137"\<close>
lemma l138: "((let x0 = (([]::(nat \<times> nat) list) :: ((nat \<times> nat) list)) in (let x1 = ((0::nat) :: nat) in (let x2 = ((0::nat) :: nat) in (let x3 = (foldl (\<lambda>x4 x3. (if (((snd (snd x4)) = (0::nat)) = True) then ((fst x4), (x3, (1::nat))) else (if ((x3 = (fst (snd x4))) = True) then ((fst x4), ((fst (snd x4)), ((snd (snd x4)) + (1::nat)))) else ((((fst (snd x4)), (snd (snd x4))) # (fst x4)), (x3, (1::nat)))))) (x0, (x1, x2)) ((1::nat) # ((1::nat) # ((2::nat) # ((3::nat) # ((3::nat) # ((3::nat) # ((2::nat) # ((2::nat) # ([]::nat list)))))))))) in (let x4 = ((fst x3) :: ((nat \<times> nat) list)) in (let x5 = ((snd x3) :: (nat \<times> nat)) in (let x6 = ((fst x5) :: nat) in (let x7 = ((snd x5) :: nat) in (let x8 = ((\<lambda>x8::unit. (\<lambda>x9::((nat \<times> nat) list). (rev x9))) :: (unit \<Rightarrow> (((nat \<times> nat) list) \<Rightarrow> ((nat \<times> nat) list)))) in (if (x7 > (0::nat)) then (let x9 = (((x6, x7) # x4) :: ((nat \<times> nat) list)) in ((x8 ()) x9)) else ((x8 ()) x4))))))))))) = (((1::nat), (2::nat)) # (((2::nat), (1::nat)) # (((3::nat), (3::nat)) # (((2::nat), (2::nat)) # ([]::(nat \<times> nat) list))))))"
  by code_simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l138}) then () else error "oracle dependency: l138"\<close>
lemma l139: "((let x0 = (([]::(nat \<times> nat) list) :: ((nat \<times> nat) list)) in (let x1 = ((0::nat) :: nat) in (let x2 = ((0::nat) :: nat) in (let x3 = (foldl (\<lambda>x4 x3. (if (((snd (snd x4)) = (0::nat)) = True) then ((fst x4), (x3, (1::nat))) else (if ((x3 = (fst (snd x4))) = True) then ((fst x4), ((fst (snd x4)), ((snd (snd x4)) + (1::nat)))) else ((((fst (snd x4)), (snd (snd x4))) # (fst x4)), (x3, (1::nat)))))) (x0, (x1, x2)) ([]::nat list)) in (let x4 = ((fst x3) :: ((nat \<times> nat) list)) in (let x5 = ((snd x3) :: (nat \<times> nat)) in (let x6 = ((fst x5) :: nat) in (let x7 = ((snd x5) :: nat) in (let x8 = ((\<lambda>x8::unit. (\<lambda>x9::((nat \<times> nat) list). (rev x9))) :: (unit \<Rightarrow> (((nat \<times> nat) list) \<Rightarrow> ((nat \<times> nat) list)))) in (if (x7 > (0::nat)) then (let x9 = (((x6, x7) # x4) :: ((nat \<times> nat) list)) in ((x8 ()) x9)) else ((x8 ()) x4))))))))))) = ([]::(nat \<times> nat) list))"
  by code_simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l139}) then () else error "oracle dependency: l139"\<close>
lemma l140: "((let x0 = (([]::(nat \<times> nat) list) :: ((nat \<times> nat) list)) in (let x1 = ((0::nat) :: nat) in (let x2 = ((0::nat) :: nat) in (let x3 = (foldl (\<lambda>x4 x3. (if (((snd (snd x4)) = (0::nat)) = True) then ((fst x4), (x3, (1::nat))) else (if ((x3 = (fst (snd x4))) = True) then ((fst x4), ((fst (snd x4)), ((snd (snd x4)) + (1::nat)))) else ((((fst (snd x4)), (snd (snd x4))) # (fst x4)), (x3, (1::nat)))))) (x0, (x1, x2)) ((5::nat) # ([]::nat list))) in (let x4 = ((fst x3) :: ((nat \<times> nat) list)) in (let x5 = ((snd x3) :: (nat \<times> nat)) in (let x6 = ((fst x5) :: nat) in (let x7 = ((snd x5) :: nat) in (let x8 = ((\<lambda>x8::unit. (\<lambda>x9::((nat \<times> nat) list). (rev x9))) :: (unit \<Rightarrow> (((nat \<times> nat) list) \<Rightarrow> ((nat \<times> nat) list)))) in (if (x7 > (0::nat)) then (let x9 = (((x6, x7) # x4) :: ((nat \<times> nat) list)) in ((x8 ()) x9)) else ((x8 ()) x4))))))))))) = (((5::nat), (1::nat)) # ([]::(nat \<times> nat) list)))"
  by code_simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l140}) then () else error "oracle dependency: l140"\<close>
lemma l141: "((let x0 = ((0::nat) :: nat) in (let x1 = (foldl (\<lambda>x2 x1. (x2 + x1)) x0 (map (\<lambda>ri::nat. (0::nat) + ri) (bridge_indices ((5::nat) - (0::nat))))) in (let x2 = (x1 :: nat) in x2))) = (10::nat))"
  by (simp add: upt_conv_Cons)
ML \<open>if null (Thm_Deps.all_oracles @{thms l141}) then () else error "oracle dependency: l141"\<close>
end
