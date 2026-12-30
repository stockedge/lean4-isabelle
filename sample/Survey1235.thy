theory Survey1235 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_eq_true: "P \<Longrightarrow> P = True" for P
  by blast
lemma bridge_eq_false: "\<not> P \<Longrightarrow> P = False" for P
  by blast
lemma l0: "(\<forall>x0::bool. (\<forall>x1::bool. ((\<not> (x0 \<or> x1)) \<longrightarrow> (\<not> x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. x0 \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)} \<longrightarrow> ((x0 = (97::nat)) \<longrightarrow> (x0 = (97::nat))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule ccontr)
  apply (rule iffD1)
  apply (rule HOL.trans)
  apply (rule HOL.sym)
  apply (rule bridge_eq_true)
  apply (rule HOL.trans)
  apply (rule arg_cong)
  apply (assumption | simp)
  apply (rule refl | simp)
  apply (rule bridge_eq_false)
  apply (assumption | simp)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::(nat list). x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) \<longrightarrow> ((x0 = (([97,98]::nat list) @ ([99]::nat list))) \<longrightarrow> (x0 = ([97,98,99]::nat list))))"
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule ccontr)
  apply (rule iffD1)
  apply (rule HOL.trans)
  apply (rule HOL.sym)
  apply (rule bridge_eq_true)
  apply (rule iffD1)
  apply (rule arg_cong)
  apply (rule refl | simp)
  apply (assumption | simp)
  apply (rule bridge_eq_false)
  apply (assumption | simp)
  apply (rule TrueI)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. x0 < 2 ^ (8::nat) \<longrightarrow> ((x0 = ((((3::nat) mod (2 ^ (8::nat))) + ((5::nat) mod (2 ^ (8::nat)))) mod (2 ^ (8::nat)))) \<longrightarrow> (x0 = ((8::nat) mod (2 ^ (8::nat))))))"
  by ((simp add: mod_mult_left_eq div_mult2_eq[symmetric] mult.assoc; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (((x0 + (1::nat)) + (1::nat)) = (x0 + (2::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. ((((x0 + (1::nat)) + (1::nat)) = (5::nat)) \<longrightarrow> (x0 = (3::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::(nat list). (((length x0) = (3::nat)) \<longrightarrow> (x0 \<noteq> ([]::nat list))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::(nat list). (\<forall>x1::nat. ((x1 < (length x0)) \<longrightarrow> (((x0 ! x1) = (7::nat)) \<longrightarrow> ((if x1 < length x0 then Some (x0 ! x1) else None) = (Some (7::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. ((((2::nat) * x0) = (6::nat)) \<longrightarrow> (x0 = (3::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. ((x0 \<longrightarrow> x1) \<longrightarrow> ((x1 \<longrightarrow> x2) \<longrightarrow> (x0 \<longrightarrow> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::nat. (\<forall>x1::nat. ((\<not> (x0 \<le> x1)) \<longrightarrow> (x1 < x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::nat. ((x0 + (0::nat)) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 \<le> x1) \<longrightarrow> (\<not> (x1 < x0)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 + (0::nat)) = x1) \<longrightarrow> (x1 = x0))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::int. (\<forall>x1::int. ((((2::int) * x0) = ((4::int) * x1)) \<longrightarrow> (x0 = ((2::int) * x1)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::nat. x0 < (5::nat) \<longrightarrow> (\<forall>x1::nat. x1 < (5::nat) \<longrightarrow> ((((((((3::nat) mod (5::nat)) * x0) mod (5::nat)) + ((1::nat) mod (5::nat))) mod (5::nat)) = ((0::nat) mod (5::nat))) \<longrightarrow> (x0 = ((3::nat) mod (5::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::nat. ((((3::nat) mod (5::nat)) = x0) \<longrightarrow> (x0 = (3::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::(nat \<Rightarrow> nat). (\<forall>x1::nat. (((let x2 = ((x1 + (0::nat)) :: nat) in (x0 x2)) = (1::nat)) \<longrightarrow> ((x0 x1) = (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::(nat option). (((case x0 of None \<Rightarrow> (0::nat) | Some item1 \<Rightarrow> (item1 + (0::nat))) = (1::nat)) \<longrightarrow> (x0 \<noteq> (None::nat option))))"
  by ((auto split: option.splits if_splits; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::nat. (\<forall>x1::nat. (((if (x0 < x1) then (x0 + (0::nat)) else ((0::nat) + x1)) = (7::nat)) \<longrightarrow> ((x0 = (7::nat)) \<or> (x1 = (7::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x0::nat. (((Suc x0) + (1::nat)) = (x0 + (2::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
end
