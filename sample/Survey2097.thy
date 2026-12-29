theory Survey2097 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_rev_acc [simp]:
  "xs \<in> lists A \<Longrightarrow> ys \<in> lists A \<Longrightarrow>
    rec_list (\<lambda>zs. if zs \<in> lists A then zs else undefined)
      (\<lambda>x _ r zs. if zs \<in> lists A then r (x # zs) else undefined) xs ys = rev xs @ ys"
  by (induction xs arbitrary: ys) auto
lemma bridge_append_acc [simp]:
  "ys \<in> lists A \<Longrightarrow>
    rec_list (\<lambda>zs. if zs \<in> lists A then zs else undefined)
      (\<lambda>x _ r zs. if zs \<in> lists A then x # r zs else undefined) xs ys = xs @ ys"
  by (induction xs) auto
lemma l0: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::('a0 list). x2 \<in> (lists A0) \<longrightarrow> ((rec_list (0::nat) (\<lambda>arg3 rest3 prior3. ((1::nat) + prior3)) (x1 # x2)) = ((1::nat) + (rec_list (0::nat) (\<lambda>arg3 rest3 prior3. ((1::nat) + prior3)) x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::('a0 list). x4 \<in> (lists A0) \<longrightarrow> ((rec_list (0::nat) (\<lambda>arg5 rest5 prior5. ((1::nat) + prior5)) (x1 # (x2 # (x3 # x4)))) = ((1::nat) + ((1::nat) + ((1::nat) + (rec_list (0::nat) (\<lambda>arg5 rest5 prior5. ((1::nat) + prior5)) x4))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::('a0 list). x2 \<in> (lists A0) \<longrightarrow> ((rec_list (0::nat) (\<lambda>arg3 rest3 prior3. ((1::nat) + prior3)) (x1 # x2)) = ((1::nat) + (rec_list (0::nat) (\<lambda>arg3 rest3 prior3. ((1::nat) + prior3)) x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::('a0 list). x4 \<in> (lists A0) \<longrightarrow> ((rec_list (0::nat) (\<lambda>arg5 rest5 prior5. ((1::nat) + prior5)) (x1 # (x2 # (x3 # x4)))) = ((1::nat) + ((1::nat) + ((1::nat) + (rec_list (0::nat) (\<lambda>arg5 rest5 prior5. ((1::nat) + prior5)) x4))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ([]::unit list)) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "((rec_list (0::nat) (\<lambda>arg0 rest0 prior0. ((1::nat) + prior0)) ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))))) = (5::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::('a0 list). x2 \<in> (lists A0) \<longrightarrow> ((rec_list (0::nat) (\<lambda>arg3 rest3 prior3. ((1::nat) + prior3)) (x1 # x2)) = ((1::nat) + (rec_list (0::nat) (\<lambda>arg3 rest3 prior3. ((1::nat) + prior3)) x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::('a0 list). x4 \<in> (lists A0) \<longrightarrow> ((rec_list (0::nat) (\<lambda>arg5 rest5 prior5. ((1::nat) + prior5)) (x1 # (x2 # (x3 # x4)))) = ((1::nat) + ((1::nat) + ((1::nat) + (rec_list (0::nat) (\<lambda>arg5 rest5 prior5. ((1::nat) + prior5)) x4))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::nat. ((rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0) = (rec_nat (0::nat) (\<lambda>arg1 prior1. ((if True then (1::nat) else (2::nat)) + prior1)) x0)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::nat. ((rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0) = (rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>x0::nat. ((rec_nat (0::nat) (\<lambda>arg1 prior1. ((if True then (1::nat) else (2::nat)) + prior1)) x0) = (rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>x0::nat. ((rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0) = (rec_nat (0::nat) (\<lambda>arg1 prior1. ((if True then (1::nat) else (2::nat)) + prior1)) x0)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>x0::nat. ((rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0) = (rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>x0::nat. ((rec_nat (0::nat) (\<lambda>arg1 prior1. ((if True then (1::nat) else (2::nat)) + prior1)) x0) = (rec_nat (0::nat) (\<lambda>arg1 prior1. ((1::nat) + prior1)) x0)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
end
