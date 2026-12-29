theory Survey639 imports Main "HOL.Rat" begin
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
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::'a0. x1 \<in> A0 \<longrightarrow> (\<forall>x2::('a0 list). x2 \<in> (lists A0) \<longrightarrow> (\<forall>x3::('a0 list). x3 \<in> (lists A0) \<longrightarrow> (((rec_list (\<lambda>x4::('a0 list). if x4 \<in> (lists A0) then x4 else undefined) (\<lambda>arg4 rest4 prior4. (\<lambda>x7::('a0 list). if x7 \<in> (lists A0) then (arg4 # (prior4 x7)) else undefined)) (x1 # x2)) x3) = (x1 # ((rec_list (\<lambda>x4::('a0 list). if x4 \<in> (lists A0) then x4 else undefined) (\<lambda>arg4 rest4 prior4. (\<lambda>x7::('a0 list). if x7 \<in> (lists A0) then (arg4 # (prior4 x7)) else undefined)) x2) x3)))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 list). x1 \<in> (lists A0) \<longrightarrow> (((rec_list (\<lambda>x2::('a0 list). if x2 \<in> (lists A0) then x2 else undefined) (\<lambda>arg2 rest2 prior2. (\<lambda>x5::('a0 list). if x5 \<in> (lists A0) then (arg2 # (prior2 x5)) else undefined)) ([]::'a0 list)) x1) = x1)))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::bool. ((if True then (if False then (if x0 then (0::nat) else (2::nat)) else (1::nat)) else (if x0 then (3::nat) else (if False then (2::nat) else (0::nat)))) = (1::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::bool. ((if x0 then (if True then (if False then (0::nat) else (2::nat)) else (1::nat)) else (if False then (3::nat) else (if True then (2::nat) else (0::nat)))) = (2::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::bool. ((if False then (if x0 then (if True then (0::nat) else (2::nat)) else (1::nat)) else (if True then (3::nat) else (if x0 then (2::nat) else (0::nat)))) = (3::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((if False then (if False then (if False then (0::nat) else (2::nat)) else (1::nat)) else (if False then (3::nat) else (if False then (2::nat) else (0::nat)))) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((if True then (if True then (if True then (0::nat) else (2::nat)) else (1::nat)) else (if True then (3::nat) else (if True then (2::nat) else (0::nat)))) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(((rec_list (\<lambda>x0::(nat list). x0) (\<lambda>arg0 rest0 prior0. (\<lambda>x3::(nat list). (arg0 # (prior0 x3)))) ((1::nat) # ((2::nat) # ([]::nat list)))) ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list))))) = ((1::nat) # ((2::nat) # ((3::nat) # ((4::nat) # ((5::nat) # ([]::nat list)))))))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. (\<forall>x1::nat. ((if ((x1 + (1::nat)) = (0::nat)) then (0::nat) else (if ((x0 + (1::nat)) = (0::nat)) then (1::nat) else (0::nat))) = (0::nat))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::nat. ((if ((0::nat) = (0::nat)) then (0::nat) else (if (x0 = (0::nat)) then (1::nat) else (0::nat))) = (0::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::nat. ((if ((x0 + (1::nat)) = (0::nat)) then (0::nat) else (if ((0::nat) = (0::nat)) then (1::nat) else (0::nat))) = (1::nat)))"
  apply (rule allI)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
end
