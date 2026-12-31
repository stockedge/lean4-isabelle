theory Survey1297 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_eq_true: "P \<Longrightarrow> P = True" for P
  by blast
lemma bridge_eq_false: "\<not> P \<Longrightarrow> P = False" for P
  by blast
lemma l0: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x3::'r::comm_ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (() = ())))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x3::'r::comm_ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> (() = ())))))))"
  by (auto; subgoal_tac "x2 = int x3"; (simp | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_int (int x3)::'r::comm_ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> (() = ())))))))"
  by (auto; subgoal_tac "x2 = int x3"; (simp | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'r::ring_1) = (of_nat x3::'r::ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (() = ())))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> ((of_int x2::'r::ring_1) = (of_nat x3::'r::ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> (() = ())))))))"
  by (auto; subgoal_tac "x2 = int x3"; (simp | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'f::field) = (of_nat x3::'f::field)))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::int. (\<forall>x1::nat. ((x0 = (int x1)) \<longrightarrow> ((of_int x0::rat) = (of_nat x1::rat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::int. (\<forall>x1::nat. ((x0 = (int x1)) \<longrightarrow> ((if (0::int) \<le> x0 then ((nat (abs x0)) mod (5::nat)) else (((5::nat) - ((nat (abs x0)) mod (5::nat))) mod (5::nat))) = (x1 mod (5::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x3::'r::comm_ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (() = ())))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((\<forall>x2::int. (\<forall>x3::nat. (((int x3) = x2) \<longrightarrow> ((of_nat x3::'r::comm_ring_1) = (of_int x2::'r::comm_ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. (((int x3) = x2) \<longrightarrow> (() = ())))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((\<forall>x2::nat. ((of_int (int x2)::'r::comm_ring_1) = (of_nat x2::'r::comm_ring_1))) \<and> (\<forall>x2::nat. (() = ())))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((\<forall>x2::int. (\<forall>x3::nat. (((int x3) = x2) \<longrightarrow> ((of_nat x3::'r::comm_ring_1) = (of_int x2::'r::comm_ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. (((int x3) = x2) \<longrightarrow> (() = ())))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_int (int x3)::'r::comm_ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (() = ())))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> x2) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x3::'r::comm_ring_1)))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> x2) \<longrightarrow> (() = ()))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (((of_int x2::'r::comm_ring_1) \<noteq> (of_nat x3::'r::comm_ring_1)) \<longrightarrow> False)))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((() \<noteq> ()) \<longrightarrow> False)))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> ((x2 * (of_int x3::'r::comm_ring_1)) = (x2 * (of_nat x4::'r::comm_ring_1))))))) \<and> (\<forall>x2::unit. (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> (() = ()))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "((\<forall>x2::('r::comm_ring_1 \<Rightarrow> nat). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> ((x2 (of_int x3::'r::comm_ring_1)) = (x2 (of_nat x4::'r::comm_ring_1))))))) \<and> (\<forall>x2::(unit \<Rightarrow> nat). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> ((x2 ()) = (x2 ())))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((\<forall>x2::int. (\<forall>x3::nat. (\<forall>x4::nat. ((x2 = (int x3)) \<longrightarrow> ((x3 = x4) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x4::'r::comm_ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. (\<forall>x4::nat. ((x2 = (int x3)) \<longrightarrow> ((x3 = x4) \<longrightarrow> (() = ())))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x3::'r::comm_ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> (() = ())))))))"
  by (auto; subgoal_tac "x2 = int x3"; (simp | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_int (int x3)::'r::comm_ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> (() = ())))))))"
  by (auto; subgoal_tac "x2 = int x3"; (simp | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'r::ring_1) = (of_nat x3::'r::ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (() = ())))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> ((of_int x2::'r::ring_1) = (of_nat x3::'r::ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> (x2 + (1::int))) \<longrightarrow> (((2::int) dvd ((int x3) - x2)) \<longrightarrow> (() = ())))))))"
  by (auto; subgoal_tac "x2 = int x3"; (simp | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "((\<forall>x2::nat. ((of_int (int x2)::'r::comm_ring_1) = (of_nat x2::'r::comm_ring_1))) \<and> (\<forall>x2::nat. (() = ())))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'f::field) = (of_nat x3::'f::field)))))"
  by (auto simp: field_simps algebra_simps divide_simps; (algebra | simp_all add: field_simps algebra_simps divide_simps))
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::int. (\<forall>x1::nat. ((x0 = (int x1)) \<longrightarrow> ((of_int x0::rat) = (of_nat x1::rat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::int. (\<forall>x1::nat. ((x0 = (int x1)) \<longrightarrow> ((if (0::int) \<le> x0 then ((nat (abs x0)) mod (5::nat)) else (((5::nat) - ((nat (abs x0)) mod (5::nat))) mod (5::nat))) = (x1 mod (5::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger | (subst of_nat_le_iff[symmetric, where 'a=int], simp))?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_int (int x3)::'r::comm_ring_1))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (() = ())))))"
  apply (rule conjI)
  apply (rule allI)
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
  apply (simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> x2) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x3::'r::comm_ring_1)))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 \<le> (int x3)) \<longrightarrow> (((int x3) \<le> x2) \<longrightarrow> (() = ()))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "((\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> (((of_int x2::'r::comm_ring_1) \<noteq> (of_nat x3::'r::comm_ring_1)) \<longrightarrow> False)))) \<and> (\<forall>x2::int. (\<forall>x3::nat. ((x2 = (int x3)) \<longrightarrow> ((() \<noteq> ()) \<longrightarrow> False)))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> ((x2 * (of_int x3::'r::comm_ring_1)) = (x2 * (of_nat x4::'r::comm_ring_1))))))) \<and> (\<forall>x2::unit. (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> (() = ()))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "((\<forall>x2::('r::comm_ring_1 \<Rightarrow> nat). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> ((x2 (of_int x3::'r::comm_ring_1)) = (x2 (of_nat x4::'r::comm_ring_1))))))) \<and> (\<forall>x2::(unit \<Rightarrow> nat). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::int. (\<forall>x4::nat. ((x3 = (int x4)) \<longrightarrow> ((x2 ()) = (x2 ())))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "((\<forall>x2::int. (\<forall>x3::nat. (\<forall>x4::nat. ((x2 = (int x3)) \<longrightarrow> ((x3 = x4) \<longrightarrow> ((of_int x2::'r::comm_ring_1) = (of_nat x4::'r::comm_ring_1))))))) \<and> (\<forall>x2::int. (\<forall>x3::nat. (\<forall>x4::nat. ((x2 = (int x3)) \<longrightarrow> ((x3 = x4) \<longrightarrow> (() = ())))))))"
  by (auto; (algebra | presburger))
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
end
