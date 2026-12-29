theory Survey1512 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
definition bridge_powmod :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "bridge_powmod b e m = b ^ e mod m"
lemma bridge_powmod_zero [simp]: "bridge_powmod b 0 m = 1 mod m"
  by (simp add: bridge_powmod_def)
lemma bridge_powmod_one [simp]: "bridge_powmod b (Suc 0) m = b mod m"
  by (simp add: bridge_powmod_def)
lemma bridge_powmod_even [simp]:
  "bridge_powmod b (numeral (Num.Bit0 k)) m = (bridge_powmod b (numeral k) m)^2 mod m"
  by (simp only: bridge_powmod_def power_mod; simp only: power2_eq_square; simp only: power_numeral_even Let_def)
lemma bridge_powmod_odd [simp]:
  "bridge_powmod b (numeral (Num.Bit1 k)) m = b * ((bridge_powmod b (numeral k) m)^2 mod m) mod m"
  by (simp only: bridge_powmod_def power_mod mod_mult_right_eq; simp only: power2_eq_square; simp only: power_numeral_odd Let_def mult.assoc)
lemma l0: "((bridge_powmod (0::nat) (0::nat) (1::nat)) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((bridge_powmod (3::nat) (4::nat) (0::nat)) = (81::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((bridge_powmod (2::nat) (10::nat) (0::nat)) = (1024::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((bridge_powmod (3::nat) (100::nat) (101::nat)) = (1::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((bridge_powmod (3::nat) (100::nat) (101::nat)) = (1::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((bridge_powmod (3::nat) (1000::nat) (1000003::nat)) = (73216::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((bridge_powmod (3::nat) (1000::nat) (1000003::nat)) = (73216::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((bridge_powmod (7::nat) (65537::nat) (1000003::nat)) = (881993::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((bridge_powmod (3::nat) ((2::nat) ^ (40::nat)) (1000003::nat)) = (378344::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((bridge_powmod (3::nat) ((10::nat) ^ (12::nat)) (1000003::nat)) = (81::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((bridge_powmod (2::nat) ((2::nat) ^ (200::nat)) (1000000007::nat)) = (988385428::nat))"
  by simp
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((bridge_powmod (0::nat) (5::nat) (7::nat)) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((bridge_powmod x0 x1 x2) = ((x0 ^ x1) mod x2)))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (simp only: bridge_powmod_def)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "((bridge_powmod (1::nat) (0::nat) (5::nat)) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "((bridge_powmod (1::nat) (17::nat) (5::nat)) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "((bridge_powmod (2::nat) (10::nat) (1::nat)) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "((bridge_powmod (100::nat) (0::nat) (1::nat)) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((bridge_powmod (2::nat) (10::nat) (3::nat)) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((bridge_powmod (3::nat) (4::nat) (5::nat)) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((bridge_powmod (7::nat) (5::nat) (13::nat)) = (11::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
end
