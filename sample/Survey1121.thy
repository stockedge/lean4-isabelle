theory Survey1121 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "((\<forall>x2::'r::comm_semiring_1. (\<forall>x3::nat. (\<forall>x4::nat. (((of_nat (x3 + x4)::'r::comm_semiring_1) * x2) = (((of_nat x3::'r::comm_semiring_1) * x2) + ((of_nat x4::'r::comm_semiring_1) * x2)))))) \<and> (\<forall>x2::unit. (\<forall>x3::nat. (\<forall>x4::nat. (() = ())))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((\<forall>x2::'r::comm_semiring_1. (\<forall>x3::nat. (\<forall>x4::nat. (((of_nat (x3 * x4)::'r::comm_semiring_1) * x2) = ((of_nat x3::'r::comm_semiring_1) * ((of_nat x4::'r::comm_semiring_1) * x2)))))) \<and> (\<forall>x2::unit. (\<forall>x3::nat. (\<forall>x4::nat. (() = ())))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((\<forall>x2::'r::comm_semiring_1. (\<forall>x3::'r::comm_semiring_1. (\<forall>x4::nat. (\<forall>x5::nat. (((of_nat (x4 * x5)::'r::comm_semiring_1) * (x2 * x3)) = (((of_nat x4::'r::comm_semiring_1) * x2) * ((of_nat x5::'r::comm_semiring_1) * x3))))))) \<and> (\<forall>x2::unit. (\<forall>x3::unit. (\<forall>x4::nat. (\<forall>x5::nat. (() = ()))))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((\<forall>x2::nat. (\<forall>x3::nat. (\<forall>x4::'r::comm_ring_1. (((of_nat (x2 + x3)::'r::comm_ring_1) * x4) = (((of_nat x2::'r::comm_ring_1) * x4) + ((of_nat x3::'r::comm_ring_1) * x4)))))) \<and> (\<forall>x2::nat. (\<forall>x3::nat. (\<forall>x4::unit. (() = ())))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((\<forall>x2::nat. (\<forall>x3::nat. (\<forall>x4::'r::comm_ring_1. (((of_nat (x2 * x3)::'r::comm_ring_1) * x4) = ((of_nat x2::'r::comm_ring_1) * ((of_nat x3::'r::comm_ring_1) * x4)))))) \<and> (\<forall>x2::nat. (\<forall>x3::nat. (\<forall>x4::unit. (() = ())))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::'r::comm_ring_1. (\<forall>x4::nat. (\<forall>x5::nat. (((of_nat (x4 * x5)::'r::comm_ring_1) * (x2 * x3)) = (((of_nat x4::'r::comm_ring_1) * x2) * ((of_nat x5::'r::comm_ring_1) * x3))))))) \<and> (\<forall>x2::unit. (\<forall>x3::unit. (\<forall>x4::nat. (\<forall>x5::nat. (() = ()))))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::int. (\<forall>x4::int. (((of_int (x3 + x4)::'r::comm_ring_1) * x2) = (((of_int x3::'r::comm_ring_1) * x2) + ((of_int x4::'r::comm_ring_1) * x2)))))) \<and> (\<forall>x2::unit. (\<forall>x3::int. (\<forall>x4::int. (() = ())))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::int. (\<forall>x4::int. (((of_int (x3 * x4)::'r::comm_ring_1) * x2) = ((of_int x3::'r::comm_ring_1) * ((of_int x4::'r::comm_ring_1) * x2)))))) \<and> (\<forall>x2::unit. (\<forall>x3::int. (\<forall>x4::int. (() = ())))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::'r::comm_ring_1. (\<forall>x4::int. (\<forall>x5::int. (((of_int (x4 * x5)::'r::comm_ring_1) * (x2 * x3)) = (((of_int x4::'r::comm_ring_1) * x2) * ((of_int x5::'r::comm_ring_1) * x3))))))) \<and> (\<forall>x2::unit. (\<forall>x3::unit. (\<forall>x4::int. (\<forall>x5::int. (() = ()))))))"
  by (auto simp: algebra_simps)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
end
