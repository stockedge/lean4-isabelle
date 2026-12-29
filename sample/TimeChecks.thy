theory Replay imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "((60::int) = (60::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((nat (((60::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int))) = (0::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((((- (2::int)) * 60) + ((1::int) * 1)) = (- (119::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((nat (((0::int) - (1::int)) mod ((31::int) - (1::int) + 1) + (1::int))) = (31::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
end
