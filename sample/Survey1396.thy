theory Survey1396 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
datatype bridge_data0 = BridgeC0_0 "nat" | BridgeC0_1 bridge_data0 bridge_data0
lemma l0: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((x0 * (x1 * x2)) = (x1 * (x0 * x2))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (subst mult.assoc[symmetric])
  apply (subst mult.commute)
  apply (subst mult.assoc)
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
end
