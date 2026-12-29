theory Survey1268 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_lt_two: "x < (2::nat) \<longleftrightarrow> x = 0 \<or> x = 1"
  by presburger
lemma l0: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (\<forall>x1::nat. x1 < (2::nat) \<longrightarrow> (((((x0 + x1) mod (2::nat)) ^ (2::nat)) mod (2::nat)) = ((x0 + x1) mod (2::nat)))))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (((x0 ^ (2::nat)) mod (2::nat)) = x0))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (\<forall>x1::nat. x1 < (2::nat) \<longrightarrow> (((((x0 ^ (2::nat)) mod (2::nat)) + ((x1 ^ (2::nat)) mod (2::nat))) mod (2::nat)) = ((x0 + x1) mod (2::nat)))))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (\<forall>x1::nat. x1 < (2::nat) \<longrightarrow> (((((x0 * x1) mod (2::nat)) + ((x0 * x1) mod (2::nat))) mod (2::nat)) = ((0::nat) mod (2::nat)))))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (\<forall>x1::nat. x1 < (2::nat) \<longrightarrow> (((((x0 + x1) mod (2::nat)) ^ (2::nat)) mod (2::nat)) = ((((x0 ^ (2::nat)) mod (2::nat)) + ((x1 ^ (2::nat)) mod (2::nat))) mod (2::nat)))))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (((x0 ^ (4::nat)) mod (2::nat)) = x0))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. x0 < (2::nat) \<longrightarrow> (((x0 ^ (8::nat)) mod (2::nat)) = x0))"
  by ((auto simp: bridge_lt_two; fail) | auto)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
end
