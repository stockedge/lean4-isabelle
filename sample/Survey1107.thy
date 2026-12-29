theory Survey1107 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_double: "(a mod m + a mod m) mod m = (2*a) mod m" for a m :: nat
  by (metis mult_2 mod_add_eq)
lemma l0: "(\<forall>x0::nat. x0 < 2 ^ 8 \<longrightarrow> (let x1 = ((x0 mod (2 ^ 16)) :: nat) in (let x2 = (((x1 + x1) mod (2 ^ 16::nat)) :: nat) in (let x3 = (((x2 + x2) mod (2 ^ 16::nat)) :: nat) in (let x4 = (((x3 + x3) mod (2 ^ 16::nat)) :: nat) in (let x5 = (((x4 + x4) mod (2 ^ 16::nat)) :: nat) in (let x6 = (((x5 + x5) mod (2 ^ 16::nat)) :: nat) in (let x7 = (((x6 + x6) mod (2 ^ 16::nat)) :: nat) in (let x8 = (((x7 + x7) mod (2 ^ 16::nat)) :: nat) in (let x9 = (((x8 + x8) mod (2 ^ 16::nat)) :: nat) in (x9 = (x0 * ((2::nat) ^ (8::nat))))))))))))))"
  by ((intro allI impI; simp only: Let_def bridge_double; simp add: mult.assoc[symmetric] mult.commute; (rule mod_less; linarith)?; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. x0 < 2 ^ 16 \<longrightarrow> (let x1 = ((x0 mod (2 ^ 32)) :: nat) in (let x2 = (((x1 + x1) mod (2 ^ 32::nat)) :: nat) in (let x3 = (((x2 + x2) mod (2 ^ 32::nat)) :: nat) in (let x4 = (((x3 + x3) mod (2 ^ 32::nat)) :: nat) in (let x5 = (((x4 + x4) mod (2 ^ 32::nat)) :: nat) in (let x6 = (((x5 + x5) mod (2 ^ 32::nat)) :: nat) in (let x7 = (((x6 + x6) mod (2 ^ 32::nat)) :: nat) in (let x8 = (((x7 + x7) mod (2 ^ 32::nat)) :: nat) in (let x9 = (((x8 + x8) mod (2 ^ 32::nat)) :: nat) in (x9 = (x0 * ((2::nat) ^ (8::nat))))))))))))))"
  by ((intro allI impI; simp only: Let_def bridge_double; simp add: mult.assoc[symmetric] mult.commute; (rule mod_less; linarith)?; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. x0 < 2 ^ 32 \<longrightarrow> (let x1 = ((x0 mod (2 ^ 64)) :: nat) in (let x2 = (((x1 + x1) mod (2 ^ 64::nat)) :: nat) in (let x3 = (((x2 + x2) mod (2 ^ 64::nat)) :: nat) in (let x4 = (((x3 + x3) mod (2 ^ 64::nat)) :: nat) in (let x5 = (((x4 + x4) mod (2 ^ 64::nat)) :: nat) in (let x6 = (((x5 + x5) mod (2 ^ 64::nat)) :: nat) in (let x7 = (((x6 + x6) mod (2 ^ 64::nat)) :: nat) in (let x8 = (((x7 + x7) mod (2 ^ 64::nat)) :: nat) in (let x9 = (((x8 + x8) mod (2 ^ 64::nat)) :: nat) in (x9 = (x0 * ((2::nat) ^ (8::nat))))))))))))))"
  by ((intro allI impI; simp only: Let_def bridge_double; simp add: mult.assoc[symmetric] mult.commute; (rule mod_less; linarith)?; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
end
