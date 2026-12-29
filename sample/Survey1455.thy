theory Survey1455 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::nat. (\<forall>x1::(nat list). ((x1 = (x0 # x1)) \<longrightarrow> ((case x1 of [] \<Rightarrow> (2::nat) | item3 # tail3 \<Rightarrow> (if (item3 = (1::nat)) then (1::nat) else (2::nat))) > (0::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::(nat list). (\<forall>x3::(nat list). ((x2 = (x0 # x3)) \<longrightarrow> ((x3 = (x1 # x2)) \<longrightarrow> ((case x2 of [] \<Rightarrow> (2::nat) | item6 # tail6 \<Rightarrow> (if (item6 = (1::nat)) then (1::nat) else (2::nat))) > (0::nat))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (\<forall>x1::(nat list). ((x1 = (x0 # x1)) \<longrightarrow> ((case x1 of [] \<Rightarrow> (2::nat) | item3 # tail3 \<Rightarrow> (if (item3 = (1::nat)) then (1::nat) else (2::nat))) > (0::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::(nat list). ((x0 = ((1::nat) # x0)) \<longrightarrow> ((case x0 of [] \<Rightarrow> (0::nat) | item2 # tail2 \<Rightarrow> (case tail2 of [] \<Rightarrow> (0::nat) | item4 # tail4 \<Rightarrow> (if (item4 = (1::nat)) then (1::nat) else (2::nat)))) = (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::(nat list). ((x1 = (x0 # x1)) \<longrightarrow> ((case x1 of [] \<Rightarrow> (0::nat) | item3 # tail3 \<Rightarrow> (case tail3 of [] \<Rightarrow> (0::nat) | item5 # tail5 \<Rightarrow> (if (item5 = (1::nat)) then (1::nat) else (2::nat)))) > (0::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
end
