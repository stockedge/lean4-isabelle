theory Survey1243 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>A0::'a0 set. (\<forall>cmp1::('a0 \<Rightarrow> 'a0 \<Rightarrow> bool). (\<forall>x2::('a0 option). x2 \<in> (insert None (image Some A0)) \<longrightarrow> (\<forall>x3::('a0 option). x3 \<in> (insert None (image Some A0)) \<longrightarrow> (\<forall>x4::('a0 option). x4 \<in> (insert None (image Some A0)) \<longrightarrow> (\<forall>x5::('a0 option). x5 \<in> (insert None (image Some A0)) \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> ((if (if (if x2 = None then (if x3 = None then (Some x6) else x3) else x2) = None then (if x4 = None then x5 else x4) else (if x2 = None then (if x3 = None then (Some x6) else x3) else x2)) = None then (None::'a0 option) = None else if (None::'a0 option) = None then False else cmp1 (the (if (if x2 = None then (if x3 = None then (Some x6) else x3) else x2) = None then (if x4 = None then x5 else x4) else (if x2 = None then (if x3 = None then (Some x6) else x3) else x2))) (the (None::'a0 option))) = False))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((if (Some (7::nat)) = None then (None::nat option) else if (None::nat option) = None then (Some (7::nat)) else Some (max (the (Some (7::nat))) (the (None::nat option)))) = (if (Some (13::nat)) = None \<or> (Some (7::nat)) = None then None else Some (min (the (Some (13::nat))) (the (Some (7::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((if ((3::nat) \<le> (7::nat)) then Some (3::nat) else None) = (Some (3::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>A1::'a1 set. (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a1. x3 \<in> A1 \<longrightarrow> (\<forall>x4::('a0 option). x4 \<in> (insert None (image Some A0)) \<longrightarrow> (\<forall>x5::('a0 \<Rightarrow> ('a1 option)). x5 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> (insert None (image Some A1)) else f z = undefined)}) \<longrightarrow> ((x4 = Some x2) \<longrightarrow> (((x5 x2) = Some x3) \<longrightarrow> ((if x4 = None then None else x5 (the x4)) = Some x3)))))))))"
  by ((auto split: if_splits; fail) | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>A0::'a0 set. ((None::'a0 option) = (None::'a0 option)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> ((if (if (x2 x3) then Some x3 else None) = None then True else x1 (the (if (x2 x3) then Some x3 else None))) = ((\<not> (x2 x3)) \<or> (x1 x3)))))))"
  by ((auto split: if_splits; fail) | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> ((if (if (x2 x3) then Some x3 else None) = None then False else x1 (the (if (x2 x3) then Some x3 else None))) = ((x2 x3) \<and> (x1 x3)))))))"
  by ((auto split: if_splits; fail) | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::('a0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((if (if (x1 x2) then Some x2 else None) = None then (if (x3 x2) then Some x2 else None) else (if (x1 x2) then Some x2 else None)) = (if ((x1 x2) \<or> (x3 x2)) then Some x2 else None))))))"
  by ((auto split: if_splits; fail) | (simp only: mem_Collect_eq if_bool_eq_conj; blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>A0::'a0 set. ((\<not> (A0 = {})) \<longrightarrow> ((length (if (if (A0 = {}) then None else Some (SOME v::'a0. v \<in> A0)) = None then [] else [the (if (A0 = {}) then None else Some (SOME v::'a0. v \<in> A0))])) = (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 option). x1 \<in> (insert None (image Some A0)) \<longrightarrow> (((length (if x1 = None then [] else [the x1])) = (1::nat)) \<longleftrightarrow> ((x1 \<noteq> None) = True))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>A0::'a0 set. ((\<not> (A0 = {})) \<longrightarrow> ((length (if (if (A0 = {}) then None else Some (SOME v::'a0. v \<in> A0)) = None then [] else [the (if (A0 = {}) then None else Some (SOME v::'a0. v \<in> A0))])) = (1::nat))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 option). x1 \<in> (insert None (image Some A0)) \<longrightarrow> (((length (if x1 = None then [] else [the x1])) = (1::nat)) \<longleftrightarrow> ((x1 \<noteq> None) = True))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 option). x1 \<in> (insert None (image Some A0)) \<longrightarrow> ((if x1 = None then [] else [the x1]) = (if x1 = None then [] else [the x1]))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 option). x1 \<in> (insert None (image Some A0)) \<longrightarrow> ((if x1 = None then [] else [the x1]) = (if x1 = None then [] else [the x1]))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
end
