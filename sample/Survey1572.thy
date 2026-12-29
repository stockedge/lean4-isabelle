theory Survey1572 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "((if (([98]::nat list) = ([97]::nat list)) then (1::nat) else (if (([98]::nat list) = ([98]::nat list)) then (2::nat) else (3::nat))) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::(nat option). ((case x0 of None \<Rightarrow> (3::nat) | Some item1 \<Rightarrow> (if (item1 = (0::nat)) then (1::nat) else item1)) = (case x0 of None \<Rightarrow> (3::nat) | Some item1 \<Rightarrow> (if (item1 = (0::nat)) then (1::nat) else item1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::(nat list). x0 \<in> (lists {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) \<longrightarrow> ((x0 \<noteq> ([97]::nat list)) \<longrightarrow> ((x0 \<noteq> ([98]::nat list)) \<longrightarrow> ((if (x0 = ([97]::nat list)) then (1::nat) else (if (x0 = ([98]::nat list)) then (2::nat) else (3::nat))) = (3::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. ((x0 \<noteq> (0::nat)) \<longrightarrow> ((case (Some x0) of None \<Rightarrow> (3::nat) | Some item2 \<Rightarrow> (if (item2 = (0::nat)) then (1::nat) else item2)) = x0)))"
  by ((auto split: option.splits if_splits; fail) | (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((case (None::nat option) of None \<Rightarrow> (3::nat) | Some item0 \<Rightarrow> (if (item0 = (0::nat)) then (1::nat) else item0)) = (3::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((case (0::nat) of 0 \<Rightarrow> (case (Some ([97]::nat list)) of None \<Rightarrow> (3::nat) | Some item0 \<Rightarrow> (if (item0 = ([97]::nat list)) then (1::nat) else (3::nat))) | Suc pred0 \<Rightarrow> (case (Some ([97]::nat list)) of None \<Rightarrow> pred0 | Some item1 \<Rightarrow> (3::nat))) = (1::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. ((case (x0 + (1::nat)) of 0 \<Rightarrow> (case (None::(nat list) option) of None \<Rightarrow> (3::nat) | Some item1 \<Rightarrow> (if (item1 = ([97]::nat list)) then (1::nat) else (3::nat))) | Suc pred1 \<Rightarrow> (case (None::(nat list) option) of None \<Rightarrow> pred1 | Some item2 \<Rightarrow> (3::nat))) = x0))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((if ((fst ((3::nat), (4::nat))) = (0::nat)) then (snd ((3::nat), (4::nat))) else (fst ((3::nat), (4::nat)))) = (3::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((case ((0::nat) # ([]::nat list)) of [] \<Rightarrow> ([]::nat list) | item0 # tail0 \<Rightarrow> (if (item0 = (0::nat)) then (case tail0 of [] \<Rightarrow> ((1::nat) # ([]::nat list)) | item3 # tail3 \<Rightarrow> (((0::nat) # tail0) @ tail0)) else ((item0 # tail0) @ tail0))) = ((1::nat) # ([]::nat list)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((case ((2::nat) # ((3::nat) # ([]::nat list))) of [] \<Rightarrow> ([]::nat list) | item0 # tail0 \<Rightarrow> (if (item0 = (0::nat)) then (case tail0 of [] \<Rightarrow> ((1::nat) # ([]::nat list)) | item3 # tail3 \<Rightarrow> (((0::nat) # tail0) @ tail0)) else ((item0 # tail0) @ tail0))) = ((2::nat) # ((3::nat) # ((3::nat) # ([]::nat list)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
end
