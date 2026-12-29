theory Survey2098 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_rev_acc [simp]:
  "xs \<in> lists A \<Longrightarrow> ys \<in> lists A \<Longrightarrow>
    rec_list (\<lambda>zs. if zs \<in> lists A then zs else undefined)
      (\<lambda>x _ r zs. if zs \<in> lists A then r (x # zs) else undefined) xs ys = rev xs @ ys"
  by (induction xs arbitrary: ys) auto
lemma bridge_append_acc [simp]:
  "ys \<in> lists A \<Longrightarrow>
    rec_list (\<lambda>zs. if zs \<in> lists A then zs else undefined)
      (\<lambda>x _ r zs. if zs \<in> lists A then x # r zs else undefined) xs ys = xs @ ys"
  by (induction xs) auto
lemma l0: "(((rec_list (\<lambda>x0::(nat list). x0) (\<lambda>arg0 rest0 prior0. (\<lambda>x3::(nat list). (prior0 (arg0 # x3)))) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) ([]::nat list)) = ((3::nat) # ((2::nat) # ((1::nat) # ([]::nat list)))))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 list). x1 \<in> (lists A0) \<longrightarrow> ((length ((rec_list (\<lambda>x2::('a0 list). if x2 \<in> (lists A0) then x2 else undefined) (\<lambda>arg2 rest2 prior2. (\<lambda>x5::('a0 list). if x5 \<in> (lists A0) then (prior2 (arg2 # x5)) else undefined)) x1) ([]::'a0 list))) = (length x1))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
end
