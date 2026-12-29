theory Survey903 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<forall>x3::'a0. (x3 \<in> A0 \<and> (x2 x3)) \<longrightarrow> (x1 x3)) \<longrightarrow> (\<forall>x4::'a0. (x4 \<in> A0 \<and> (x2 x4)) \<longrightarrow> (x1 x4))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<forall>x3::'a0. (x3 \<in> A0 \<and> (x2 x3)) \<longrightarrow> (x1 x3)) \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> ((x2 x4) \<longrightarrow> (x1 x4)))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<exists>x3::'a0. (x3 \<in> A0 \<and> (x2 x3)) \<and> (x1 x3)) \<longrightarrow> (\<exists>x4::'a0. x4 \<in> A0 \<and> ((x2 x4) \<and> (x1 x4)))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<forall>x3::'a0. (x3 \<in> A0 \<and> (x2 x3)) \<longrightarrow> (x1 x3)) \<longrightarrow> (\<forall>x4::'a0. (x4 \<in> A0 \<and> (x2 x4)) \<longrightarrow> (x1 x4))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<forall>x3::'a0. (x3 \<in> A0 \<and> (x2 x3)) \<longrightarrow> (x1 x3)) \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> ((x2 x4) \<longrightarrow> (x1 x4)))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<exists>x3::'a0. (x3 \<in> A0 \<and> (x2 x3)) \<and> (x1 x3)) \<longrightarrow> (\<exists>x4::'a0. x4 \<in> A0 \<and> ((x2 x4) \<and> (x1 x4)))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
end
