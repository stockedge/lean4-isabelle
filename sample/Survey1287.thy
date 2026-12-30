theory Survey1287 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
datatype bridge_order = BridgeLT | BridgeEQ | BridgeGT
definition bridge_nat_cmp :: "nat \<Rightarrow> nat \<Rightarrow> bridge_order" where
  "bridge_nat_cmp x y = (if x < y then BridgeLT else if x = y then BridgeEQ else BridgeGT)"
fun bridge_lex where
  "bridge_lex c [] [] = BridgeEQ"
| "bridge_lex c [] (_ # _) = BridgeLT"
| "bridge_lex c (_ # _) [] = BridgeGT"
| "bridge_lex c (x # xs) (y # ys) = (if c x y = BridgeEQ then bridge_lex c xs ys else c x y)"
lemma bridge_lexD:
  "bridge_lex c xs ys = BridgeEQ \<Longrightarrow>
    (\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow> c x y = BridgeEQ \<Longrightarrow> x = y) \<Longrightarrow> xs = ys"
  by (induction xs arbitrary: ys) (case_tac ys; auto split: if_splits)+
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bridge_order)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((\<forall>lhs. lhs \<in> A0 \<longrightarrow> x1 lhs lhs = BridgeEQ) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (((x1 x3) x3) = BridgeEQ)))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bridge_order)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((\<forall>lhs. lhs \<in> A0 \<longrightarrow> x1 lhs lhs = BridgeEQ) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> ((x3 = x4) \<longrightarrow> (((x1 x3) x4) = BridgeEQ)))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
end
