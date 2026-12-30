theory Survey1144 imports Main "HOL.Rat" begin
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
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_order. (\<forall>x2::('a0 \<Rightarrow> ('a0 \<Rightarrow> bridge_order)). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((\<forall>lhs rhs. lhs \<in> A0 \<longrightarrow> rhs \<in> A0 \<longrightarrow> ((x2 lhs rhs = BridgeEQ) = (lhs = rhs))) \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> ((x5 = x6) \<longrightarrow> ((((x2 x4) x5) = x1) \<longrightarrow> ((x1 = BridgeEQ) \<longrightarrow> (x4 = x6)))))))))))"
  by (simp only: mem_Collect_eq if_bool_eq_conj; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::bridge_order. (\<forall>x1::((nat list) list). length x1 = (10::nat) \<longrightarrow> (\<forall>x2::((nat list) list). length x2 = (10::nat) \<longrightarrow> (\<forall>x3::((nat list) list). length x3 = (10::nat) \<longrightarrow> ((x2 = x3) \<longrightarrow> (((((bridge_lex (bridge_lex bridge_nat_cmp)) x1) x2) = x0) \<longrightarrow> ((x0 = BridgeEQ) \<longrightarrow> (x1 = x3))))))))"
  by (intro allI impI; hypsubst; (erule bridge_lexD)+; auto simp: bridge_nat_cmp_def lists_eq_set split: if_splits; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::bridge_order. (\<forall>x1::((nat list) list). length x1 = (10::nat) \<longrightarrow> (\<forall>x2::((nat list) list). length x2 = (10::nat) \<longrightarrow> (\<forall>x3::((nat list) list). length x3 = (10::nat) \<longrightarrow> ((x2 = x3) \<longrightarrow> ((x0 = BridgeEQ) \<longrightarrow> (((((bridge_lex (bridge_lex bridge_nat_cmp)) x1) x2) = x0) \<longrightarrow> (x1 = x3))))))))"
  by (intro allI impI; hypsubst; (erule bridge_lexD)+; auto simp: bridge_nat_cmp_def lists_eq_set split: if_splits; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (\<forall>x1::bridge_order. (\<forall>x2::(((nat list) list) list). (\<forall>z2_0::((nat list) list). z2_0 \<in> set x2 \<longrightarrow> length z2_0 = x0) \<longrightarrow> (\<forall>x3::(((nat list) list) list). (\<forall>z3_0::((nat list) list). z3_0 \<in> set x3 \<longrightarrow> length z3_0 = x0) \<longrightarrow> (\<forall>x4::(((nat list) list) list). (\<forall>z4_0::((nat list) list). z4_0 \<in> set x4 \<longrightarrow> length z4_0 = x0) \<longrightarrow> ((x3 = x4) \<longrightarrow> ((x1 = BridgeEQ) \<longrightarrow> (((((bridge_lex (bridge_lex (bridge_lex bridge_nat_cmp))) x2) x3) = x1) \<longrightarrow> (x2 = x4)))))))))"
  by (intro allI impI; hypsubst; (erule bridge_lexD)+; auto simp: bridge_nat_cmp_def lists_eq_set split: if_splits; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_order. (\<forall>ord3::('a0 \<Rightarrow> 'a0 \<Rightarrow> bridge_order). ((\<forall>lhs rhs. lhs \<in> A0 \<longrightarrow> rhs \<in> A0 \<longrightarrow> ((ord3 lhs rhs = BridgeEQ) = (lhs = rhs))) \<longrightarrow> (\<forall>x5::((('a0 list) list) list). (\<forall>z5_0::(('a0 list) list). z5_0 \<in> set x5 \<longrightarrow> (z5_0 \<in> lists (lists A0) \<and> length z5_0 = x1)) \<longrightarrow> (\<forall>x6::((('a0 list) list) list). (\<forall>z6_0::(('a0 list) list). z6_0 \<in> set x6 \<longrightarrow> (z6_0 \<in> lists (lists A0) \<and> length z6_0 = x1)) \<longrightarrow> (\<forall>x7::((('a0 list) list) list). (\<forall>z7_0::(('a0 list) list). z7_0 \<in> set x7 \<longrightarrow> (z7_0 \<in> lists (lists A0) \<and> length z7_0 = x1)) \<longrightarrow> ((x6 = x7) \<longrightarrow> ((x2 = BridgeEQ) \<longrightarrow> (((((bridge_lex (bridge_lex (bridge_lex ord3))) x5) x6) = x2) \<longrightarrow> (x5 = x7))))))))))))"
  by (intro allI impI; hypsubst; (erule bridge_lexD)+; auto simp: bridge_nat_cmp_def lists_eq_set split: if_splits; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
end
