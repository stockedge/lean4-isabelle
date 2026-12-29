theory Survey2143 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
datatype bridge_data0 = BridgeC0_0 nat | BridgeC0_1 bridge_data0 | BridgeC0_2 bridge_data0 bridge_data0
fun bridge_tree_op0 :: "bridge_data0 \<Rightarrow> nat" where
  "(bridge_tree_op0 (BridgeC0_0 v1)) = (v1 + (1::nat))"
| "(bridge_tree_op0 (BridgeC0_1 v1)) = ((bridge_tree_op0 v1) - (1::nat))"
| "(bridge_tree_op0 (BridgeC0_2 v1 v2)) = (max (bridge_tree_op0 v1) (bridge_tree_op0 v2))"
fun bridge_tree_op1 :: "nat \<Rightarrow> bridge_data0 \<Rightarrow> bridge_data0" where
  "(bridge_tree_op1 v1 (BridgeC0_0 v2)) = (if (v1 \<le> v2) then (BridgeC0_0 (v2 + (1::nat))) else (BridgeC0_0 v2))"
| "(bridge_tree_op1 v1 (BridgeC0_1 v2)) = (BridgeC0_1 (bridge_tree_op1 (v1 + (1::nat)) v2))"
| "(bridge_tree_op1 v1 (BridgeC0_2 v2 v3)) = (BridgeC0_2 (bridge_tree_op1 v1 v2) (bridge_tree_op1 v1 v3))"
fun bridge_tree_op2 :: "nat \<Rightarrow> bridge_data0 \<Rightarrow> bridge_data0 \<Rightarrow> bridge_data0" where
  "(bridge_tree_op2 v1 (BridgeC0_0 v3) v2) = (if (v3 = v1) then v2 else (if (v3 > v1) then (BridgeC0_0 (v3 - (1::nat))) else (BridgeC0_0 v3)))"
| "(bridge_tree_op2 v1 (BridgeC0_1 v3) v2) = (BridgeC0_1 (bridge_tree_op2 (v1 + (1::nat)) v3 (bridge_tree_op1 (0::nat) v2)))"
| "(bridge_tree_op2 v1 (BridgeC0_2 v3 v4) v2) = (BridgeC0_2 (bridge_tree_op2 v1 v3 v2) (bridge_tree_op2 v1 v4 v2))"
fun bridge_tree_op3 :: "nat \<Rightarrow> bridge_data0 \<Rightarrow> (bridge_data0 list) \<Rightarrow> bridge_data0" where
  "(bridge_tree_op3 v1 (BridgeC0_0 v3) v2) = (if (v1 \<le> v3) then (if (v3 - v1) < length v2 then v2 ! (v3 - v1) else (BridgeC0_0 (v3 - (length v2)))) else (BridgeC0_0 v3))"
| "(bridge_tree_op3 v1 (BridgeC0_1 v3) v2) = (BridgeC0_1 (bridge_tree_op3 (v1 + (1::nat)) v3 (map (bridge_tree_op1 (0::nat)) v2)))"
| "(bridge_tree_op3 v1 (BridgeC0_2 v3 v4) v2) = (BridgeC0_2 (bridge_tree_op3 v1 v3 v2) (bridge_tree_op3 v1 v4 v2))"
inductive bridge_rel0 :: "bridge_data0 \<Rightarrow> bool" where
  intro0: "(bridge_rel0 (BridgeC0_0 v0))"
| intro1: "(bridge_rel0 (BridgeC0_2 v0 v1))"
inductive bridge_rel1 :: "bridge_data0 \<Rightarrow> bridge_data0 \<Rightarrow> bool" where
  intro0: "(bridge_rel1 (BridgeC0_2 (BridgeC0_1 v0) v1) (bridge_tree_op2 (0::nat) v0 v1))"
| intro1: "(bridge_rel1 v0 v1) \<Longrightarrow> (bridge_rel1 (BridgeC0_1 v0) (BridgeC0_1 v1))"
| intro2: "(bridge_rel1 v0 v1) \<Longrightarrow> (bridge_rel1 (BridgeC0_2 v0 v2) (BridgeC0_2 v1 v2))"
| intro3: "(bridge_rel1 v1 v2) \<Longrightarrow> (bridge_rel1 (BridgeC0_2 v0 v1) (BridgeC0_2 v0 v2))"
inductive bridge_rel2 :: "bridge_data0 \<Rightarrow> bridge_data0 \<Rightarrow> bool" where
  intro0: "(bridge_rel2 (BridgeC0_0 v0) (BridgeC0_0 v0))"
| intro1: "(bridge_rel2 v0 v1) \<Longrightarrow> (bridge_rel2 v2 v3) \<Longrightarrow> (bridge_rel2 (BridgeC0_2 (BridgeC0_1 v0) v2) (bridge_tree_op2 (0::nat) v1 v3))"
| intro2: "(bridge_rel2 v0 v1) \<Longrightarrow> (bridge_rel2 (BridgeC0_1 v0) (BridgeC0_1 v1))"
| intro3: "(bridge_rel2 v0 v1) \<Longrightarrow> (bridge_rel2 v2 v3) \<Longrightarrow> (bridge_rel2 (BridgeC0_2 v0 v2) (BridgeC0_2 v1 v3))"
inductive bridge_rel3 :: "bridge_data0 \<Rightarrow> bool" where
  intro0: "(\<forall>x1::bridge_data0. ((bridge_rel1 v0 x1) \<longrightarrow> (bridge_rel3 x1))) \<Longrightarrow> (bridge_rel3 v0)"
inductive bridge_rtc :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  for A R where
  base: "x \<in> A \<Longrightarrow> bridge_rtc A R x x"
| step: "x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> R x y \<Longrightarrow> bridge_rtc A R y z \<Longrightarrow> bridge_rtc A R x z"

lemma bridge_rtc_end: "bridge_rtc A R x y \<Longrightarrow> y \<in> A"
  by (induction rule: bridge_rtc.induct) assumption+
lemma bridge_rtc_trans: "bridge_rtc A R x y \<Longrightarrow> bridge_rtc A R y z \<Longrightarrow> bridge_rtc A R x z"
  by (induction rule: bridge_rtc.induct) (auto intro: bridge_rtc.step)
lemma bridge_rtc_incl:
  assumes h: "\<And>x y. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> R x y \<Longrightarrow> bridge_rtc A S x y"
  shows "bridge_rtc A R x y \<Longrightarrow> bridge_rtc A S x y"
  by (induction rule: bridge_rtc.induct) (auto intro: bridge_rtc.base dest: h elim: bridge_rtc_trans)

lemma bridge_rtc_diamond:
  assumes diam: "\<And>x y z. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> z \<in> A \<Longrightarrow> R x y \<Longrightarrow> R x z \<Longrightarrow> \<exists>u. u \<in> A \<and> R y u \<and> R z u"
    and left: "bridge_rtc A R x y" and right: "bridge_rtc A R x z"
  shows "\<exists>u. u \<in> A \<and> bridge_rtc A R y u \<and> bridge_rtc A R z u"
proof -
  have strip: "bridge_rtc A R a b \<Longrightarrow> c \<in> A \<Longrightarrow> R a c \<Longrightarrow> \<exists>u. u \<in> A \<and> R b u \<and> bridge_rtc A R c u" for a b c
  proof (induction arbitrary: c rule: bridge_rtc.induct)
    case (base x)
    then show ?case by (blast intro: bridge_rtc.base)
  next
    case (step x y z)
    obtain w where w: "w \<in> A" "R y w" "R c w" using diam[OF step.hyps(1,2) step.prems(1) step.hyps(3) step.prems(2)] by blast
    from step.IH[OF w(1,2)] show ?case using step.prems w by (blast intro: bridge_rtc.step)
  qed
  from right left show ?thesis
  proof (induction arbitrary: y rule: bridge_rtc.induct)
    case (base x)
    then show ?case by (blast intro: bridge_rtc.base dest: bridge_rtc_end)
  next
    case (step x b z)
    obtain w where w: "w \<in> A" "R y w" "bridge_rtc A R b w" using strip[OF step.prems step.hyps(2,3)] by blast
    from step.IH[OF w(3)] show ?case using w bridge_rtc_end[OF step.prems] by (blast intro: bridge_rtc.step)
  qed
qed
lemma l0: "((BridgeC0_1 (BridgeC0_1 (rec_nat (BridgeC0_0 (1::nat)) (\<lambda>arg0 prior0. (BridgeC0_2 (BridgeC0_0 (0::nat)) prior0)) 0))) = (BridgeC0_1 (BridgeC0_1 (BridgeC0_0 (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((BridgeC0_1 (BridgeC0_1 (rec_nat (BridgeC0_0 (1::nat)) (\<lambda>arg0 prior0. (BridgeC0_2 (BridgeC0_0 (0::nat)) prior0)) (Suc (Suc (Suc 0)))))) = (BridgeC0_1 (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (1::nat))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (\<forall>x1::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::(bridge_data0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((if x0 < x0 then (x1 x0) else if x0 = x0 then x2 else (x1 (x0 - (1::nat)))) = x2))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((x1 \<ge> x0) \<longrightarrow> ((if (x1 + (1::nat)) < x0 then (x2 (x1 + (1::nat))) else if (x1 + (1::nat)) = x0 then x3 else (x2 ((x1 + (1::nat)) - (1::nat)))) = (x2 x1)))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | (rule arg_cong; linarith; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((x1 < x0) \<longrightarrow> ((if x1 < x0 then (x2 x1) else if x1 = x0 then x3 else (x2 (x1 - (1::nat)))) = (x2 x1)))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | (rule arg_cong; linarith; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (\<forall>x1::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::(bridge_data0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<lambda>x4::nat. (if x4 < (x0 + (1::nat)) then (if x4 < (0::nat) then (x1 x4) else if x4 = (0::nat) then x3 else (x1 (x4 - (1::nat)))) else if x4 = (x0 + (1::nat)) then x2 else (if (x4 - (1::nat)) < (0::nat) then (x1 (x4 - (1::nat))) else if (x4 - (1::nat)) = (0::nat) then x3 else (x1 ((x4 - (1::nat)) - (1::nat)))))) = (\<lambda>x4::nat. (if x4 < (0::nat) then (if x4 < x0 then (x1 x4) else if x4 = x0 then x2 else (x1 (x4 - (1::nat)))) else if x4 = (0::nat) then x3 else (if (x4 - (1::nat)) < x0 then (x1 (x4 - (1::nat))) else if (x4 - (1::nat)) = x0 then x2 else (x1 ((x4 - (1::nat)) - (1::nat)))))))))))"
  by (auto simp: fun_eq_iff split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. ((bridge_tree_op0 (BridgeC0_1 x1)) = ((bridge_tree_op0 x1) - (1::nat)))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>A0::'a0 set. (\<forall>x1::nat. ((bridge_tree_op0 (BridgeC0_0 x1)) = (x1 + (1::nat)))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((bridge_tree_op0 (BridgeC0_2 x1 x2)) = (max (bridge_tree_op0 x1) (bridge_tree_op0 x2))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). ((map (bridge_tree_op1 x1) (x2 # x3)) = ((bridge_tree_op1 x1 x2) # (map (bridge_tree_op1 x1) x3)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::(bridge_data0 list). (\<forall>x3::nat. (\<forall>x4::bridge_data0. ((if x3 < length (map (bridge_tree_op1 x1) x2) then (map (bridge_tree_op1 x1) x2) ! x3 else (bridge_tree_op1 x1 x4)) = (bridge_tree_op1 x1 (if x3 < length x2 then x2 ! x3 else x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::(bridge_data0 list). ((length (map (bridge_tree_op1 x1) x2)) = (length x2)))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>A0::'a0 set. (\<forall>x1::nat. ((map (bridge_tree_op1 x1) ([]::bridge_data0 list)) = ([]::bridge_data0 list))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 \<le> x1) \<longrightarrow> ((map (bridge_tree_op1 x2) (map (bridge_tree_op1 x1) x3)) = (map (bridge_tree_op1 (x1 + (1::nat))) (map (bridge_tree_op1 x2) x3))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  show ?thesis by (auto simp: comm)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_tree_op1 x1 (BridgeC0_1 x2)) = (BridgeC0_1 (bridge_tree_op1 (x1 + (1::nat)) x2))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1))"
    by (induction x1 arbitrary: x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op1 x1 (BridgeC0_0 x2)) = (BridgeC0_0 (x2 + (1::nat))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 < x1) \<longrightarrow> ((bridge_tree_op1 x1 (BridgeC0_0 x2)) = (BridgeC0_0 x2))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op1 x1 (BridgeC0_2 x2 x3)) = (BridgeC0_2 (bridge_tree_op1 x1 x2) (bridge_tree_op1 x1 x3)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))"
    by (induction x3 arbitrary: x1 x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op2 (x1 + (1::nat)) (bridge_tree_op1 x2 x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  fix x4 :: "bridge_data0"
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  show "((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op2 (x1 + (1::nat)) (bridge_tree_op1 x2 x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4))))"
    by (induction x3 arbitrary: x1 x2 x4; auto simp: comm split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op2 x1 (bridge_tree_op1 (x2 + (1::nat)) x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  fix x4 :: "bridge_data0"
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  show "((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op2 x1 (bridge_tree_op1 (x2 + (1::nat)) x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4))))"
    by (induction x3 arbitrary: x1 x2 x4; auto simp: comm split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  fix x3 :: "bridge_data0"
  show "((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)"
    by (induction x2 arbitrary: x1 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). ((bridge_tree_op3 x1 (BridgeC0_1 x2) x3) = (BridgeC0_1 (bridge_tree_op3 (x1 + (1::nat)) x2 (map (bridge_tree_op1 (0::nat)) x3))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). (\<forall>x4::bridge_data0. ((bridge_tree_op3 x1 x2 (x4 # x3)) = (bridge_tree_op2 x1 (bridge_tree_op3 (x1 + (1::nat)) x2 (map (bridge_tree_op1 x1) x3)) x4)))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  fix x3 :: "(bridge_data0 list)"
  fix x4 :: "bridge_data0"
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have maps: "bridge_tree_op1 0 \<circ> bridge_tree_op1 n = bridge_tree_op1 (Suc n) \<circ> bridge_tree_op1 0" for n by (auto simp: fun_eq_iff comm)
  show "((bridge_tree_op3 x1 x2 (x4 # x3)) = (bridge_tree_op2 x1 (bridge_tree_op3 (x1 + (1::nat)) x2 (map (bridge_tree_op1 x1) x3)) x4))"
    by (induction x2 arbitrary: x1 x3 x4; auto simp: cancel_sub maps nth_Cons' split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (((bridge_tree_op0 x1) \<le> x2) \<longrightarrow> ((bridge_tree_op3 (0::nat) x1 (map (BridgeC0_0) [0..<x2])) = x1)))))"
proof -
  have lift_ids: "bridge_tree_op1 0 \<circ> (\<lambda>i. BridgeC0_0 (d + i)) = (\<lambda>i. BridgeC0_0 (Suc d + i))" for d by (auto simp: fun_eq_iff)
  have ids: "bridge_tree_op0 t \<le> d + n \<Longrightarrow> bridge_tree_op3 d t (map (\<lambda>i. BridgeC0_0 (d + i)) [0..<n]) = t" for t d n
    proof (induction t arbitrary: d n)
    case (BridgeC0_1 t)
    then have "bridge_tree_op0 t \<le> Suc d + n" by simp
    from BridgeC0_1.IH[OF this] show ?case by (simp add: lift_ids)
  qed (auto split: if_splits)
  show ?thesis by (auto intro: ids simp: ids[where d=0, simplified])
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. (((bridge_tree_op0 x1) \<le> (x2 + x3)) \<longrightarrow> ((bridge_tree_op3 x2 x1 (map (\<lambda>x5::nat. (BridgeC0_0 (x2 + x5))) [0..<x3])) = x1))))))"
proof -
  have lift_ids: "bridge_tree_op1 0 \<circ> (\<lambda>i. BridgeC0_0 (d + i)) = (\<lambda>i. BridgeC0_0 (Suc d + i))" for d by (auto simp: fun_eq_iff)
  have ids: "bridge_tree_op0 t \<le> d + n \<Longrightarrow> bridge_tree_op3 d t (map (\<lambda>i. BridgeC0_0 (d + i)) [0..<n]) = t" for t d n
    proof (induction t arbitrary: d n)
    case (BridgeC0_1 t)
    then have "bridge_tree_op0 t \<le> Suc d + n" by simp
    from BridgeC0_1.IH[OF this] show ?case by (simp add: lift_ids)
  qed (auto split: if_splits)
  show ?thesis by (auto intro: ids simp: ids[where d=0, simplified])
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op3 x1 (BridgeC0_0 x2) x3) = (if (x2 - x1) < length x3 then x3 ! (x2 - x1) else (BridgeC0_0 (x2 - (length x3))))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 < x1) \<longrightarrow> ((bridge_tree_op3 x1 (BridgeC0_0 x2) x3) = (BridgeC0_0 x2)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_tree_op3 x1 x2 ([]::bridge_data0 list)) = x2))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  show "((bridge_tree_op3 x1 x2 ([]::bridge_data0 list)) = x2)"
    by (induction x2 arbitrary: x1; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. (\<forall>x4::(bridge_data0 list). ((bridge_tree_op3 x1 (BridgeC0_2 x2 x3) x4) = (BridgeC0_2 (bridge_tree_op3 x1 x2 x4) (bridge_tree_op3 x1 x3 x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op2 x1 (BridgeC0_1 x2) x3) = (BridgeC0_1 (bridge_tree_op2 (x1 + (1::nat)) x2 (bridge_tree_op1 (0::nat) x3))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_tree_op2 x1 (BridgeC0_0 x1) x2) = x2))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 > x1) \<longrightarrow> ((bridge_tree_op2 x1 (BridgeC0_0 x2) x3) = (BridgeC0_0 (x2 - (1::nat)))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 < x1) \<longrightarrow> ((bridge_tree_op2 x1 (BridgeC0_0 x2) x3) = (BridgeC0_0 x2)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((bridge_tree_op2 x1 (BridgeC0_2 x2 x3) x4) = (BridgeC0_2 (bridge_tree_op2 x1 x2 x4) (bridge_tree_op2 x1 x3 x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x1 \<le> x2) \<longrightarrow> ((bridge_tree_op2 x2 (bridge_tree_op2 x1 x3 x4) x5) = (bridge_tree_op2 x1 (bridge_tree_op2 (x2 + (1::nat)) x3 (bridge_tree_op1 x1 x5)) (bridge_tree_op2 x2 x4 x5))))))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  fix x4 :: "bridge_data0"
  fix x5 :: "bridge_data0"
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have lift_sub: "bridge_tree_op2 (Suc n) (bridge_tree_op1 d t) (bridge_tree_op1 d u) = bridge_tree_op1 d (bridge_tree_op2 n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  show "((x1 \<le> x2) \<longrightarrow> ((bridge_tree_op2 x2 (bridge_tree_op2 x1 x3 x4) x5) = (bridge_tree_op2 x1 (bridge_tree_op2 (x2 + (1::nat)) x3 (bridge_tree_op1 x1 x5)) (bridge_tree_op2 x2 x4 x5))))"
    by (induction x3 arbitrary: x1 x2 x4 x5; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (((x1 x2) x3) \<longrightarrow> (((x1 x2) x4) \<longrightarrow> (\<exists>x7::'a0. x7 \<in> A0 \<and> (((x1 x3) x7) \<and> ((x1 x4) x7)))))))) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> ((bridge_rtc A0 x1 x3 x4) \<longrightarrow> ((bridge_rtc A0 x1 x3 x5) \<longrightarrow> (\<exists>x8::'a0. x8 \<in> A0 \<and> ((bridge_rtc A0 x1 x4 x8) \<and> (bridge_rtc A0 x1 x5 x8)))))))))))"
  by (intro allI impI; rule bridge_rtc_diamond[rotated], assumption, assumption, blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (((x1 x3) x4) \<longrightarrow> (bridge_rtc A0 x2 x3 x4)))) \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> ((bridge_rtc A0 x1 x4 x5) \<longrightarrow> (bridge_rtc A0 x2 x4 x5))))))))"
  by (intro allI impI; (assumption | rule bridge_rtc.base, assumption | rule bridge_rtc_trans, assumption, assumption | rule bridge_rtc_incl[rotated], assumption, blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (bridge_rtc A0 x1 x2 x2))))"
  by (intro allI impI; (assumption | rule bridge_rtc.base, assumption | rule bridge_rtc_trans, assumption, assumption | rule bridge_rtc_incl[rotated], assumption, blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> ((bridge_rtc A0 x1 x2 x3) \<longrightarrow> ((bridge_rtc A0 x1 x3 x4) \<longrightarrow> (bridge_rtc A0 x1 x2 x4))))))))"
  by (intro allI impI; (assumption | rule bridge_rtc.base, assumption | rule bridge_rtc_trans, assumption, assumption | rule bridge_rtc_incl[rotated], assumption, blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::nat. (((\<forall>x2::bridge_data0. ((x0 x2) \<longrightarrow> (bridge_rel3 x2))) \<and> ((\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((x0 x2) \<longrightarrow> ((bridge_rel1 x2 x3) \<longrightarrow> (x0 x3))))) \<and> (\<forall>x2::bridge_data0. ((bridge_rel0 x2) \<longrightarrow> ((\<forall>x4::bridge_data0. ((bridge_rel1 x2 x4) \<longrightarrow> (x0 x4))) \<longrightarrow> (x0 x2)))))) \<longrightarrow> (x0 (BridgeC0_0 x1)))))"
proof -
  have no: "\<not> bridge_rel1 (BridgeC0_0 n) t" for n t by (rule notI; erule bridge_rel1.cases; simp)
  show ?thesis by (simp; meson no bridge_rel0.intro0)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x1::bridge_data0. ((x0 x1) \<longrightarrow> (bridge_rel3 x1))) \<and> ((\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((x0 x1) \<longrightarrow> ((bridge_rel1 x1 x2) \<longrightarrow> (x0 x2))))) \<and> (\<forall>x1::bridge_data0. ((bridge_rel0 x1) \<longrightarrow> ((\<forall>x3::bridge_data0. ((bridge_rel1 x1 x3) \<longrightarrow> (x0 x3))) \<longrightarrow> (x0 x1)))))) \<longrightarrow> (\<forall>x2::bridge_data0. ((x0 x2) \<longrightarrow> (bridge_rel3 x2)))))"
by (rule allI; rule impI; rule impI; elim conjE; assumption)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x1::bridge_data0. ((x0 x1) \<longrightarrow> (bridge_rel3 x1))) \<and> ((\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((x0 x1) \<longrightarrow> ((bridge_rel1 x1 x2) \<longrightarrow> (x0 x2))))) \<and> (\<forall>x1::bridge_data0. ((bridge_rel0 x1) \<longrightarrow> ((\<forall>x3::bridge_data0. ((bridge_rel1 x1 x3) \<longrightarrow> (x0 x3))) \<longrightarrow> (x0 x1)))))) \<longrightarrow> (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((x0 x2) \<longrightarrow> ((bridge_rel1 x2 x3) \<longrightarrow> (x0 x3)))))))"
by (rule allI; rule impI; rule impI; elim conjE; assumption)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x1::bridge_data0. ((x0 x1) \<longrightarrow> (bridge_rel3 x1))) \<and> ((\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((x0 x1) \<longrightarrow> ((bridge_rel1 x1 x2) \<longrightarrow> (x0 x2))))) \<and> (\<forall>x1::bridge_data0. ((bridge_rel0 x1) \<longrightarrow> ((\<forall>x3::bridge_data0. ((bridge_rel1 x1 x3) \<longrightarrow> (x0 x3))) \<longrightarrow> (x0 x1)))))) \<longrightarrow> (\<forall>x2::bridge_data0. ((bridge_rel0 x2) \<longrightarrow> ((\<forall>x4::bridge_data0. ((bridge_rel1 x2 x4) \<longrightarrow> (x0 x4))) \<longrightarrow> (x0 x2))))))"
by (rule allI; rule impI; rule impI; elim conjE; assumption)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "((\<forall>x0::bridge_data0. ((bridge_rel3 x0) \<longrightarrow> (bridge_rel3 x0))) \<and> ((\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. ((bridge_rel3 x0) \<longrightarrow> ((bridge_rel1 x0 x1) \<longrightarrow> (bridge_rel3 x1))))) \<and> (\<forall>x0::bridge_data0. ((bridge_rel0 x0) \<longrightarrow> ((\<forall>x2::bridge_data0. ((bridge_rel1 x0 x2) \<longrightarrow> (bridge_rel3 x2))) \<longrightarrow> (bridge_rel3 x0))))))"
proof -
  have step: "bridge_rel3 t \<Longrightarrow> bridge_rel1 t u \<Longrightarrow> bridge_rel3 u" for t u by (erule bridge_rel3.cases; blast)
  show ?thesis by (intro conjI allI impI; (assumption | rule step, assumption, assumption | rule bridge_rel3.intro0, assumption))
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "(\<forall>x0::bridge_data0. ((bridge_rel3 x0) \<longrightarrow> (bridge_rel3 (BridgeC0_1 x0))))"
by (intro allI impI; erule bridge_rel3.induct; rule bridge_rel3.intro0; intro allI impI; erule bridge_rel1.cases; simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. ((bridge_rel1 x0 x1) \<longrightarrow> (bridge_rel2 x0 x1))))"
proof -
  have refl: "bridge_rel2 t t" for t by (induction t; (assumption | rule bridge_rel2.intros)+)
  show ?thesis by (intro allI impI; erule bridge_rel1.induct; (assumption | rule refl | rule bridge_rel2.intros)+)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. (\<forall>x3::nat. ((bridge_rel1 x0 x1) \<longrightarrow> (bridge_rel1 (bridge_tree_op2 x3 x0 x2) (bridge_tree_op2 x3 x1 x2)))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have lift_sub: "bridge_tree_op2 (Suc n) (bridge_tree_op1 d t) (bridge_tree_op1 d u) = bridge_tree_op1 d (bridge_tree_op2 n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have comp: "bridge_tree_op2 m (bridge_tree_op2 n t u) v = bridge_tree_op2 n (bridge_tree_op2 (Suc m) t (bridge_tree_op1 n v)) (bridge_tree_op2 m u v)" if "n \<le> m" for n m t u v
    using that by (induction t arbitrary: n m u v; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
  have beta: "bridge_rel1 t u \<Longrightarrow> bridge_rel1 (bridge_tree_op2 n t v) (bridge_tree_op2 n u v)" for t u n v
    by (induction arbitrary: n v rule: bridge_rel1.induct; auto simp: comp intro: bridge_rel1.intros)
  show ?thesis by (intro allI impI; rule beta; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "(\<forall>x0::bridge_data0. ((bridge_rel3 (BridgeC0_1 x0)) \<longrightarrow> (bridge_rel3 x0)))"
proof -
  have aux: "bridge_rel3 s \<Longrightarrow> s = BridgeC0_1 t \<Longrightarrow> bridge_rel3 t" for s t
    by (induction s arbitrary: t rule: bridge_rel3.induct; rule bridge_rel3.intro0; blast intro: bridge_rel1.intro1)
  show ?thesis by (metis aux)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. ((bridge_rel3 (BridgeC0_2 x0 x1)) \<longrightarrow> ((bridge_rel3 x0) \<and> (bridge_rel3 x1)))))"
proof -
  have aux: "bridge_rel3 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel3 t \<and> bridge_rel3 u" for s t u
    by (induction s arbitrary: t u rule: bridge_rel3.induct; rule conjI; rule bridge_rel3.intro0; blast intro: bridge_rel1.intro2 bridge_rel1.intro3)
  show ?thesis by (metis aux)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "(\<forall>x0::bridge_data0. ((bridge_rel3 x0) \<longrightarrow> (\<forall>x2::bridge_data0. ((bridge_rel1 x0 x2) \<longrightarrow> (bridge_rel3 x2)))))"
by (intro allI impI; erule bridge_rel3.cases; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "(\<forall>x0::bridge_data0. ((\<forall>x1::nat. (bridge_rel3 (bridge_tree_op2 (0::nat) x0 (BridgeC0_0 x1)))) \<longrightarrow> (bridge_rel3 x0)))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have lift_sub: "bridge_tree_op2 (Suc n) (bridge_tree_op1 d t) (bridge_tree_op1 d u) = bridge_tree_op1 d (bridge_tree_op2 n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have comp: "bridge_tree_op2 m (bridge_tree_op2 n t u) v = bridge_tree_op2 n (bridge_tree_op2 (Suc m) t (bridge_tree_op1 n v)) (bridge_tree_op2 m u v)" if "n \<le> m" for n m t u v
    using that by (induction t arbitrary: n m u v; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
  have leaf: "\<not> bridge_rel1 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel1.cases; simp)
  have abs_inv: "bridge_rel1 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel1.cases; auto)
  have app_inv: "bridge_rel1 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel1 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel1 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel1.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel1 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel1 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel1 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel1.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel1 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel1 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel1.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel1 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel1 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve: "bridge_rel3 t \<Longrightarrow> bridge_rel3 (bridge_tree_op1 d t)" for t d
    by (induction rule: bridge_rel3.induct; rule bridge_rel3.intro0; metis reflect)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel1 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel1 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel1 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel1.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel1 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel1 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel1.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel1 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel1 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve_leaf: "bridge_rel3 t \<Longrightarrow> bridge_rel3 (bridge_tree_op2 d t (BridgeC0_0 q))" for t d q
    by (induction rule: bridge_rel3.induct; rule bridge_rel3.intro0; metis reflect_leaf)
  have undo: "bridge_tree_op2 (Suc n) (bridge_tree_op1 p (bridge_tree_op2 p t (BridgeC0_0 n))) (BridgeC0_0 p) = t" if "bridge_tree_op0 t \<le> n" for t p n
    using that by (induction t arbitrary: p n; auto split: if_splits; presburger)
  have restore: "(\<forall>n. bridge_rel3 (bridge_tree_op2 0 t (BridgeC0_0 n))) \<Longrightarrow> bridge_rel3 t" for t
  proof -
    assume h: "\<forall>n. bridge_rel3 (bridge_tree_op2 0 t (BridgeC0_0 n))"
    have a: "bridge_rel3 (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t))))" by (rule preserve; simp add: h)
    have b: "bridge_rel3 (bridge_tree_op2 (Suc (bridge_tree_op0 t)) (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t)))) (BridgeC0_0 0))" by (rule preserve_leaf[OF a])
    from b show ?thesis by (simp only: undo[OF order_refl])
  qed
  show ?thesis by (intro allI impI; rule restore; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((bridge_rel2 x0 x1) \<longrightarrow> ((bridge_rel2 x0 x2) \<longrightarrow> (\<exists>x5::bridge_data0. ((bridge_rel2 x1 x5) \<and> (bridge_rel2 x2 x5))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have lift_sub: "bridge_tree_op2 (Suc n) (bridge_tree_op1 d t) (bridge_tree_op1 d u) = bridge_tree_op1 d (bridge_tree_op2 n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have comp: "bridge_tree_op2 m (bridge_tree_op2 n t u) v = bridge_tree_op2 n (bridge_tree_op2 (Suc m) t (bridge_tree_op1 n v)) (bridge_tree_op2 m u v)" if "n \<le> m" for n m t u v
    using that by (induction t arbitrary: n m u v; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
  have shift: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 (bridge_tree_op1 d t) (bridge_tree_op1 d u)" for t u d
    by (induction arbitrary: d rule: bridge_rel2.induct; auto simp: shift_sub intro: bridge_rel2.intros split: if_splits)
  have subst: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 v w \<Longrightarrow> bridge_rel2 (bridge_tree_op2 n t v) (bridge_tree_op2 n u w)" for t u n v w
    by (induction arbitrary: n v w rule: bridge_rel2.induct; auto simp: comp intro: bridge_rel2.intros shift split: if_splits; (rule bridge_rel2.intro1 | rule bridge_rel2.intro2); metis shift)
  have inv: "bridge_rel2 (BridgeC0_1 a) b \<Longrightarrow> \<exists>u. b = BridgeC0_1 u \<and> bridge_rel2 a u" for a b
    by (erule bridge_rel2.cases; auto)
  have app: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>x y. bridge_rel2 a x \<and> bridge_rel2 b y \<and> z = BridgeC0_2 x y) \<or>
    (\<exists>t x y. a = BridgeC0_1 t \<and> bridge_rel2 t x \<and> bridge_rel2 b y \<and> z = bridge_tree_op2 0 x y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have diamond: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 t v \<Longrightarrow> \<exists>w. bridge_rel2 u w \<and> bridge_rel2 v w" for t u v
  proof (induction t arbitrary: u v)
    case (BridgeC0_0 n)
    have leaf: "bridge_rel2 (BridgeC0_0 n) x \<Longrightarrow> x = BridgeC0_0 n" for x by (erule bridge_rel2.cases; simp)
    then show ?case using BridgeC0_0 by (metis)
  next
    case (BridgeC0_1 t)
    then show ?case by (metis inv bridge_rel2.intro2)
  next
    case (BridgeC0_2 a b)
    have under: "\<And>t x y. a = BridgeC0_1 t \<Longrightarrow> bridge_rel2 t x \<Longrightarrow> bridge_rel2 t y \<Longrightarrow> \<exists>w. bridge_rel2 x w \<and> bridge_rel2 y w"
    proof -
      fix t x y
      assume a: "a = BridgeC0_1 t" and x: "bridge_rel2 t x" and y: "bridge_rel2 t y"
      obtain w where "bridge_rel2 (BridgeC0_1 x) w" "bridge_rel2 (BridgeC0_1 y) w"
        using BridgeC0_2.IH(1)[unfolded a, OF bridge_rel2.intro2[OF x] bridge_rel2.intro2[OF y]] by blast
      then show "\<exists>w. bridge_rel2 x w \<and> bridge_rel2 y w" by (metis inv bridge_data0.inject)
    qed
    have mixed: "\<And>t x y p q. a = BridgeC0_1 t \<Longrightarrow> bridge_rel2 t x \<Longrightarrow> bridge_rel2 b y \<Longrightarrow> bridge_rel2 a p \<Longrightarrow> bridge_rel2 b q \<Longrightarrow>
      \<exists>w. bridge_rel2 (bridge_tree_op2 0 x y) w \<and> bridge_rel2 (BridgeC0_2 p q) w"
    proof -
      fix t x y p q
      assume a: "a = BridgeC0_1 t" and x: "bridge_rel2 t x" and y: "bridge_rel2 b y" and p: "bridge_rel2 a p" and q: "bridge_rel2 b q"
      obtain r where eq: "p = BridgeC0_1 r" and r: "bridge_rel2 t r" using inv[OF p[unfolded a]] by blast
      obtain i where i: "bridge_rel2 x i" "bridge_rel2 r i" using under[OF a x r] by blast
      obtain j where j: "bridge_rel2 y j" "bridge_rel2 q j" using BridgeC0_2.IH(2)[OF y q] by blast
      show "\<exists>w. bridge_rel2 (bridge_tree_op2 0 x y) w \<and> bridge_rel2 (BridgeC0_2 p q) w"
        unfolding eq by (rule exI, rule conjI, rule subst[OF i(1) j(1)], rule bridge_rel2.intro1[OF i(2) j(2)])
    qed
    from app[OF BridgeC0_2.prems(1)] app[OF BridgeC0_2.prems(2)] show ?case
      apply (elim disjE exE conjE)
      subgoal using BridgeC0_2.IH by (blast intro: bridge_rel2.intro3)
      subgoal by (metis mixed)
      subgoal by (metis mixed)
      subgoal using under BridgeC0_2.IH(2) by (blast intro: subst)
      done
  qed
  show ?thesis by (intro allI impI; rule diamond; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "(\<forall>x0::bridge_data0. (bridge_rel2 x0 x0))"
by (rule allI; rule bridge_data0.induct; (assumption | rule bridge_rel2.intros)+)
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((bridge_rel2 x0 x1) \<longrightarrow> (bridge_rel2 (bridge_tree_op1 x2 x0) (bridge_tree_op1 x2 x1))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have shift: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 (bridge_tree_op1 d t) (bridge_tree_op1 d u)" for t u d
    by (induction arbitrary: d rule: bridge_rel2.induct; auto simp: shift_sub intro: bridge_rel2.intros split: if_splits)
  show ?thesis by (intro allI impI; rule shift; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. (\<forall>x4::nat. ((bridge_rel2 x0 x1) \<longrightarrow> ((bridge_rel2 x2 x3) \<longrightarrow> (bridge_rel2 (bridge_tree_op2 x4 x0 x2) (bridge_tree_op2 x4 x1 x3)))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have lift_sub: "bridge_tree_op2 (Suc n) (bridge_tree_op1 d t) (bridge_tree_op1 d u) = bridge_tree_op1 d (bridge_tree_op2 n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have comp: "bridge_tree_op2 m (bridge_tree_op2 n t u) v = bridge_tree_op2 n (bridge_tree_op2 (Suc m) t (bridge_tree_op1 n v)) (bridge_tree_op2 m u v)" if "n \<le> m" for n m t u v
    using that by (induction t arbitrary: n m u v; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
  have shift: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 (bridge_tree_op1 d t) (bridge_tree_op1 d u)" for t u d
    by (induction arbitrary: d rule: bridge_rel2.induct; auto simp: shift_sub intro: bridge_rel2.intros split: if_splits)
  have subst: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 v w \<Longrightarrow> bridge_rel2 (bridge_tree_op2 n t v) (bridge_tree_op2 n u w)" for t u n v w
    by (induction arbitrary: n v w rule: bridge_rel2.induct; auto simp: comp intro: bridge_rel2.intros shift split: if_splits; (rule bridge_rel2.intro1 | rule bridge_rel2.intro2); metis shift)
  show ?thesis by (intro allI impI; rule subst; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((bridge_rel1 (bridge_tree_op1 x2 x0) x1) \<longrightarrow> (\<exists>x4::bridge_data0. ((bridge_rel1 x0 x4) \<and> (x1 = (bridge_tree_op1 x2 x4))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have leaf: "\<not> bridge_rel1 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel1.cases; simp)
  have abs_inv: "bridge_rel1 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel1.cases; auto)
  have app_inv: "bridge_rel1 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel1 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel1 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel1.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel1 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel1 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel1 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel1.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel1 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel1 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel1.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel1 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel1 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  show ?thesis by (intro allI impI; rule reflect; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "(\<forall>x0::bridge_data0. ((bridge_rel3 x0) \<longrightarrow> (bridge_rel3 (bridge_tree_op1 (0::nat) x0))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have leaf: "\<not> bridge_rel1 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel1.cases; simp)
  have abs_inv: "bridge_rel1 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel1.cases; auto)
  have app_inv: "bridge_rel1 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel1 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel1 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel1.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel1 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel1 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel1 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel1.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel1 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel1 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel1.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel1 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel1 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve: "bridge_rel3 t \<Longrightarrow> bridge_rel3 (bridge_tree_op1 d t)" for t d
    by (induction rule: bridge_rel3.induct; rule bridge_rel3.intro0; metis reflect)
  show ?thesis by (intro allI impI; rule preserve; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. ((bridge_rel1 (bridge_tree_op2 x2 x0 (BridgeC0_0 x3)) x1) \<longrightarrow> (\<exists>x5::bridge_data0. ((bridge_rel1 x0 x5) \<and> (x1 = (bridge_tree_op2 x2 x5 (BridgeC0_0 x3))))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have lift_sub: "bridge_tree_op2 (Suc n) (bridge_tree_op1 d t) (bridge_tree_op1 d u) = bridge_tree_op1 d (bridge_tree_op2 n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have comp: "bridge_tree_op2 m (bridge_tree_op2 n t u) v = bridge_tree_op2 n (bridge_tree_op2 (Suc m) t (bridge_tree_op1 n v)) (bridge_tree_op2 m u v)" if "n \<le> m" for n m t u v
    using that by (induction t arbitrary: n m u v; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
  have leaf: "\<not> bridge_rel1 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel1.cases; simp)
  have abs_inv: "bridge_rel1 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel1.cases; auto)
  have app_inv: "bridge_rel1 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel1 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel1 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel1.cases; auto)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel1 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel1 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel1 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel1.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel1 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel1 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel1.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel1 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel1 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  show ?thesis by (intro allI impI; rule reflect_leaf; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "(\<forall>x0::bridge_data0. (\<forall>x1::nat. (\<forall>x2::nat. ((bridge_rel3 x0) \<longrightarrow> (bridge_rel3 (bridge_tree_op2 x1 x0 (BridgeC0_0 x2)))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have lift_sub: "bridge_tree_op2 (Suc n) (bridge_tree_op1 d t) (bridge_tree_op1 d u) = bridge_tree_op1 d (bridge_tree_op2 n t u)" if "d \<le> n" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have cancel_sub: "bridge_tree_op2 n (bridge_tree_op1 n t) u = t" for n t u
    by (induction t arbitrary: n u; auto split: if_splits; presburger)
  have comp: "bridge_tree_op2 m (bridge_tree_op2 n t u) v = bridge_tree_op2 n (bridge_tree_op2 (Suc m) t (bridge_tree_op1 n v)) (bridge_tree_op2 m u v)" if "n \<le> m" for n m t u v
    using that by (induction t arbitrary: n m u v; auto simp: comm lift_sub cancel_sub split: if_splits; presburger)
  have leaf: "\<not> bridge_rel1 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel1.cases; simp)
  have abs_inv: "bridge_rel1 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel1.cases; auto)
  have app_inv: "bridge_rel1 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel1 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel1 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel1.cases; auto)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel1 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel1 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel1 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel1 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel1.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel1 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel1 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel1.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel1 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel1 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel1.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve_leaf: "bridge_rel3 t \<Longrightarrow> bridge_rel3 (bridge_tree_op2 d t (BridgeC0_0 q))" for t d q
    by (induction rule: bridge_rel3.induct; rule bridge_rel3.intro0; metis reflect_leaf)
  show ?thesis by (intro allI impI; rule preserve_leaf; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "(\<forall>x0::nat. (bridge_rel3 (BridgeC0_0 x0)))"
by (intro allI; rule bridge_rel3.intro0; intro allI impI; erule bridge_rel1.cases; simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
end
