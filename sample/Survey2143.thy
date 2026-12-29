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
inductive bridge_rel0 :: "(bridge_data0 list) \<Rightarrow> bridge_data0 \<Rightarrow> bridge_data0 \<Rightarrow> bool" where
  intro0: "(bridge_rel0 (v0x # v1x) (BridgeC0_0 (0::nat)) v0x)"
| intro1: "(bridge_rel0 v0x (BridgeC0_0 v1x) v2x) \<Longrightarrow> (bridge_rel0 (v3x # v0x) (BridgeC0_0 (v1x + (1::nat))) v2x)"
| intro2: "(bridge_rel0 (v0x # v1x) v2x v3x) \<Longrightarrow> (bridge_rel0 v1x (BridgeC0_1 v2x) (BridgeC0_2 v0x v3x))"
| intro3: "(bridge_rel0 v0x v1x (BridgeC0_2 v2x v3x)) \<Longrightarrow> (bridge_rel0 v0x v4x v2x) \<Longrightarrow> (bridge_rel0 v0x (BridgeC0_2 v1x v4x) v3x)"
| intro4: "(bridge_rel0 (map (bridge_tree_op1 (0::nat)) v2x) v0x v1x) \<Longrightarrow> (bridge_rel0 v2x v0x (BridgeC0_1 v1x))"
| intro5: "(bridge_rel0 v0x v1x (BridgeC0_1 v2x)) \<Longrightarrow> (bridge_rel0 v0x v1x (bridge_tree_op2 (0::nat) v2x v3x))"
inductive bridge_rel1 :: "bridge_data0 \<Rightarrow> bool" where
  intro0: "(bridge_rel1 (BridgeC0_0 v0))"
| intro1: "(bridge_rel1 (BridgeC0_2 v0 v1))"
inductive bridge_rel2 :: "bridge_data0 \<Rightarrow> bridge_data0 \<Rightarrow> bool" where
  intro0: "(bridge_rel2 (BridgeC0_2 (BridgeC0_1 v0) v1) (bridge_tree_op2 (0::nat) v0 v1))"
| intro1: "(bridge_rel2 v0 v1) \<Longrightarrow> (bridge_rel2 (BridgeC0_1 v0) (BridgeC0_1 v1))"
| intro2: "(bridge_rel2 v0 v1) \<Longrightarrow> (bridge_rel2 (BridgeC0_2 v0 v2) (BridgeC0_2 v1 v2))"
| intro3: "(bridge_rel2 v1 v2) \<Longrightarrow> (bridge_rel2 (BridgeC0_2 v0 v1) (BridgeC0_2 v0 v2))"
inductive bridge_rel3 :: "bridge_data0 \<Rightarrow> bridge_data0 \<Rightarrow> bool" where
  intro0: "(bridge_rel3 (BridgeC0_0 v0) (BridgeC0_0 v0))"
| intro1: "(bridge_rel3 v0 v1) \<Longrightarrow> (bridge_rel3 v2 v3) \<Longrightarrow> (bridge_rel3 (BridgeC0_2 (BridgeC0_1 v0) v2) (bridge_tree_op2 (0::nat) v1 v3))"
| intro2: "(bridge_rel3 v0 v1) \<Longrightarrow> (bridge_rel3 (BridgeC0_1 v0) (BridgeC0_1 v1))"
| intro3: "(bridge_rel3 v0 v1) \<Longrightarrow> (bridge_rel3 v2 v3) \<Longrightarrow> (bridge_rel3 (BridgeC0_2 v0 v2) (BridgeC0_2 v1 v3))"
inductive bridge_rel4 :: "bridge_data0 \<Rightarrow> bool" where
  intro0: "(\<forall>x1::bridge_data0. ((bridge_rel2 v0 x1) \<longrightarrow> (bridge_rel4 x1))) \<Longrightarrow> (bridge_rel4 v0)"
fun bridge_interp :: "(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)) \<Rightarrow> bridge_data0 \<Rightarrow> (bridge_data0 \<Rightarrow> bool)" where
  "(bridge_interp v0 (BridgeC0_0 v1)) = (v0 v1)"
| "(bridge_interp v0 (BridgeC0_1 v1)) = (\<lambda>x2::bridge_data0. (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x4::bridge_data0. ((x3 x4) \<longrightarrow> (bridge_rel4 x4))) \<and> ((\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x3 x4) \<longrightarrow> ((bridge_rel2 x4 x5) \<longrightarrow> (x3 x5))))) \<and> (\<forall>x4::bridge_data0. ((bridge_rel1 x4) \<longrightarrow> ((\<forall>x6::bridge_data0. ((bridge_rel2 x4 x6) \<longrightarrow> (x3 x6))) \<longrightarrow> (x3 x4)))))) \<longrightarrow> (bridge_interp (\<lambda>x5::nat. (if x5 < (0::nat) then (v0 x5) else if x5 = (0::nat) then x3 else (v0 (x5 - (1::nat))))) v1 x2))))"
| "(bridge_interp v0 (BridgeC0_2 v1 v2)) = (\<lambda>x3::bridge_data0. (\<forall>x4::bridge_data0. ((bridge_interp v0 v1 x4) \<longrightarrow> (bridge_interp v0 v2 (BridgeC0_2 x3 x4)))))"
inductive bridge_rel5 :: "(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)) \<Rightarrow> (bridge_data0 list) \<Rightarrow> (bridge_data0 list) \<Rightarrow> bool" where
  intro0: "(bridge_rel5 v0 ([]::bridge_data0 list) ([]::bridge_data0 list))"
| intro1: "(bridge_rel5 v0 v1 v2) \<Longrightarrow> (bridge_interp v0 v3 v4) \<Longrightarrow> (bridge_rel5 v0 (v3 # v1) (v4 # v2))"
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
lemma l0: "(bridge_rel0 ([]::bridge_data0 list) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) (BridgeC0_2 (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))))"
proof -
  have deriv0: "(bridge_rel0 ((BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) # ([]::bridge_data0 list)) (BridgeC0_0 (0::nat)) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))))" using bridge_rel0.intro0[where v0x="(BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))" and v1x="([]::bridge_data0 list)"] by (simp_all; blast)
  have deriv1: "(bridge_rel0 ((BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) # ([]::bridge_data0 list)) (BridgeC0_0 (0::nat)) (bridge_tree_op2 (0::nat) (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))))" using bridge_rel0.intro5[where v0x="((BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) # ([]::bridge_data0 list))" and v1x="(BridgeC0_0 (0::nat))" and v2x="(BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))" and v3x="(BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))"] deriv0 by (simp_all; blast)
  have deriv2: "(bridge_rel0 ((BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) # ([]::bridge_data0 list)) (BridgeC0_0 (0::nat)) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))))" using bridge_rel0.intro0[where v0x="(BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))" and v1x="([]::bridge_data0 list)"] by (simp_all; blast)
  have deriv3: "(bridge_rel0 ((BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) # ([]::bridge_data0 list)) (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))))" using bridge_rel0.intro3[where v0x="((BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) # ([]::bridge_data0 list))" and v1x="(BridgeC0_0 (0::nat))" and v2x="(bridge_tree_op2 (0::nat) (BridgeC0_0 (0::nat)) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))))" and v3x="(BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))" and v4x="(BridgeC0_0 (0::nat))"] deriv1 deriv2 by (simp_all; blast)
  have deriv4: "(bridge_rel0 ([]::bridge_data0 list) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) (BridgeC0_2 (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))) (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))))" using bridge_rel0.intro2[where v0x="(BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))" and v1x="([]::bridge_data0 list)" and v2x="(BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat)))" and v3x="(BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (0::nat))))"] deriv3 by (simp_all; blast)
  show ?thesis using deriv4 by simp
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((BridgeC0_1 (BridgeC0_1 (rec_nat (BridgeC0_0 (1::nat)) (\<lambda>arg0 prior0. (BridgeC0_2 (BridgeC0_0 (0::nat)) prior0)) 0))) = (BridgeC0_1 (BridgeC0_1 (BridgeC0_0 (1::nat)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((BridgeC0_1 (BridgeC0_1 (rec_nat (BridgeC0_0 (1::nat)) (\<lambda>arg0 prior0. (BridgeC0_2 (BridgeC0_0 (0::nat)) prior0)) (Suc (Suc (Suc 0)))))) = (BridgeC0_1 (BridgeC0_1 (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_2 (BridgeC0_0 (0::nat)) (BridgeC0_0 (1::nat))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 list). ((\<forall>x2::nat. ((\<forall>x3::bridge_data0. (((x0 x2) x3) \<longrightarrow> (bridge_rel4 x3))) \<and> ((\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. (((x0 x2) x3) \<longrightarrow> ((bridge_rel2 x3 x4) \<longrightarrow> ((x0 x2) x4))))) \<and> (\<forall>x3::bridge_data0. ((bridge_rel1 x3) \<longrightarrow> ((\<forall>x5::bridge_data0. ((bridge_rel2 x3 x5) \<longrightarrow> ((x0 x2) x5))) \<longrightarrow> ((x0 x2) x3))))))) \<longrightarrow> (bridge_rel5 x0 x1 (map (\<lambda>x3::nat. (BridgeC0_0 x3)) [0..<(length x1)])))))"
proof -
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel4 t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> bridge_rel1 t \<Longrightarrow> (\<And>u. bridge_rel2 t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (BridgeC0_0 n)" for X n by (rule sat[OF _ bridge_rel1.intro0]; simp add: leaf)
  have left_sn: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel4 t" for s t u
    by (induction s arbitrary: t u rule: bridge_rel4.induct; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro2)
  have arrow: "cand (\<lambda>a. \<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b))" if cx: "cand X" and cy: "cand Y" for X Y
  proof -
    have norm: "bridge_rel4 a" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" for a
    proof -
      have y: "Y (BridgeC0_2 a (BridgeC0_0 0))" using h var[OF cx] by blast
      show ?thesis by (rule left_sn[OF sn[OF cy y] refl])
    qed
    have cl: "Y (BridgeC0_2 a' b)" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" and r: "bridge_rel2 a a'" and x: "X b" for a a' b
      by (rule closed[OF cy _ bridge_rel2.intro2[OF r]]; use h x in blast)
    have saturation: "Y (BridgeC0_2 a b)" if v: "bridge_rel1 a" and h: "\<forall>u. bridge_rel2 a u \<longrightarrow> (\<forall>z. X z \<longrightarrow> Y (BridgeC0_2 u z))" and xb: "X b" for a b
    proof -
      have no: "a \<noteq> BridgeC0_1 t" for t using v by (cases rule: bridge_rel1.cases; simp)
      from sn[OF cx xb] xb show ?thesis
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 a b) u"
          from app_inv[OF r] show "Y u"
            using no h intro0 closed[OF cx intro0.prems] by blast
        qed
      qed
    qed
    show ?thesis unfolding cand_def by (intro conjI allI impI; (rule norm, assumption | rule cl, assumption, assumption, assumption | rule saturation, assumption+))
  qed
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have all_cand: "cand (\<lambda>t. \<forall>X. cand X \<longrightarrow> Y X t)" if h: "\<And>X. cand X \<Longrightarrow> cand (Y X)" and c: "cand A" for Y A
  proof -
    have n: "bridge_rel4 t" if p: "\<forall>X. cand X \<longrightarrow> Y X t" for t by (rule sn[OF h[OF c]]; use p c in blast)
    have r: "Y X u" if p: "\<forall>X. cand X \<longrightarrow> Y X t" and b: "bridge_rel2 t u" and x: "cand X" for t u X
      by (rule closed[OF h[OF x] _ b]; use p x in blast)
    have s: "Y X t" if v: "bridge_rel1 t" and p: "\<forall>u. bridge_rel2 t u \<longrightarrow> (\<forall>X. cand X \<longrightarrow> Y X u)" and x: "cand X" for t X
      by (rule sat[OF h[OF x] v]; use p x in blast)
    show ?thesis by (subst cand_def; intro conjI allI impI; (rule n, assumption | rule r, assumption, assumption, assumption | rule s, assumption+))
  qed
  have interp: "(\<forall>n. cand (f n)) \<Longrightarrow> cand (bridge_interp f a)" for a f
  proof (induction a arbitrary: f)
    case (BridgeC0_0 i)
    then show ?case by simp
  next
    case (BridgeC0_1 a)
    show ?case unfolding bind by (rule all_cand[where A="f 0"]; (rule BridgeC0_1.IH, rule valid[OF BridgeC0_1.prems], assumption | use BridgeC0_1.prems in blast))
  next
    case (BridgeC0_2 a b)
    show ?case by (simp only: bridge_interp.simps(3); rule arrow; (rule BridgeC0_2.IH; fact))
  qed
  have ids: "bridge_rel5 f xs (map BridgeC0_0 [k..<k + length xs])" if ctx: "\<forall>n. cand (f n)" for f xs k
  proof (induction xs arbitrary: k)
    case Nil
    show ?case by (simp add: bridge_rel5.intro0)
  next
    case (Cons a xs)
    have eq: "[k..<k + length (a # xs)] = k # [Suc k..<Suc k + length xs]" by (subst upt_rec; simp)
    show ?case by (simp only: eq list.map; rule bridge_rel5.intro1[OF Cons.IH var[OF interp[OF ctx]]])
  qed
  show ?thesis by (intro allI impI; rule ids[where k=0, simplified, unfolded cand_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 list). (\<forall>x2::nat. ((\<forall>x3::nat. ((\<forall>x4::bridge_data0. (((x0 x3) x4) \<longrightarrow> (bridge_rel4 x4))) \<and> ((\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. (((x0 x3) x4) \<longrightarrow> ((bridge_rel2 x4 x5) \<longrightarrow> ((x0 x3) x5))))) \<and> (\<forall>x4::bridge_data0. ((bridge_rel1 x4) \<longrightarrow> ((\<forall>x6::bridge_data0. ((bridge_rel2 x4 x6) \<longrightarrow> ((x0 x3) x6))) \<longrightarrow> ((x0 x3) x4))))))) \<longrightarrow> (bridge_rel5 x0 x1 (map (\<lambda>x4::nat. (BridgeC0_0 x4)) [x2..<x2 + (length x1)]))))))"
proof -
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel4 t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> bridge_rel1 t \<Longrightarrow> (\<And>u. bridge_rel2 t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (BridgeC0_0 n)" for X n by (rule sat[OF _ bridge_rel1.intro0]; simp add: leaf)
  have left_sn: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel4 t" for s t u
    by (induction s arbitrary: t u rule: bridge_rel4.induct; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro2)
  have arrow: "cand (\<lambda>a. \<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b))" if cx: "cand X" and cy: "cand Y" for X Y
  proof -
    have norm: "bridge_rel4 a" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" for a
    proof -
      have y: "Y (BridgeC0_2 a (BridgeC0_0 0))" using h var[OF cx] by blast
      show ?thesis by (rule left_sn[OF sn[OF cy y] refl])
    qed
    have cl: "Y (BridgeC0_2 a' b)" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" and r: "bridge_rel2 a a'" and x: "X b" for a a' b
      by (rule closed[OF cy _ bridge_rel2.intro2[OF r]]; use h x in blast)
    have saturation: "Y (BridgeC0_2 a b)" if v: "bridge_rel1 a" and h: "\<forall>u. bridge_rel2 a u \<longrightarrow> (\<forall>z. X z \<longrightarrow> Y (BridgeC0_2 u z))" and xb: "X b" for a b
    proof -
      have no: "a \<noteq> BridgeC0_1 t" for t using v by (cases rule: bridge_rel1.cases; simp)
      from sn[OF cx xb] xb show ?thesis
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 a b) u"
          from app_inv[OF r] show "Y u"
            using no h intro0 closed[OF cx intro0.prems] by blast
        qed
      qed
    qed
    show ?thesis unfolding cand_def by (intro conjI allI impI; (rule norm, assumption | rule cl, assumption, assumption, assumption | rule saturation, assumption+))
  qed
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have all_cand: "cand (\<lambda>t. \<forall>X. cand X \<longrightarrow> Y X t)" if h: "\<And>X. cand X \<Longrightarrow> cand (Y X)" and c: "cand A" for Y A
  proof -
    have n: "bridge_rel4 t" if p: "\<forall>X. cand X \<longrightarrow> Y X t" for t by (rule sn[OF h[OF c]]; use p c in blast)
    have r: "Y X u" if p: "\<forall>X. cand X \<longrightarrow> Y X t" and b: "bridge_rel2 t u" and x: "cand X" for t u X
      by (rule closed[OF h[OF x] _ b]; use p x in blast)
    have s: "Y X t" if v: "bridge_rel1 t" and p: "\<forall>u. bridge_rel2 t u \<longrightarrow> (\<forall>X. cand X \<longrightarrow> Y X u)" and x: "cand X" for t X
      by (rule sat[OF h[OF x] v]; use p x in blast)
    show ?thesis by (subst cand_def; intro conjI allI impI; (rule n, assumption | rule r, assumption, assumption, assumption | rule s, assumption+))
  qed
  have interp: "(\<forall>n. cand (f n)) \<Longrightarrow> cand (bridge_interp f a)" for a f
  proof (induction a arbitrary: f)
    case (BridgeC0_0 i)
    then show ?case by simp
  next
    case (BridgeC0_1 a)
    show ?case unfolding bind by (rule all_cand[where A="f 0"]; (rule BridgeC0_1.IH, rule valid[OF BridgeC0_1.prems], assumption | use BridgeC0_1.prems in blast))
  next
    case (BridgeC0_2 a b)
    show ?case by (simp only: bridge_interp.simps(3); rule arrow; (rule BridgeC0_2.IH; fact))
  qed
  have ids: "bridge_rel5 f xs (map BridgeC0_0 [k..<k + length xs])" if ctx: "\<forall>n. cand (f n)" for f xs k
  proof (induction xs arbitrary: k)
    case Nil
    show ?case by (simp add: bridge_rel5.intro0)
  next
    case (Cons a xs)
    have eq: "[k..<k + length (a # xs)] = k # [Suc k..<Suc k + length xs]" by (subst upt_rec; simp)
    show ?case by (simp only: eq list.map; rule bridge_rel5.intro1[OF Cons.IH var[OF interp[OF ctx]]])
  qed
  show ?thesis by (intro allI impI; rule ids[unfolded cand_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 list). (\<forall>x2::(bridge_data0 list). ((bridge_rel5 x0 x1 x2) \<longrightarrow> ((length x1) = (length x2))))))"
proof -
  show ?thesis by (intro allI impI; erule bridge_rel5.induct; simp)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 list). (\<forall>x2::(bridge_data0 list). (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x4::bridge_data0. ((x3 x4) \<longrightarrow> (bridge_rel4 x4))) \<and> ((\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x3 x4) \<longrightarrow> ((bridge_rel2 x4 x5) \<longrightarrow> (x3 x5))))) \<and> (\<forall>x4::bridge_data0. ((bridge_rel1 x4) \<longrightarrow> ((\<forall>x6::bridge_data0. ((bridge_rel2 x4 x6) \<longrightarrow> (x3 x6))) \<longrightarrow> (x3 x4)))))) \<longrightarrow> ((\<forall>x5::nat. ((\<forall>x6::bridge_data0. (((x0 x5) x6) \<longrightarrow> (bridge_rel4 x6))) \<and> ((\<forall>x6::bridge_data0. (\<forall>x7::bridge_data0. (((x0 x5) x6) \<longrightarrow> ((bridge_rel2 x6 x7) \<longrightarrow> ((x0 x5) x7))))) \<and> (\<forall>x6::bridge_data0. ((bridge_rel1 x6) \<longrightarrow> ((\<forall>x8::bridge_data0. ((bridge_rel2 x6 x8) \<longrightarrow> ((x0 x5) x8))) \<longrightarrow> ((x0 x5) x6))))))) \<longrightarrow> ((bridge_rel5 x0 x1 x2) \<longrightarrow> (bridge_rel5 (\<lambda>x7::nat. (if x7 < (0::nat) then (x0 x7) else if x7 = (0::nat) then x3 else (x0 (x7 - (1::nat))))) (map (bridge_tree_op1 (0::nat)) x1) x2))))))))"
proof -
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have swap: "ins (Suc d) (ins 0 f Y) X = ins 0 (ins d f X) Y" for d f X Y
    by (auto simp: ins_def fun_eq_iff split: if_splits; presburger)
  have sh: "bridge_interp (ins d f X) (bridge_tree_op1 d a) = bridge_interp f a" for d f X a
  proof (induction a arbitrary: d f)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    show ?case by (simp add: bind swap[symmetric] BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a b)
    then show ?case by simp
  qed
  have compat_shift: "bridge_rel5 f xs ys \<Longrightarrow> bridge_rel5 (ins 0 f X) (map (bridge_tree_op1 0) xs) ys" for f xs ys X
    by (induction rule: bridge_rel5.induct; simp; (rule bridge_rel5.intro0 | rule bridge_rel5.intro1, assumption, simp only: sh))
  show ?thesis by (intro allI impI; rule compat_shift[unfolded ins_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::(bridge_data0 list). (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_rel0 x0 (BridgeC0_0 x1) x2) \<longrightarrow> ((length x0) > x1)))))"
proof -
  have bound: "bridge_rel0 xs t ty \<Longrightarrow> bridge_tree_op0 t \<le> length xs" for xs t ty
    by (induction rule: bridge_rel0.induct; auto; presburger)
  show ?thesis by (intro allI impI; drule bound; simp_all)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::(bridge_data0 list). (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((bridge_rel0 x0 x1 x2) \<longrightarrow> (\<forall>x4::nat. ((x1 = (BridgeC0_0 x4)) \<longrightarrow> ((length x0) > x4)))))))"
proof -
  have bound: "bridge_rel0 xs t ty \<Longrightarrow> bridge_tree_op0 t \<le> length xs" for xs t ty
    by (induction rule: bridge_rel0.induct; auto; presburger)
  show ?thesis by (intro allI impI; drule bound; simp_all)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::(bridge_data0 list). (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((bridge_rel0 x0 x1 x2) \<longrightarrow> ((bridge_tree_op0 x1) \<le> (length x0))))))"
proof -
  have bound: "bridge_rel0 xs t ty \<Longrightarrow> bridge_tree_op0 t \<le> length xs" for xs t ty
    by (induction rule: bridge_rel0.induct; auto; presburger)
  show ?thesis by (intro allI impI; drule bound; simp_all)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::bridge_data0. ((\<forall>x2::nat. ((\<forall>x3::bridge_data0. (((x0 x2) x3) \<longrightarrow> (bridge_rel4 x3))) \<and> ((\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. (((x0 x2) x3) \<longrightarrow> ((bridge_rel2 x3 x4) \<longrightarrow> ((x0 x2) x4))))) \<and> (\<forall>x3::bridge_data0. ((bridge_rel1 x3) \<longrightarrow> ((\<forall>x5::bridge_data0. ((bridge_rel2 x3 x5) \<longrightarrow> ((x0 x2) x5))) \<longrightarrow> ((x0 x2) x3))))))) \<longrightarrow> ((\<forall>x3::bridge_data0. ((bridge_interp x0 x1 x3) \<longrightarrow> (bridge_rel4 x3))) \<and> ((\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((bridge_interp x0 x1 x3) \<longrightarrow> ((bridge_rel2 x3 x4) \<longrightarrow> (bridge_interp x0 x1 x4))))) \<and> (\<forall>x3::bridge_data0. ((bridge_rel1 x3) \<longrightarrow> ((\<forall>x5::bridge_data0. ((bridge_rel2 x3 x5) \<longrightarrow> (bridge_interp x0 x1 x5))) \<longrightarrow> (bridge_interp x0 x1 x3)))))))))"
proof -
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel4 t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> bridge_rel1 t \<Longrightarrow> (\<And>u. bridge_rel2 t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (BridgeC0_0 n)" for X n by (rule sat[OF _ bridge_rel1.intro0]; simp add: leaf)
  have left_sn: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel4 t" for s t u
    by (induction s arbitrary: t u rule: bridge_rel4.induct; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro2)
  have arrow: "cand (\<lambda>a. \<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b))" if cx: "cand X" and cy: "cand Y" for X Y
  proof -
    have norm: "bridge_rel4 a" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" for a
    proof -
      have y: "Y (BridgeC0_2 a (BridgeC0_0 0))" using h var[OF cx] by blast
      show ?thesis by (rule left_sn[OF sn[OF cy y] refl])
    qed
    have cl: "Y (BridgeC0_2 a' b)" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" and r: "bridge_rel2 a a'" and x: "X b" for a a' b
      by (rule closed[OF cy _ bridge_rel2.intro2[OF r]]; use h x in blast)
    have saturation: "Y (BridgeC0_2 a b)" if v: "bridge_rel1 a" and h: "\<forall>u. bridge_rel2 a u \<longrightarrow> (\<forall>z. X z \<longrightarrow> Y (BridgeC0_2 u z))" and xb: "X b" for a b
    proof -
      have no: "a \<noteq> BridgeC0_1 t" for t using v by (cases rule: bridge_rel1.cases; simp)
      from sn[OF cx xb] xb show ?thesis
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 a b) u"
          from app_inv[OF r] show "Y u"
            using no h intro0 closed[OF cx intro0.prems] by blast
        qed
      qed
    qed
    show ?thesis unfolding cand_def by (intro conjI allI impI; (rule norm, assumption | rule cl, assumption, assumption, assumption | rule saturation, assumption+))
  qed
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have all_cand: "cand (\<lambda>t. \<forall>X. cand X \<longrightarrow> Y X t)" if h: "\<And>X. cand X \<Longrightarrow> cand (Y X)" and c: "cand A" for Y A
  proof -
    have n: "bridge_rel4 t" if p: "\<forall>X. cand X \<longrightarrow> Y X t" for t by (rule sn[OF h[OF c]]; use p c in blast)
    have r: "Y X u" if p: "\<forall>X. cand X \<longrightarrow> Y X t" and b: "bridge_rel2 t u" and x: "cand X" for t u X
      by (rule closed[OF h[OF x] _ b]; use p x in blast)
    have s: "Y X t" if v: "bridge_rel1 t" and p: "\<forall>u. bridge_rel2 t u \<longrightarrow> (\<forall>X. cand X \<longrightarrow> Y X u)" and x: "cand X" for t X
      by (rule sat[OF h[OF x] v]; use p x in blast)
    show ?thesis by (subst cand_def; intro conjI allI impI; (rule n, assumption | rule r, assumption, assumption, assumption | rule s, assumption+))
  qed
  have interp: "(\<forall>n. cand (f n)) \<Longrightarrow> cand (bridge_interp f a)" for a f
  proof (induction a arbitrary: f)
    case (BridgeC0_0 i)
    then show ?case by simp
  next
    case (BridgeC0_1 a)
    show ?case unfolding bind by (rule all_cand[where A="f 0"]; (rule BridgeC0_1.IH, rule valid[OF BridgeC0_1.prems], assumption | use BridgeC0_1.prems in blast))
  next
    case (BridgeC0_2 a b)
    show ?case by (simp only: bridge_interp.simps(3); rule arrow; (rule BridgeC0_2.IH; fact))
  qed
  show ?thesis by (intro allI impI; rule interp[unfolded cand_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::bridge_data0. (\<forall>x3::nat. (((\<forall>x4::bridge_data0. ((x1 x4) \<longrightarrow> (bridge_rel4 x4))) \<and> ((\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x1 x4) \<longrightarrow> ((bridge_rel2 x4 x5) \<longrightarrow> (x1 x5))))) \<and> (\<forall>x4::bridge_data0. ((bridge_rel1 x4) \<longrightarrow> ((\<forall>x6::bridge_data0. ((bridge_rel2 x4 x6) \<longrightarrow> (x1 x6))) \<longrightarrow> (x1 x4)))))) \<longrightarrow> ((\<forall>x5::nat. ((\<forall>x6::bridge_data0. (((x0 x5) x6) \<longrightarrow> (bridge_rel4 x6))) \<and> ((\<forall>x6::bridge_data0. (\<forall>x7::bridge_data0. (((x0 x5) x6) \<longrightarrow> ((bridge_rel2 x6 x7) \<longrightarrow> ((x0 x5) x7))))) \<and> (\<forall>x6::bridge_data0. ((bridge_rel1 x6) \<longrightarrow> ((\<forall>x8::bridge_data0. ((bridge_rel2 x6 x8) \<longrightarrow> ((x0 x5) x8))) \<longrightarrow> ((x0 x5) x6))))))) \<longrightarrow> (\<forall>x6::bridge_data0. ((bridge_interp x0 x2 x6) \<longleftrightarrow> (bridge_interp (\<lambda>x7::nat. (if x7 < x3 then (x0 x7) else if x7 = x3 then x1 else (x0 (x7 - (1::nat))))) (bridge_tree_op1 x3 x2) x6)))))))))"
proof -
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have swap: "ins (Suc d) (ins 0 f Y) X = ins 0 (ins d f X) Y" for d f X Y
    by (auto simp: ins_def fun_eq_iff split: if_splits; presburger)
  have sh: "bridge_interp (ins d f X) (bridge_tree_op1 d a) = bridge_interp f a" for d f X a
  proof (induction a arbitrary: d f)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    show ?case by (simp add: bind swap[symmetric] BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a b)
    then show ?case by simp
  qed
  show ?thesis by (intro allI impI; simp only: sh[unfolded ins_def])
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. (\<forall>x3::nat. ((\<forall>x4::nat. ((\<forall>x5::bridge_data0. (((x0 x4) x5) \<longrightarrow> (bridge_rel4 x5))) \<and> ((\<forall>x5::bridge_data0. (\<forall>x6::bridge_data0. (((x0 x4) x5) \<longrightarrow> ((bridge_rel2 x5 x6) \<longrightarrow> ((x0 x4) x6))))) \<and> (\<forall>x5::bridge_data0. ((bridge_rel1 x5) \<longrightarrow> ((\<forall>x7::bridge_data0. ((bridge_rel2 x5 x7) \<longrightarrow> ((x0 x4) x7))) \<longrightarrow> ((x0 x4) x5))))))) \<longrightarrow> (\<forall>x5::bridge_data0. ((bridge_interp (\<lambda>x6::nat. (if x6 < x3 then (x0 x6) else if x6 = x3 then (bridge_interp x0 x2) else (x0 (x6 - (1::nat))))) x1 x5) \<longleftrightarrow> (bridge_interp x0 (bridge_tree_op2 x3 x1 x2) x5))))))))"
proof -
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have swap: "ins (Suc d) (ins 0 f Y) X = ins 0 (ins d f X) Y" for d f X Y
    by (auto simp: ins_def fun_eq_iff split: if_splits; presburger)
  have sh: "bridge_interp (ins d f X) (bridge_tree_op1 d a) = bridge_interp f a" for d f X a
  proof (induction a arbitrary: d f)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    show ?case by (simp add: bind swap[symmetric] BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a b)
    then show ?case by simp
  qed
  have sub: "bridge_interp (ins d f (bridge_interp f b)) a = bridge_interp f (bridge_tree_op2 d a b)" for a f b d
  proof (induction a arbitrary: f b d)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    have eq: "ins 0 (ins d f (bridge_interp f b)) X = ins (Suc d) (ins 0 f X) (bridge_interp (ins 0 f X) (bridge_tree_op1 0 b))" for X
      by (simp only: sh swap)
    show ?case by (simp add: bind eq BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a c)
    then show ?case by simp
  qed
  show ?thesis by (intro allI impI; simp only: sub[unfolded ins_def])
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::nat. (\<forall>x1::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::(bridge_data0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((if x0 < x0 then (x1 x0) else if x0 = x0 then x2 else (x1 (x0 - (1::nat)))) = x2))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((x1 \<ge> x0) \<longrightarrow> ((if (x1 + (1::nat)) < x0 then (x2 (x1 + (1::nat))) else if (x1 + (1::nat)) = x0 then x3 else (x2 ((x1 + (1::nat)) - (1::nat)))) = (x2 x1)))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | (rule arg_cong; linarith; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((x1 < x0) \<longrightarrow> ((if x1 < x0 then (x2 x1) else if x1 = x0 then x3 else (x2 (x1 - (1::nat)))) = (x2 x1)))))))"
  by ((rule allI | rule impI)+; ((rule order_trans, assumption, assumption) | (simp (no_asm) add: algebra_simps; fail) | (rule arg_cong; linarith; fail) | linarith | (simp add: algebra_simps; linarith?)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::(bridge_data0 list). (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((bridge_rel0 x0 x1 x2) \<longrightarrow> (bridge_rel4 x1)))))"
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
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel2 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel2 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel2 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op1 d t)" for t d
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel2 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel2 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel2 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve_leaf: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op2 d t (BridgeC0_0 q))" for t d q
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect_leaf)
  have undo: "bridge_tree_op2 (Suc n) (bridge_tree_op1 p (bridge_tree_op2 p t (BridgeC0_0 n))) (BridgeC0_0 p) = t" if "bridge_tree_op0 t \<le> n" for t p n
    using that by (induction t arbitrary: p n; auto split: if_splits; presburger)
  have restore: "(\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))) \<Longrightarrow> bridge_rel4 t" for t
  proof -
    assume h: "\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))"
    have a: "bridge_rel4 (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t))))" by (rule preserve; simp add: h)
    have b: "bridge_rel4 (bridge_tree_op2 (Suc (bridge_tree_op0 t)) (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t)))) (BridgeC0_0 0))" by (rule preserve_leaf[OF a])
    from b show ?thesis by (simp only: undo[OF order_refl])
  qed
  have beta: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 (bridge_tree_op2 n t v) (bridge_tree_op2 n u v)" for t u n v
    by (induction arbitrary: n v rule: bridge_rel2.induct; auto simp: comp intro: bridge_rel2.intros)
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel4 t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> bridge_rel1 t \<Longrightarrow> (\<And>u. bridge_rel2 t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (BridgeC0_0 n)" for X n by (rule sat[OF _ bridge_rel1.intro0]; simp add: leaf)
  have left_sn: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel4 t" for s t u
    by (induction s arbitrary: t u rule: bridge_rel4.induct; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro2)
  have arrow: "cand (\<lambda>a. \<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b))" if cx: "cand X" and cy: "cand Y" for X Y
  proof -
    have norm: "bridge_rel4 a" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" for a
    proof -
      have y: "Y (BridgeC0_2 a (BridgeC0_0 0))" using h var[OF cx] by blast
      show ?thesis by (rule left_sn[OF sn[OF cy y] refl])
    qed
    have cl: "Y (BridgeC0_2 a' b)" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" and r: "bridge_rel2 a a'" and x: "X b" for a a' b
      by (rule closed[OF cy _ bridge_rel2.intro2[OF r]]; use h x in blast)
    have saturation: "Y (BridgeC0_2 a b)" if v: "bridge_rel1 a" and h: "\<forall>u. bridge_rel2 a u \<longrightarrow> (\<forall>z. X z \<longrightarrow> Y (BridgeC0_2 u z))" and xb: "X b" for a b
    proof -
      have no: "a \<noteq> BridgeC0_1 t" for t using v by (cases rule: bridge_rel1.cases; simp)
      from sn[OF cx xb] xb show ?thesis
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 a b) u"
          from app_inv[OF r] show "Y u"
            using no h intro0 closed[OF cx intro0.prems] by blast
        qed
      qed
    qed
    show ?thesis unfolding cand_def by (intro conjI allI impI; (rule norm, assumption | rule cl, assumption, assumption, assumption | rule saturation, assumption+))
  qed
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have all_cand: "cand (\<lambda>t. \<forall>X. cand X \<longrightarrow> Y X t)" if h: "\<And>X. cand X \<Longrightarrow> cand (Y X)" and c: "cand A" for Y A
  proof -
    have n: "bridge_rel4 t" if p: "\<forall>X. cand X \<longrightarrow> Y X t" for t by (rule sn[OF h[OF c]]; use p c in blast)
    have r: "Y X u" if p: "\<forall>X. cand X \<longrightarrow> Y X t" and b: "bridge_rel2 t u" and x: "cand X" for t u X
      by (rule closed[OF h[OF x] _ b]; use p x in blast)
    have s: "Y X t" if v: "bridge_rel1 t" and p: "\<forall>u. bridge_rel2 t u \<longrightarrow> (\<forall>X. cand X \<longrightarrow> Y X u)" and x: "cand X" for t X
      by (rule sat[OF h[OF x] v]; use p x in blast)
    show ?thesis by (subst cand_def; intro conjI allI impI; (rule n, assumption | rule r, assumption, assumption, assumption | rule s, assumption+))
  qed
  have interp: "(\<forall>n. cand (f n)) \<Longrightarrow> cand (bridge_interp f a)" for a f
  proof (induction a arbitrary: f)
    case (BridgeC0_0 i)
    then show ?case by simp
  next
    case (BridgeC0_1 a)
    show ?case unfolding bind by (rule all_cand[where A="f 0"]; (rule BridgeC0_1.IH, rule valid[OF BridgeC0_1.prems], assumption | use BridgeC0_1.prems in blast))
  next
    case (BridgeC0_2 a b)
    show ?case by (simp only: bridge_interp.simps(3); rule arrow; (rule BridgeC0_2.IH; fact))
  qed
  have abstraction: "Y (BridgeC0_2 (BridgeC0_1 a) b)" if cx: "cand X" and cy: "cand Y"
    and h: "\<forall>v. X v \<longrightarrow> Y (bridge_tree_op2 0 a v)" and xb: "X b" for X Y a b
  proof -
    have na: "bridge_rel4 a" by (rule restore; intro allI; rule sn[OF cy]; use h var[OF cx] in blast)
    from na h xb show ?thesis
    proof (induction arbitrary: b rule: bridge_rel4.induct)
      case (intro0 a)
      have left: "Y (BridgeC0_2 p b')" if r: "bridge_rel2 (BridgeC0_1 a) p" and x: "X b'" for p b'
      proof -
        obtain a' where s: "bridge_rel2 a a'" and p: "p = BridgeC0_1 a'" using abs_inv[OF r] by blast
        have h': "\<forall>v. X v \<longrightarrow> Y (bridge_tree_op2 0 a' v)"
          by (intro allI impI; rule closed[OF cy _ beta[OF s]]; use intro0.prems(1) in blast)
        show ?thesis unfolding p using intro0 s h' x by blast
      qed
      note body = intro0.prems(1)
      from sn[OF cx intro0.prems(2)] intro0.prems(2) show ?case
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 (BridgeC0_1 a) b) u"
          from app_inv[OF r] show "Y u"
            apply (elim disjE exE conjE)
            subgoal using body intro0.prems by auto
            subgoal using left intro0.prems by blast
            subgoal using intro0 closed[OF cx intro0.prems] by blast
            done
        qed
      qed
    qed
  qed
  have swap: "ins (Suc d) (ins 0 f Y) X = ins 0 (ins d f X) Y" for d f X Y
    by (auto simp: ins_def fun_eq_iff split: if_splits; presburger)
  have sh: "bridge_interp (ins d f X) (bridge_tree_op1 d a) = bridge_interp f a" for d f X a
  proof (induction a arbitrary: d f)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    show ?case by (simp add: bind swap[symmetric] BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a b)
    then show ?case by simp
  qed
  have sub: "bridge_interp (ins d f (bridge_interp f b)) a = bridge_interp f (bridge_tree_op2 d a b)" for a f b d
  proof (induction a arbitrary: f b d)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    have eq: "ins 0 (ins d f (bridge_interp f b)) X = ins (Suc d) (ins 0 f X) (bridge_interp (ins 0 f X) (bridge_tree_op1 0 b))" for X
      by (simp only: sh swap)
    show ?case by (simp add: bind eq BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a c)
    then show ?case by simp
  qed
  have compat_shift: "bridge_rel5 f xs ys \<Longrightarrow> bridge_rel5 (ins 0 f X) (map (bridge_tree_op1 0) xs) ys" for f xs ys X
    by (induction rule: bridge_rel5.induct; simp; (rule bridge_rel5.intro0 | rule bridge_rel5.intro1, assumption, simp only: sh))
  have maps: "bridge_tree_op1 0 \<circ> bridge_tree_op1 n = bridge_tree_op1 (Suc n) \<circ> bridge_tree_op1 0" for n by (auto simp: fun_eq_iff comm)
  have cons: "bridge_tree_op3 n t (v # vs) = bridge_tree_op2 n (bridge_tree_op3 (n + 1) t (map (bridge_tree_op1 n) vs)) v" for n t v vs
    by (induction t arbitrary: n vs v; auto simp: cancel_sub maps nth_Cons' split: if_splits; presburger)
  have fundamental: "bridge_rel0 xs t a \<Longrightarrow> (\<forall>n. cand (f n)) \<Longrightarrow> bridge_rel5 f xs ys \<Longrightarrow> bridge_interp f a (bridge_tree_op3 0 t ys)" for xs t a f ys
  proof (induction arbitrary: f ys rule: bridge_rel0.induct)
    case intro0
    from intro0.prems(2) show ?case by (cases rule: bridge_rel5.cases; simp)
  next
    case intro1
    from intro1.prems(2) show ?case
      by (cases rule: bridge_rel5.cases; use intro1.IH[OF intro1.prems(1)] in force)
  next
    case intro2
    show ?case
      apply (simp only: bridge_interp.simps(3) bridge_tree_op3.simps(2))
      apply (intro allI impI)
      apply (rule abstraction[OF interp[OF intro2.prems(1)] interp[OF intro2.prems(1)]])
       apply (intro allI impI)
       apply (subst cons[symmetric])
       apply (rule intro2.IH[OF intro2.prems(1) bridge_rel5.intro1[OF intro2.prems(2)]], assumption)
      by assumption
  next
    case intro3
    from intro3.IH(1)[OF intro3.prems] intro3.IH(2)[OF intro3.prems] show ?case
      by (simp only: bridge_interp.simps(3) bridge_tree_op3.simps(3); blast)
  next
    case intro4
    show ?case by (simp only: bind; intro allI impI; rule intro4.IH[OF valid[OF intro4.prems(1)] compat_shift[OF intro4.prems(2)]]; assumption)
  next
    case intro5
    from intro5.IH[OF intro5.prems] show ?case
      by (simp only: bind sub[symmetric]; meson interp[OF intro5.prems(1)])
  qed
  have ids: "bridge_rel5 f xs (map BridgeC0_0 [k..<k + length xs])" if ctx: "\<forall>n. cand (f n)" for f xs k
  proof (induction xs arbitrary: k)
    case Nil
    show ?case by (simp add: bridge_rel5.intro0)
  next
    case (Cons a xs)
    have eq: "[k..<k + length (a # xs)] = k # [Suc k..<Suc k + length xs]" by (subst upt_rec; simp)
    show ?case by (simp only: eq list.map; rule bridge_rel5.intro1[OF Cons.IH var[OF interp[OF ctx]]])
  qed
  have lift_ids: "bridge_tree_op1 0 \<circ> (\<lambda>i. BridgeC0_0 (d + i)) = (\<lambda>i. BridgeC0_0 (Suc d + i))" for d by (auto simp: fun_eq_iff)
  have same: "bridge_tree_op0 t \<le> d + n \<Longrightarrow> bridge_tree_op3 d t (map (\<lambda>i. BridgeC0_0 (d + i)) [0..<n]) = t" for t d n
  proof (induction t arbitrary: d n)
    case (BridgeC0_1 t)
    then have "bridge_tree_op0 t \<le> Suc d + n" by simp
    from BridgeC0_1.IH[OF this] show ?case by (simp add: lift_ids)
  qed (auto split: if_splits)
  have bound: "bridge_rel0 xs t a \<Longrightarrow> bridge_tree_op0 t \<le> length xs" for xs t a
    by (induction rule: bridge_rel0.induct; auto; presburger)
  have step: "bridge_rel4 t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> bridge_rel4 u" for t u by (erule bridge_rel4.cases; blast)
  have normal: "cand bridge_rel4" unfolding cand_def
    by (intro conjI allI impI; (assumption | rule step, assumption, assumption | rule bridge_rel4.intro0, assumption))
  have ctx: "\<forall>n::nat. cand ((\<lambda>_. bridge_rel4) n)" using normal by simp
  have typed_normal: "bridge_rel4 t" if deriv: "bridge_rel0 xs t a" for xs t a
  proof -
    have h: "bridge_interp (\<lambda>_. bridge_rel4) a (bridge_tree_op3 0 t (map BridgeC0_0 [0..<length xs]))"
      by (rule fundamental[OF deriv ctx ids[OF ctx, where k=0, simplified]])
    have eq: "bridge_tree_op3 0 t (map BridgeC0_0 [0..<length xs]) = t" using same[where d=0 and n="length xs" and t=t] bound[OF deriv] by simp
    show ?thesis by (rule sn[OF interp[OF ctx] h[unfolded eq]])
  qed
  show ?thesis by (intro allI impI; rule typed_normal; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 list). (\<forall>x2::(bridge_data0 list). (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((\<forall>x5::nat. ((\<forall>x6::bridge_data0. (((x0 x5) x6) \<longrightarrow> (bridge_rel4 x6))) \<and> ((\<forall>x6::bridge_data0. (\<forall>x7::bridge_data0. (((x0 x5) x6) \<longrightarrow> ((bridge_rel2 x6 x7) \<longrightarrow> ((x0 x5) x7))))) \<and> (\<forall>x6::bridge_data0. ((bridge_rel1 x6) \<longrightarrow> ((\<forall>x8::bridge_data0. ((bridge_rel2 x6 x8) \<longrightarrow> ((x0 x5) x8))) \<longrightarrow> ((x0 x5) x6))))))) \<longrightarrow> ((bridge_rel5 x0 x1 x2) \<longrightarrow> ((bridge_rel0 x1 x3 x4) \<longrightarrow> (bridge_interp x0 x4 (bridge_tree_op3 (0::nat) x3 x2))))))))))"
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
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel2 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel2 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel2 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op1 d t)" for t d
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel2 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel2 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel2 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve_leaf: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op2 d t (BridgeC0_0 q))" for t d q
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect_leaf)
  have undo: "bridge_tree_op2 (Suc n) (bridge_tree_op1 p (bridge_tree_op2 p t (BridgeC0_0 n))) (BridgeC0_0 p) = t" if "bridge_tree_op0 t \<le> n" for t p n
    using that by (induction t arbitrary: p n; auto split: if_splits; presburger)
  have restore: "(\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))) \<Longrightarrow> bridge_rel4 t" for t
  proof -
    assume h: "\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))"
    have a: "bridge_rel4 (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t))))" by (rule preserve; simp add: h)
    have b: "bridge_rel4 (bridge_tree_op2 (Suc (bridge_tree_op0 t)) (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t)))) (BridgeC0_0 0))" by (rule preserve_leaf[OF a])
    from b show ?thesis by (simp only: undo[OF order_refl])
  qed
  have beta: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 (bridge_tree_op2 n t v) (bridge_tree_op2 n u v)" for t u n v
    by (induction arbitrary: n v rule: bridge_rel2.induct; auto simp: comp intro: bridge_rel2.intros)
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel4 t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> bridge_rel1 t \<Longrightarrow> (\<And>u. bridge_rel2 t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (BridgeC0_0 n)" for X n by (rule sat[OF _ bridge_rel1.intro0]; simp add: leaf)
  have left_sn: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel4 t" for s t u
    by (induction s arbitrary: t u rule: bridge_rel4.induct; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro2)
  have arrow: "cand (\<lambda>a. \<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b))" if cx: "cand X" and cy: "cand Y" for X Y
  proof -
    have norm: "bridge_rel4 a" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" for a
    proof -
      have y: "Y (BridgeC0_2 a (BridgeC0_0 0))" using h var[OF cx] by blast
      show ?thesis by (rule left_sn[OF sn[OF cy y] refl])
    qed
    have cl: "Y (BridgeC0_2 a' b)" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" and r: "bridge_rel2 a a'" and x: "X b" for a a' b
      by (rule closed[OF cy _ bridge_rel2.intro2[OF r]]; use h x in blast)
    have saturation: "Y (BridgeC0_2 a b)" if v: "bridge_rel1 a" and h: "\<forall>u. bridge_rel2 a u \<longrightarrow> (\<forall>z. X z \<longrightarrow> Y (BridgeC0_2 u z))" and xb: "X b" for a b
    proof -
      have no: "a \<noteq> BridgeC0_1 t" for t using v by (cases rule: bridge_rel1.cases; simp)
      from sn[OF cx xb] xb show ?thesis
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 a b) u"
          from app_inv[OF r] show "Y u"
            using no h intro0 closed[OF cx intro0.prems] by blast
        qed
      qed
    qed
    show ?thesis unfolding cand_def by (intro conjI allI impI; (rule norm, assumption | rule cl, assumption, assumption, assumption | rule saturation, assumption+))
  qed
  define ins where "ins d f X = (\<lambda>n::nat. if n < d then f n else if n = d then (X::bridge_data0 \<Rightarrow> bool) else f (n - 1))" for d f X
  have bind: "bridge_interp f (BridgeC0_1 a) = (\<lambda>t. \<forall>X. cand X \<longrightarrow> bridge_interp (ins 0 f X) a t)" for f a
    by (simp only: bridge_interp.simps(2) cand_def ins_def; simp)
  have valid: "\<forall>n. cand (ins d f X n)" if "\<forall>n. cand (f n)" "cand X" for d f X
    using that by (auto simp: ins_def)
  have all_cand: "cand (\<lambda>t. \<forall>X. cand X \<longrightarrow> Y X t)" if h: "\<And>X. cand X \<Longrightarrow> cand (Y X)" and c: "cand A" for Y A
  proof -
    have n: "bridge_rel4 t" if p: "\<forall>X. cand X \<longrightarrow> Y X t" for t by (rule sn[OF h[OF c]]; use p c in blast)
    have r: "Y X u" if p: "\<forall>X. cand X \<longrightarrow> Y X t" and b: "bridge_rel2 t u" and x: "cand X" for t u X
      by (rule closed[OF h[OF x] _ b]; use p x in blast)
    have s: "Y X t" if v: "bridge_rel1 t" and p: "\<forall>u. bridge_rel2 t u \<longrightarrow> (\<forall>X. cand X \<longrightarrow> Y X u)" and x: "cand X" for t X
      by (rule sat[OF h[OF x] v]; use p x in blast)
    show ?thesis by (subst cand_def; intro conjI allI impI; (rule n, assumption | rule r, assumption, assumption, assumption | rule s, assumption+))
  qed
  have interp: "(\<forall>n. cand (f n)) \<Longrightarrow> cand (bridge_interp f a)" for a f
  proof (induction a arbitrary: f)
    case (BridgeC0_0 i)
    then show ?case by simp
  next
    case (BridgeC0_1 a)
    show ?case unfolding bind by (rule all_cand[where A="f 0"]; (rule BridgeC0_1.IH, rule valid[OF BridgeC0_1.prems], assumption | use BridgeC0_1.prems in blast))
  next
    case (BridgeC0_2 a b)
    show ?case by (simp only: bridge_interp.simps(3); rule arrow; (rule BridgeC0_2.IH; fact))
  qed
  have abstraction: "Y (BridgeC0_2 (BridgeC0_1 a) b)" if cx: "cand X" and cy: "cand Y"
    and h: "\<forall>v. X v \<longrightarrow> Y (bridge_tree_op2 0 a v)" and xb: "X b" for X Y a b
  proof -
    have na: "bridge_rel4 a" by (rule restore; intro allI; rule sn[OF cy]; use h var[OF cx] in blast)
    from na h xb show ?thesis
    proof (induction arbitrary: b rule: bridge_rel4.induct)
      case (intro0 a)
      have left: "Y (BridgeC0_2 p b')" if r: "bridge_rel2 (BridgeC0_1 a) p" and x: "X b'" for p b'
      proof -
        obtain a' where s: "bridge_rel2 a a'" and p: "p = BridgeC0_1 a'" using abs_inv[OF r] by blast
        have h': "\<forall>v. X v \<longrightarrow> Y (bridge_tree_op2 0 a' v)"
          by (intro allI impI; rule closed[OF cy _ beta[OF s]]; use intro0.prems(1) in blast)
        show ?thesis unfolding p using intro0 s h' x by blast
      qed
      note body = intro0.prems(1)
      from sn[OF cx intro0.prems(2)] intro0.prems(2) show ?case
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 (BridgeC0_1 a) b) u"
          from app_inv[OF r] show "Y u"
            apply (elim disjE exE conjE)
            subgoal using body intro0.prems by auto
            subgoal using left intro0.prems by blast
            subgoal using intro0 closed[OF cx intro0.prems] by blast
            done
        qed
      qed
    qed
  qed
  have swap: "ins (Suc d) (ins 0 f Y) X = ins 0 (ins d f X) Y" for d f X Y
    by (auto simp: ins_def fun_eq_iff split: if_splits; presburger)
  have sh: "bridge_interp (ins d f X) (bridge_tree_op1 d a) = bridge_interp f a" for d f X a
  proof (induction a arbitrary: d f)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    show ?case by (simp add: bind swap[symmetric] BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a b)
    then show ?case by simp
  qed
  have sub: "bridge_interp (ins d f (bridge_interp f b)) a = bridge_interp f (bridge_tree_op2 d a b)" for a f b d
  proof (induction a arbitrary: f b d)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: ins_def)
  next
    case (BridgeC0_1 a)
    have eq: "ins 0 (ins d f (bridge_interp f b)) X = ins (Suc d) (ins 0 f X) (bridge_interp (ins 0 f X) (bridge_tree_op1 0 b))" for X
      by (simp only: sh swap)
    show ?case by (simp add: bind eq BridgeC0_1.IH del: bridge_interp.simps(2))
  next
    case (BridgeC0_2 a c)
    then show ?case by simp
  qed
  have compat_shift: "bridge_rel5 f xs ys \<Longrightarrow> bridge_rel5 (ins 0 f X) (map (bridge_tree_op1 0) xs) ys" for f xs ys X
    by (induction rule: bridge_rel5.induct; simp; (rule bridge_rel5.intro0 | rule bridge_rel5.intro1, assumption, simp only: sh))
  have maps: "bridge_tree_op1 0 \<circ> bridge_tree_op1 n = bridge_tree_op1 (Suc n) \<circ> bridge_tree_op1 0" for n by (auto simp: fun_eq_iff comm)
  have cons: "bridge_tree_op3 n t (v # vs) = bridge_tree_op2 n (bridge_tree_op3 (n + 1) t (map (bridge_tree_op1 n) vs)) v" for n t v vs
    by (induction t arbitrary: n vs v; auto simp: cancel_sub maps nth_Cons' split: if_splits; presburger)
  have fundamental: "bridge_rel0 xs t a \<Longrightarrow> (\<forall>n. cand (f n)) \<Longrightarrow> bridge_rel5 f xs ys \<Longrightarrow> bridge_interp f a (bridge_tree_op3 0 t ys)" for xs t a f ys
  proof (induction arbitrary: f ys rule: bridge_rel0.induct)
    case intro0
    from intro0.prems(2) show ?case by (cases rule: bridge_rel5.cases; simp)
  next
    case intro1
    from intro1.prems(2) show ?case
      by (cases rule: bridge_rel5.cases; use intro1.IH[OF intro1.prems(1)] in force)
  next
    case intro2
    show ?case
      apply (simp only: bridge_interp.simps(3) bridge_tree_op3.simps(2))
      apply (intro allI impI)
      apply (rule abstraction[OF interp[OF intro2.prems(1)] interp[OF intro2.prems(1)]])
       apply (intro allI impI)
       apply (subst cons[symmetric])
       apply (rule intro2.IH[OF intro2.prems(1) bridge_rel5.intro1[OF intro2.prems(2)]], assumption)
      by assumption
  next
    case intro3
    from intro3.IH(1)[OF intro3.prems] intro3.IH(2)[OF intro3.prems] show ?case
      by (simp only: bridge_interp.simps(3) bridge_tree_op3.simps(3); blast)
  next
    case intro4
    show ?case by (simp only: bind; intro allI impI; rule intro4.IH[OF valid[OF intro4.prems(1)] compat_shift[OF intro4.prems(2)]]; assumption)
  next
    case intro5
    from intro5.IH[OF intro5.prems] show ?case
      by (simp only: bind sub[symmetric]; meson interp[OF intro5.prems(1)])
  qed
  show ?thesis by (intro allI impI; rule fundamental[unfolded cand_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x2::bridge_data0. ((x1 x2) \<longrightarrow> (bridge_rel4 x2))) \<and> ((\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((x1 x2) \<longrightarrow> ((bridge_rel2 x2 x3) \<longrightarrow> (x1 x3))))) \<and> (\<forall>x2::bridge_data0. ((bridge_rel1 x2) \<longrightarrow> ((\<forall>x4::bridge_data0. ((bridge_rel2 x2 x4) \<longrightarrow> (x1 x4))) \<longrightarrow> (x1 x2)))))) \<longrightarrow> ((\<forall>x3::nat. ((\<forall>x4::bridge_data0. (((x0 x3) x4) \<longrightarrow> (bridge_rel4 x4))) \<and> ((\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. (((x0 x3) x4) \<longrightarrow> ((bridge_rel2 x4 x5) \<longrightarrow> ((x0 x3) x5))))) \<and> (\<forall>x4::bridge_data0. ((bridge_rel1 x4) \<longrightarrow> ((\<forall>x6::bridge_data0. ((bridge_rel2 x4 x6) \<longrightarrow> ((x0 x3) x6))) \<longrightarrow> ((x0 x3) x4))))))) \<longrightarrow> (\<forall>x4::nat. ((\<forall>x5::bridge_data0. ((if x4 < (0::nat) then ((x0 x4) x5) else if x4 = (0::nat) then (x1 x5) else ((x0 (x4 - (1::nat))) x5)) \<longrightarrow> (bridge_rel4 x5))) \<and> ((\<forall>x5::bridge_data0. (\<forall>x6::bridge_data0. ((if x4 < (0::nat) then ((x0 x4) x5) else if x4 = (0::nat) then (x1 x5) else ((x0 (x4 - (1::nat))) x5)) \<longrightarrow> ((bridge_rel2 x5 x6) \<longrightarrow> (if x4 < (0::nat) then ((x0 x4) x6) else if x4 = (0::nat) then (x1 x6) else ((x0 (x4 - (1::nat))) x6)))))) \<and> (\<forall>x5::bridge_data0. ((bridge_rel1 x5) \<longrightarrow> ((\<forall>x7::bridge_data0. ((bridge_rel2 x5 x7) \<longrightarrow> (if x4 < (0::nat) then ((x0 x4) x7) else if x4 = (0::nat) then (x1 x7) else ((x0 (x4 - (1::nat))) x7)))) \<longrightarrow> (if x4 < (0::nat) then ((x0 x4) x5) else if x4 = (0::nat) then (x1 x5) else ((x0 (x4 - (1::nat))) x5))))))))))))"
proof -
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have insert: "cand X \<Longrightarrow> (\<forall>m. cand (f m)) \<Longrightarrow>
    cand (\<lambda>t. if n < (0::nat) then f n t else if n = 0 then X t else f (n-1) t)" for X f n
    by (cases n; simp)
  show ?thesis by (intro allI impI; rule insert[unfolded cand_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::nat. (\<forall>x1::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::(bridge_data0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<lambda>x4::nat. (if x4 < (x0 + (1::nat)) then (if x4 < (0::nat) then (x1 x4) else if x4 = (0::nat) then x3 else (x1 (x4 - (1::nat)))) else if x4 = (x0 + (1::nat)) then x2 else (if (x4 - (1::nat)) < (0::nat) then (x1 (x4 - (1::nat))) else if (x4 - (1::nat)) = (0::nat) then x3 else (x1 ((x4 - (1::nat)) - (1::nat)))))) = (\<lambda>x4::nat. (if x4 < (0::nat) then (if x4 < x0 then (x1 x4) else if x4 = x0 then x2 else (x1 (x4 - (1::nat)))) else if x4 = (0::nat) then x3 else (if (x4 - (1::nat)) < x0 then (x1 (x4 - (1::nat))) else if (x4 - (1::nat)) = x0 then x2 else (x1 ((x4 - (1::nat)) - (1::nat)))))))))))"
  by (auto simp: fun_eq_iff split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. ((bridge_tree_op0 (BridgeC0_1 x1)) = ((bridge_tree_op0 x1) - (1::nat)))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>A0::'a0 set. (\<forall>x1::nat. ((bridge_tree_op0 (BridgeC0_0 x1)) = (x1 + (1::nat)))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((bridge_tree_op0 (BridgeC0_2 x1 x2)) = (max (bridge_tree_op0 x1) (bridge_tree_op0 x2))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). ((map (bridge_tree_op1 x1) (x2 # x3)) = ((bridge_tree_op1 x1 x2) # (map (bridge_tree_op1 x1) x3)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::(bridge_data0 list). (\<forall>x3::nat. (\<forall>x4::bridge_data0. ((if x3 < length (map (bridge_tree_op1 x1) x2) then (map (bridge_tree_op1 x1) x2) ! x3 else (bridge_tree_op1 x1 x4)) = (bridge_tree_op1 x1 (if x3 < length x2 then x2 ! x3 else x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::(bridge_data0 list). ((length (map (bridge_tree_op1 x1) x2)) = (length x2)))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>A0::'a0 set. (\<forall>x1::nat. ((map (bridge_tree_op1 x1) ([]::bridge_data0 list)) = ([]::bridge_data0 list))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 \<le> x1) \<longrightarrow> ((map (bridge_tree_op1 x2) (map (bridge_tree_op1 x1) x3)) = (map (bridge_tree_op1 (x1 + (1::nat))) (map (bridge_tree_op1 x2) x3))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  show ?thesis by (auto simp: comm)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_tree_op1 x1 (BridgeC0_1 x2)) = (BridgeC0_1 (bridge_tree_op1 (x1 + (1::nat)) x2))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1))"
    by (induction x1 arbitrary: x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op1 x1 (BridgeC0_0 x2)) = (BridgeC0_0 (x2 + (1::nat))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. ((x2 < x1) \<longrightarrow> ((bridge_tree_op1 x1 (BridgeC0_0 x2)) = (BridgeC0_0 x2))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op1 x1 (BridgeC0_2 x2 x3)) = (BridgeC0_2 (bridge_tree_op1 x1 x2) (bridge_tree_op1 x1 x3)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))"
    by (induction x3 arbitrary: x1 x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op2 (x1 + (1::nat)) (bridge_tree_op1 x2 x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op2 x1 (bridge_tree_op1 (x2 + (1::nat)) x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  fix x3 :: "bridge_data0"
  show "((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)"
    by (induction x2 arbitrary: x1 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). ((bridge_tree_op3 x1 (BridgeC0_1 x2) x3) = (BridgeC0_1 (bridge_tree_op3 (x1 + (1::nat)) x2 (map (bridge_tree_op1 (0::nat)) x3))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). (\<forall>x4::bridge_data0. ((bridge_tree_op3 x1 x2 (x4 # x3)) = (bridge_tree_op2 x1 (bridge_tree_op3 (x1 + (1::nat)) x2 (map (bridge_tree_op1 x1) x3)) x4)))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (((bridge_tree_op0 x1) \<le> x2) \<longrightarrow> ((bridge_tree_op3 (0::nat) x1 (map (BridgeC0_0) [0..<x2])) = x1)))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. (((bridge_tree_op0 x1) \<le> (x2 + x3)) \<longrightarrow> ((bridge_tree_op3 x2 x1 (map (\<lambda>x5::nat. (BridgeC0_0 (x2 + x5))) [0..<x3])) = x1))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op3 x1 (BridgeC0_0 x2) x3) = (if (x2 - x1) < length x3 then x3 ! (x2 - x1) else (BridgeC0_0 (x2 - (length x3))))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 < x1) \<longrightarrow> ((bridge_tree_op3 x1 (BridgeC0_0 x2) x3) = (BridgeC0_0 x2)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_tree_op3 x1 x2 ([]::bridge_data0 list)) = x2))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  show "((bridge_tree_op3 x1 x2 ([]::bridge_data0 list)) = x2)"
    by (induction x2 arbitrary: x1; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. (\<forall>x4::(bridge_data0 list). ((bridge_tree_op3 x1 (BridgeC0_2 x2 x3) x4) = (BridgeC0_2 (bridge_tree_op3 x1 x2 x4) (bridge_tree_op3 x1 x3 x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op2 x1 (BridgeC0_1 x2) x3) = (BridgeC0_1 (bridge_tree_op2 (x1 + (1::nat)) x2 (bridge_tree_op1 (0::nat) x3))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_tree_op2 x1 (BridgeC0_0 x1) x2) = x2))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 > x1) \<longrightarrow> ((bridge_tree_op2 x1 (BridgeC0_0 x2) x3) = (BridgeC0_0 (x2 - (1::nat)))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 < x1) \<longrightarrow> ((bridge_tree_op2 x1 (BridgeC0_0 x2) x3) = (BridgeC0_0 x2)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((bridge_tree_op2 x1 (BridgeC0_2 x2 x3) x4) = (BridgeC0_2 (bridge_tree_op2 x1 x2 x4) (bridge_tree_op2 x1 x3 x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x1 \<le> x2) \<longrightarrow> ((bridge_tree_op2 x2 (bridge_tree_op2 x1 x3 x4) x5) = (bridge_tree_op2 x1 (bridge_tree_op2 (x2 + (1::nat)) x3 (bridge_tree_op1 x1 x5)) (bridge_tree_op2 x2 x4 x5))))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (((x1 x2) x3) \<longrightarrow> (((x1 x2) x4) \<longrightarrow> (\<exists>x7::'a0. x7 \<in> A0 \<and> (((x1 x3) x7) \<and> ((x1 x4) x7)))))))) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> ((bridge_rtc A0 x1 x3 x4) \<longrightarrow> ((bridge_rtc A0 x1 x3 x5) \<longrightarrow> (\<exists>x8::'a0. x8 \<in> A0 \<and> ((bridge_rtc A0 x1 x4 x8) \<and> (bridge_rtc A0 x1 x5 x8)))))))))))"
  by (intro allI impI; rule bridge_rtc_diamond[rotated], assumption, assumption, blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x2 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (((x1 x3) x4) \<longrightarrow> (bridge_rtc A0 x2 x3 x4)))) \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> ((bridge_rtc A0 x1 x4 x5) \<longrightarrow> (bridge_rtc A0 x2 x4 x5))))))))"
  by (intro allI impI; (assumption | rule bridge_rtc.base, assumption | rule bridge_rtc_trans, assumption, assumption | rule bridge_rtc_incl[rotated], assumption, blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (bridge_rtc A0 x1 x2 x2))))"
  by (intro allI impI; (assumption | rule bridge_rtc.base, assumption | rule bridge_rtc_trans, assumption, assumption | rule bridge_rtc_incl[rotated], assumption, blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> ((bridge_rtc A0 x1 x2 x3) \<longrightarrow> ((bridge_rtc A0 x1 x3 x4) \<longrightarrow> (bridge_rtc A0 x1 x2 x4))))))))"
  by (intro allI impI; (assumption | rule bridge_rtc.base, assumption | rule bridge_rtc_trans, assumption, assumption | rule bridge_rtc_incl[rotated], assumption, blast))
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::nat. (((\<forall>x2::bridge_data0. ((x0 x2) \<longrightarrow> (bridge_rel4 x2))) \<and> ((\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((x0 x2) \<longrightarrow> ((bridge_rel2 x2 x3) \<longrightarrow> (x0 x3))))) \<and> (\<forall>x2::bridge_data0. ((bridge_rel1 x2) \<longrightarrow> ((\<forall>x4::bridge_data0. ((bridge_rel2 x2 x4) \<longrightarrow> (x0 x4))) \<longrightarrow> (x0 x2)))))) \<longrightarrow> (x0 (BridgeC0_0 x1)))))"
proof -
  have no: "\<not> bridge_rel2 (BridgeC0_0 n) t" for n t by (rule notI; erule bridge_rel2.cases; simp)
  show ?thesis by (simp; meson no bridge_rel1.intro0)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x1::bridge_data0. ((x0 x1) \<longrightarrow> (bridge_rel4 x1))) \<and> ((\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((x0 x1) \<longrightarrow> ((bridge_rel2 x1 x2) \<longrightarrow> (x0 x2))))) \<and> (\<forall>x1::bridge_data0. ((bridge_rel1 x1) \<longrightarrow> ((\<forall>x3::bridge_data0. ((bridge_rel2 x1 x3) \<longrightarrow> (x0 x3))) \<longrightarrow> (x0 x1)))))) \<longrightarrow> (\<forall>x2::bridge_data0. ((x0 x2) \<longrightarrow> (bridge_rel4 x2)))))"
by (rule allI; rule impI; rule impI; elim conjE; assumption)
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x1::bridge_data0. ((x0 x1) \<longrightarrow> (bridge_rel4 x1))) \<and> ((\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((x0 x1) \<longrightarrow> ((bridge_rel2 x1 x2) \<longrightarrow> (x0 x2))))) \<and> (\<forall>x1::bridge_data0. ((bridge_rel1 x1) \<longrightarrow> ((\<forall>x3::bridge_data0. ((bridge_rel2 x1 x3) \<longrightarrow> (x0 x3))) \<longrightarrow> (x0 x1)))))) \<longrightarrow> (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((x0 x2) \<longrightarrow> ((bridge_rel2 x2 x3) \<longrightarrow> (x0 x3)))))))"
by (rule allI; rule impI; rule impI; elim conjE; assumption)
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x1::bridge_data0. ((x0 x1) \<longrightarrow> (bridge_rel4 x1))) \<and> ((\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((x0 x1) \<longrightarrow> ((bridge_rel2 x1 x2) \<longrightarrow> (x0 x2))))) \<and> (\<forall>x1::bridge_data0. ((bridge_rel1 x1) \<longrightarrow> ((\<forall>x3::bridge_data0. ((bridge_rel2 x1 x3) \<longrightarrow> (x0 x3))) \<longrightarrow> (x0 x1)))))) \<longrightarrow> (\<forall>x2::bridge_data0. ((bridge_rel1 x2) \<longrightarrow> ((\<forall>x4::bridge_data0. ((bridge_rel2 x2 x4) \<longrightarrow> (x0 x4))) \<longrightarrow> (x0 x2))))))"
by (rule allI; rule impI; rule impI; elim conjE; assumption)
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "((\<forall>x0::bridge_data0. ((bridge_rel4 x0) \<longrightarrow> (bridge_rel4 x0))) \<and> ((\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. ((bridge_rel4 x0) \<longrightarrow> ((bridge_rel2 x0 x1) \<longrightarrow> (bridge_rel4 x1))))) \<and> (\<forall>x0::bridge_data0. ((bridge_rel1 x0) \<longrightarrow> ((\<forall>x2::bridge_data0. ((bridge_rel2 x0 x2) \<longrightarrow> (bridge_rel4 x2))) \<longrightarrow> (bridge_rel4 x0))))))"
proof -
  have step: "bridge_rel4 t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> bridge_rel4 u" for t u by (erule bridge_rel4.cases; blast)
  show ?thesis by (intro conjI allI impI; (assumption | rule step, assumption, assumption | rule bridge_rel4.intro0, assumption))
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "(\<forall>x0::bridge_data0. ((bridge_rel4 x0) \<longrightarrow> (bridge_rel4 (BridgeC0_1 x0))))"
by (intro allI impI; erule bridge_rel4.induct; rule bridge_rel4.intro0; intro allI impI; erule bridge_rel2.cases; simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. ((bridge_rel2 x0 x1) \<longrightarrow> (bridge_rel3 x0 x1))))"
proof -
  have refl: "bridge_rel3 t t" for t by (induction t; (assumption | rule bridge_rel3.intros)+)
  show ?thesis by (intro allI impI; erule bridge_rel2.induct; (assumption | rule refl | rule bridge_rel3.intros)+)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. (\<forall>x3::nat. ((bridge_rel2 x0 x1) \<longrightarrow> (bridge_rel2 (bridge_tree_op2 x3 x0 x2) (bridge_tree_op2 x3 x1 x2)))))))"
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
  have beta: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 (bridge_tree_op2 n t v) (bridge_tree_op2 n u v)" for t u n v
    by (induction arbitrary: n v rule: bridge_rel2.induct; auto simp: comp intro: bridge_rel2.intros)
  show ?thesis by (intro allI impI; rule beta; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(\<forall>x0::bridge_data0. ((bridge_rel4 (BridgeC0_1 x0)) \<longrightarrow> (bridge_rel4 x0)))"
proof -
  have aux: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_1 t \<Longrightarrow> bridge_rel4 t" for s t
    by (induction s arbitrary: t rule: bridge_rel4.induct; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro1)
  show ?thesis by (metis aux)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. ((bridge_rel4 (BridgeC0_2 x0 x1)) \<longrightarrow> ((bridge_rel4 x0) \<and> (bridge_rel4 x1)))))"
proof -
  have aux: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel4 t \<and> bridge_rel4 u" for s t u
    by (induction s arbitrary: t u rule: bridge_rel4.induct; rule conjI; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro2 bridge_rel2.intro3)
  show ?thesis by (metis aux)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(\<forall>x0::bridge_data0. ((bridge_rel4 x0) \<longrightarrow> (\<forall>x2::bridge_data0. ((bridge_rel2 x0 x2) \<longrightarrow> (bridge_rel4 x2)))))"
by (intro allI impI; erule bridge_rel4.cases; blast)
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "(\<forall>x0::bridge_data0. ((\<forall>x1::nat. (bridge_rel4 (bridge_tree_op2 (0::nat) x0 (BridgeC0_0 x1)))) \<longrightarrow> (bridge_rel4 x0)))"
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
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel2 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel2 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel2 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op1 d t)" for t d
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel2 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel2 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel2 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve_leaf: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op2 d t (BridgeC0_0 q))" for t d q
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect_leaf)
  have undo: "bridge_tree_op2 (Suc n) (bridge_tree_op1 p (bridge_tree_op2 p t (BridgeC0_0 n))) (BridgeC0_0 p) = t" if "bridge_tree_op0 t \<le> n" for t p n
    using that by (induction t arbitrary: p n; auto split: if_splits; presburger)
  have restore: "(\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))) \<Longrightarrow> bridge_rel4 t" for t
  proof -
    assume h: "\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))"
    have a: "bridge_rel4 (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t))))" by (rule preserve; simp add: h)
    have b: "bridge_rel4 (bridge_tree_op2 (Suc (bridge_tree_op0 t)) (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t)))) (BridgeC0_0 0))" by (rule preserve_leaf[OF a])
    from b show ?thesis by (simp only: undo[OF order_refl])
  qed
  show ?thesis by (intro allI impI; rule restore; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. ((bridge_rel3 x0 x1) \<longrightarrow> ((bridge_rel3 x0 x2) \<longrightarrow> (\<exists>x5::bridge_data0. ((bridge_rel3 x1 x5) \<and> (bridge_rel3 x2 x5))))))))"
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
  have shift: "bridge_rel3 t u \<Longrightarrow> bridge_rel3 (bridge_tree_op1 d t) (bridge_tree_op1 d u)" for t u d
    by (induction arbitrary: d rule: bridge_rel3.induct; auto simp: shift_sub intro: bridge_rel3.intros split: if_splits)
  have subst: "bridge_rel3 t u \<Longrightarrow> bridge_rel3 v w \<Longrightarrow> bridge_rel3 (bridge_tree_op2 n t v) (bridge_tree_op2 n u w)" for t u n v w
    by (induction arbitrary: n v w rule: bridge_rel3.induct; auto simp: comp intro: bridge_rel3.intros shift split: if_splits; (rule bridge_rel3.intro1 | rule bridge_rel3.intro2); metis shift)
  have inv: "bridge_rel3 (BridgeC0_1 a) b \<Longrightarrow> \<exists>u. b = BridgeC0_1 u \<and> bridge_rel3 a u" for a b
    by (erule bridge_rel3.cases; auto)
  have app: "bridge_rel3 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>x y. bridge_rel3 a x \<and> bridge_rel3 b y \<and> z = BridgeC0_2 x y) \<or>
    (\<exists>t x y. a = BridgeC0_1 t \<and> bridge_rel3 t x \<and> bridge_rel3 b y \<and> z = bridge_tree_op2 0 x y)" for a b z
    by (erule bridge_rel3.cases; auto)
  have diamond: "bridge_rel3 t u \<Longrightarrow> bridge_rel3 t v \<Longrightarrow> \<exists>w. bridge_rel3 u w \<and> bridge_rel3 v w" for t u v
  proof (induction t arbitrary: u v)
    case (BridgeC0_0 n)
    have leaf: "bridge_rel3 (BridgeC0_0 n) x \<Longrightarrow> x = BridgeC0_0 n" for x by (erule bridge_rel3.cases; simp)
    then show ?case using BridgeC0_0 by (metis)
  next
    case (BridgeC0_1 t)
    then show ?case by (metis inv bridge_rel3.intro2)
  next
    case (BridgeC0_2 a b)
    have under: "\<And>t x y. a = BridgeC0_1 t \<Longrightarrow> bridge_rel3 t x \<Longrightarrow> bridge_rel3 t y \<Longrightarrow> \<exists>w. bridge_rel3 x w \<and> bridge_rel3 y w"
    proof -
      fix t x y
      assume a: "a = BridgeC0_1 t" and x: "bridge_rel3 t x" and y: "bridge_rel3 t y"
      obtain w where "bridge_rel3 (BridgeC0_1 x) w" "bridge_rel3 (BridgeC0_1 y) w"
        using BridgeC0_2.IH(1)[unfolded a, OF bridge_rel3.intro2[OF x] bridge_rel3.intro2[OF y]] by blast
      then show "\<exists>w. bridge_rel3 x w \<and> bridge_rel3 y w" by (metis inv bridge_data0.inject)
    qed
    have mixed: "\<And>t x y p q. a = BridgeC0_1 t \<Longrightarrow> bridge_rel3 t x \<Longrightarrow> bridge_rel3 b y \<Longrightarrow> bridge_rel3 a p \<Longrightarrow> bridge_rel3 b q \<Longrightarrow>
      \<exists>w. bridge_rel3 (bridge_tree_op2 0 x y) w \<and> bridge_rel3 (BridgeC0_2 p q) w"
    proof -
      fix t x y p q
      assume a: "a = BridgeC0_1 t" and x: "bridge_rel3 t x" and y: "bridge_rel3 b y" and p: "bridge_rel3 a p" and q: "bridge_rel3 b q"
      obtain r where eq: "p = BridgeC0_1 r" and r: "bridge_rel3 t r" using inv[OF p[unfolded a]] by blast
      obtain i where i: "bridge_rel3 x i" "bridge_rel3 r i" using under[OF a x r] by blast
      obtain j where j: "bridge_rel3 y j" "bridge_rel3 q j" using BridgeC0_2.IH(2)[OF y q] by blast
      show "\<exists>w. bridge_rel3 (bridge_tree_op2 0 x y) w \<and> bridge_rel3 (BridgeC0_2 p q) w"
        unfolding eq by (rule exI, rule conjI, rule subst[OF i(1) j(1)], rule bridge_rel3.intro1[OF i(2) j(2)])
    qed
    from app[OF BridgeC0_2.prems(1)] app[OF BridgeC0_2.prems(2)] show ?case
      apply (elim disjE exE conjE)
      subgoal using BridgeC0_2.IH by (blast intro: bridge_rel3.intro3)
      subgoal by (metis mixed)
      subgoal by (metis mixed)
      subgoal using under BridgeC0_2.IH(2) by (blast intro: subst)
      done
  qed
  show ?thesis by (intro allI impI; rule diamond; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "(\<forall>x0::bridge_data0. (bridge_rel3 x0 x0))"
by (rule allI; rule bridge_data0.induct; (assumption | rule bridge_rel3.intros)+)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((bridge_rel3 x0 x1) \<longrightarrow> (bridge_rel3 (bridge_tree_op1 x2 x0) (bridge_tree_op1 x2 x1))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have shift: "bridge_rel3 t u \<Longrightarrow> bridge_rel3 (bridge_tree_op1 d t) (bridge_tree_op1 d u)" for t u d
    by (induction arbitrary: d rule: bridge_rel3.induct; auto simp: shift_sub intro: bridge_rel3.intros split: if_splits)
  show ?thesis by (intro allI impI; rule shift; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. (\<forall>x4::nat. ((bridge_rel3 x0 x1) \<longrightarrow> ((bridge_rel3 x2 x3) \<longrightarrow> (bridge_rel3 (bridge_tree_op2 x4 x0 x2) (bridge_tree_op2 x4 x1 x3)))))))))"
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
  have shift: "bridge_rel3 t u \<Longrightarrow> bridge_rel3 (bridge_tree_op1 d t) (bridge_tree_op1 d u)" for t u d
    by (induction arbitrary: d rule: bridge_rel3.induct; auto simp: shift_sub intro: bridge_rel3.intros split: if_splits)
  have subst: "bridge_rel3 t u \<Longrightarrow> bridge_rel3 v w \<Longrightarrow> bridge_rel3 (bridge_tree_op2 n t v) (bridge_tree_op2 n u w)" for t u n v w
    by (induction arbitrary: n v w rule: bridge_rel3.induct; auto simp: comp intro: bridge_rel3.intros shift split: if_splits; (rule bridge_rel3.intro1 | rule bridge_rel3.intro2); metis shift)
  show ?thesis by (intro allI impI; rule subst; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (((\<forall>x2::bridge_data0. ((x0 x2) \<longrightarrow> (bridge_rel4 x2))) \<and> ((\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((x0 x2) \<longrightarrow> ((bridge_rel2 x2 x3) \<longrightarrow> (x0 x3))))) \<and> (\<forall>x2::bridge_data0. ((bridge_rel1 x2) \<longrightarrow> ((\<forall>x4::bridge_data0. ((bridge_rel2 x2 x4) \<longrightarrow> (x0 x4))) \<longrightarrow> (x0 x2)))))) \<longrightarrow> (((\<forall>x3::bridge_data0. ((x1 x3) \<longrightarrow> (bridge_rel4 x3))) \<and> ((\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x1 x3) \<longrightarrow> ((bridge_rel2 x3 x4) \<longrightarrow> (x1 x4))))) \<and> (\<forall>x3::bridge_data0. ((bridge_rel1 x3) \<longrightarrow> ((\<forall>x5::bridge_data0. ((bridge_rel2 x3 x5) \<longrightarrow> (x1 x5))) \<longrightarrow> (x1 x3)))))) \<longrightarrow> ((\<forall>x4::bridge_data0. ((\<forall>x5::bridge_data0. ((x0 x5) \<longrightarrow> (x1 (BridgeC0_2 x4 x5)))) \<longrightarrow> (bridge_rel4 x4))) \<and> ((\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((\<forall>x6::bridge_data0. ((x0 x6) \<longrightarrow> (x1 (BridgeC0_2 x4 x6)))) \<longrightarrow> ((bridge_rel2 x4 x5) \<longrightarrow> (\<forall>x8::bridge_data0. ((x0 x8) \<longrightarrow> (x1 (BridgeC0_2 x5 x8)))))))) \<and> (\<forall>x4::bridge_data0. ((bridge_rel1 x4) \<longrightarrow> ((\<forall>x6::bridge_data0. ((bridge_rel2 x4 x6) \<longrightarrow> (\<forall>x8::bridge_data0. ((x0 x8) \<longrightarrow> (x1 (BridgeC0_2 x6 x8)))))) \<longrightarrow> (\<forall>x7::bridge_data0. ((x0 x7) \<longrightarrow> (x1 (BridgeC0_2 x4 x7)))))))))))))"
proof -
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel4 t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> bridge_rel1 t \<Longrightarrow> (\<And>u. bridge_rel2 t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (BridgeC0_0 n)" for X n by (rule sat[OF _ bridge_rel1.intro0]; simp add: leaf)
  have left_sn: "bridge_rel4 s \<Longrightarrow> s = BridgeC0_2 t u \<Longrightarrow> bridge_rel4 t" for s t u
    by (induction s arbitrary: t u rule: bridge_rel4.induct; rule bridge_rel4.intro0; blast intro: bridge_rel2.intro2)
  have arrow: "cand (\<lambda>a. \<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b))" if cx: "cand X" and cy: "cand Y" for X Y
  proof -
    have norm: "bridge_rel4 a" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" for a
    proof -
      have y: "Y (BridgeC0_2 a (BridgeC0_0 0))" using h var[OF cx] by blast
      show ?thesis by (rule left_sn[OF sn[OF cy y] refl])
    qed
    have cl: "Y (BridgeC0_2 a' b)" if h: "\<forall>b. X b \<longrightarrow> Y (BridgeC0_2 a b)" and r: "bridge_rel2 a a'" and x: "X b" for a a' b
      by (rule closed[OF cy _ bridge_rel2.intro2[OF r]]; use h x in blast)
    have saturation: "Y (BridgeC0_2 a b)" if v: "bridge_rel1 a" and h: "\<forall>u. bridge_rel2 a u \<longrightarrow> (\<forall>z. X z \<longrightarrow> Y (BridgeC0_2 u z))" and xb: "X b" for a b
    proof -
      have no: "a \<noteq> BridgeC0_1 t" for t using v by (cases rule: bridge_rel1.cases; simp)
      from sn[OF cx xb] xb show ?thesis
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 a b) u"
          from app_inv[OF r] show "Y u"
            using no h intro0 closed[OF cx intro0.prems] by blast
        qed
      qed
    qed
    show ?thesis unfolding cand_def by (intro conjI allI impI; (rule norm, assumption | rule cl, assumption, assumption, assumption | rule saturation, assumption+))
  qed
  show ?thesis by (intro allI impI; rule arrow[unfolded cand_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "(\<forall>x0::(bridge_data0 \<Rightarrow> bool). x0 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x1::(bridge_data0 \<Rightarrow> bool). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x2::bridge_data0. (((\<forall>x3::bridge_data0. ((x0 x3) \<longrightarrow> (bridge_rel4 x3))) \<and> ((\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x0 x3) \<longrightarrow> ((bridge_rel2 x3 x4) \<longrightarrow> (x0 x4))))) \<and> (\<forall>x3::bridge_data0. ((bridge_rel1 x3) \<longrightarrow> ((\<forall>x5::bridge_data0. ((bridge_rel2 x3 x5) \<longrightarrow> (x0 x5))) \<longrightarrow> (x0 x3)))))) \<longrightarrow> (((\<forall>x4::bridge_data0. ((x1 x4) \<longrightarrow> (bridge_rel4 x4))) \<and> ((\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x1 x4) \<longrightarrow> ((bridge_rel2 x4 x5) \<longrightarrow> (x1 x5))))) \<and> (\<forall>x4::bridge_data0. ((bridge_rel1 x4) \<longrightarrow> ((\<forall>x6::bridge_data0. ((bridge_rel2 x4 x6) \<longrightarrow> (x1 x6))) \<longrightarrow> (x1 x4)))))) \<longrightarrow> ((\<forall>x5::bridge_data0. ((x0 x5) \<longrightarrow> (x1 (bridge_tree_op2 (0::nat) x2 x5)))) \<longrightarrow> (\<forall>x6::bridge_data0. ((x0 x6) \<longrightarrow> (x1 (BridgeC0_2 (BridgeC0_1 x2) x6))))))))))"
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
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel2 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel2 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel2 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op1 d t)" for t d
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel2 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel2 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel2 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve_leaf: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op2 d t (BridgeC0_0 q))" for t d q
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect_leaf)
  have undo: "bridge_tree_op2 (Suc n) (bridge_tree_op1 p (bridge_tree_op2 p t (BridgeC0_0 n))) (BridgeC0_0 p) = t" if "bridge_tree_op0 t \<le> n" for t p n
    using that by (induction t arbitrary: p n; auto split: if_splits; presburger)
  have restore: "(\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))) \<Longrightarrow> bridge_rel4 t" for t
  proof -
    assume h: "\<forall>n. bridge_rel4 (bridge_tree_op2 0 t (BridgeC0_0 n))"
    have a: "bridge_rel4 (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t))))" by (rule preserve; simp add: h)
    have b: "bridge_rel4 (bridge_tree_op2 (Suc (bridge_tree_op0 t)) (bridge_tree_op1 0 (bridge_tree_op2 0 t (BridgeC0_0 (bridge_tree_op0 t)))) (BridgeC0_0 0))" by (rule preserve_leaf[OF a])
    from b show ?thesis by (simp only: undo[OF order_refl])
  qed
  have beta: "bridge_rel2 t u \<Longrightarrow> bridge_rel2 (bridge_tree_op2 n t v) (bridge_tree_op2 n u v)" for t u n v
    by (induction arbitrary: n v rule: bridge_rel2.induct; auto simp: comp intro: bridge_rel2.intros)
  define cand where "cand X = ((\<forall>t. X t \<longrightarrow> bridge_rel4 t) \<and>
    (\<forall>t u. X t \<longrightarrow> bridge_rel2 t u \<longrightarrow> X u) \<and>
    (\<forall>t. bridge_rel1 t \<longrightarrow> (\<forall>u. bridge_rel2 t u \<longrightarrow> X u) \<longrightarrow> X t))" for X
  have sn: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel4 t" for X t unfolding cand_def by blast
  have closed: "cand X \<Longrightarrow> X t \<Longrightarrow> bridge_rel2 t u \<Longrightarrow> X u" for X t u unfolding cand_def by blast
  have sat: "cand X \<Longrightarrow> bridge_rel1 t \<Longrightarrow> (\<And>u. bridge_rel2 t u \<Longrightarrow> X u) \<Longrightarrow> X t" for X t unfolding cand_def by blast
  have var: "cand X \<Longrightarrow> X (BridgeC0_0 n)" for X n by (rule sat[OF _ bridge_rel1.intro0]; simp add: leaf)
  have abstraction: "Y (BridgeC0_2 (BridgeC0_1 a) b)" if cx: "cand X" and cy: "cand Y"
    and h: "\<forall>v. X v \<longrightarrow> Y (bridge_tree_op2 0 a v)" and xb: "X b" for X Y a b
  proof -
    have na: "bridge_rel4 a" by (rule restore; intro allI; rule sn[OF cy]; use h var[OF cx] in blast)
    from na h xb show ?thesis
    proof (induction arbitrary: b rule: bridge_rel4.induct)
      case (intro0 a)
      have left: "Y (BridgeC0_2 p b')" if r: "bridge_rel2 (BridgeC0_1 a) p" and x: "X b'" for p b'
      proof -
        obtain a' where s: "bridge_rel2 a a'" and p: "p = BridgeC0_1 a'" using abs_inv[OF r] by blast
        have h': "\<forall>v. X v \<longrightarrow> Y (bridge_tree_op2 0 a' v)"
          by (intro allI impI; rule closed[OF cy _ beta[OF s]]; use intro0.prems(1) in blast)
        show ?thesis unfolding p using intro0 s h' x by blast
      qed
      note body = intro0.prems(1)
      from sn[OF cx intro0.prems(2)] intro0.prems(2) show ?case
      proof (induction rule: bridge_rel4.induct)
        case (intro0 b)
        show ?case
        proof (rule sat[OF cy bridge_rel1.intro1])
          fix u assume r: "bridge_rel2 (BridgeC0_2 (BridgeC0_1 a) b) u"
          from app_inv[OF r] show "Y u"
            apply (elim disjE exE conjE)
            subgoal using body intro0.prems by auto
            subgoal using left intro0.prems by blast
            subgoal using intro0 closed[OF cx intro0.prems] by blast
            done
        qed
      qed
    qed
  qed
  show ?thesis by (intro allI impI; rule abstraction[unfolded cand_def]; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((bridge_rel2 (bridge_tree_op1 x2 x0) x1) \<longrightarrow> (\<exists>x4::bridge_data0. ((bridge_rel2 x0 x4) \<and> (x1 = (bridge_tree_op1 x2 x4))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel2 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel2 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel2 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  show ?thesis by (intro allI impI; rule reflect; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "(\<forall>x0::bridge_data0. ((bridge_rel4 x0) \<longrightarrow> (bridge_rel4 (bridge_tree_op1 (0::nat) x0))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  have shift_sub: "bridge_tree_op1 d (bridge_tree_op2 n t u) = bridge_tree_op2 n (bridge_tree_op1 (Suc d) t) (bridge_tree_op1 d u)" if "n \<le> d" for n d t u
    using that by (induction t arbitrary: n d u; auto simp: comm split: if_splits; presburger)
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted: "bridge_tree_op1 d a = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op1 (Suc d) z" for d a t
    by (cases a; auto split: if_splits)
  have reflect: "bridge_rel2 (bridge_tree_op1 d t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op1 d z" for t d y
  proof (induction t arbitrary: d y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op1 (Suc d) t) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op1 (Suc d) w" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op1 d a = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op1 d b)"
      | (left) x where "bridge_rel2 (bridge_tree_op1 d a) x" "y = BridgeC0_2 x (bridge_tree_op1 d b)"
      | (right) x where "bridge_rel2 (bridge_tree_op1 d b) x" "y = BridgeC0_2 (bridge_tree_op1 d a) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op1 (Suc d) w" using shifted[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) shift_sub)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op1 d w" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op1 d t)" for t d
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect)
  show ?thesis by (intro allI impI; rule preserve; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "(\<forall>x0::bridge_data0. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. ((bridge_rel2 (bridge_tree_op2 x2 x0 (BridgeC0_0 x3)) x1) \<longrightarrow> (\<exists>x5::bridge_data0. ((bridge_rel2 x0 x5) \<and> (x1 = (bridge_tree_op2 x2 x5 (BridgeC0_0 x3))))))))))"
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
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel2 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel2 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel2 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  show ?thesis by (intro allI impI; rule reflect_leaf; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "(\<forall>x0::bridge_data0. (\<forall>x1::nat. (\<forall>x2::nat. ((bridge_rel4 x0) \<longrightarrow> (bridge_rel4 (bridge_tree_op2 x1 x0 (BridgeC0_0 x2)))))))"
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
  have leaf: "\<not> bridge_rel2 (BridgeC0_0 i) y" for i y by (rule notI; erule bridge_rel2.cases; simp)
  have abs_inv: "bridge_rel2 (BridgeC0_1 t) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = BridgeC0_1 z" for t y
    by (erule bridge_rel2.cases; auto)
  have app_inv: "bridge_rel2 (BridgeC0_2 a b) z \<Longrightarrow>
    (\<exists>t. a = BridgeC0_1 t \<and> z = bridge_tree_op2 0 t b) \<or>
    (\<exists>x. bridge_rel2 a x \<and> z = BridgeC0_2 x b) \<or> (\<exists>y. bridge_rel2 b y \<and> z = BridgeC0_2 a y)" for a b z
    by (erule bridge_rel2.cases; auto)
  have shifted_leaf: "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t \<Longrightarrow> \<exists>z. a = BridgeC0_1 z \<and> t = bridge_tree_op2 (Suc d) z (BridgeC0_0 (Suc q))" for d a t q
    by (cases a; auto split: if_splits)
  have reflect_leaf: "bridge_rel2 (bridge_tree_op2 d t (BridgeC0_0 q)) y \<Longrightarrow> \<exists>z. bridge_rel2 t z \<and> y = bridge_tree_op2 d z (BridgeC0_0 q)" for t d q y
  proof (induction t arbitrary: d q y)
    case (BridgeC0_0 n)
    then show ?case by (auto simp: leaf split: if_splits)
  next
    case (BridgeC0_1 t)
    obtain u where u: "bridge_rel2 (bridge_tree_op2 (Suc d) t (BridgeC0_0 (Suc q))) u" "y = BridgeC0_1 u" using abs_inv[OF BridgeC0_1.prems[simplified]] by blast
    obtain w where w: "bridge_rel2 t w" "u = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using BridgeC0_1.IH[OF u(1)] by blast
    show ?case by (rule exI, rule conjI, rule bridge_rel2.intro1[OF w(1)], simp add: u(2) w(2))
  next
    case (BridgeC0_2 a b)
    consider (beta) t where "bridge_tree_op2 d a (BridgeC0_0 q) = BridgeC0_1 t" "y = bridge_tree_op2 0 t (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (left) x where "bridge_rel2 (bridge_tree_op2 d a (BridgeC0_0 q)) x" "y = BridgeC0_2 x (bridge_tree_op2 d b (BridgeC0_0 q))"
      | (right) x where "bridge_rel2 (bridge_tree_op2 d b (BridgeC0_0 q)) x" "y = BridgeC0_2 (bridge_tree_op2 d a (BridgeC0_0 q)) x"
      using app_inv[OF BridgeC0_2.prems[simplified]] by blast
    then show ?case
    proof cases
      case (beta t)
      obtain w where w: "a = BridgeC0_1 w" "t = bridge_tree_op2 (Suc d) w (BridgeC0_0 (Suc q))" using shifted_leaf[OF beta(1)] by blast
      show ?thesis unfolding w(1) by (rule exI, rule conjI, rule bridge_rel2.intro0, simp add: beta(2) w(2) comp)
    next
      case (left x)
      obtain w where w: "bridge_rel2 a w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(1)[OF left(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro2[OF w(1)], simp add: left(2) w(2))
    next
      case (right x)
      obtain w where w: "bridge_rel2 b w" "x = bridge_tree_op2 d w (BridgeC0_0 q)" using BridgeC0_2.IH(2)[OF right(1)] by blast
      show ?thesis by (rule exI, rule conjI, rule bridge_rel2.intro3[OF w(1)], simp add: right(2) w(2))
    qed
  qed
  have preserve_leaf: "bridge_rel4 t \<Longrightarrow> bridge_rel4 (bridge_tree_op2 d t (BridgeC0_0 q))" for t d q
    by (induction rule: bridge_rel4.induct; rule bridge_rel4.intro0; metis reflect_leaf)
  show ?thesis by (intro allI impI; rule preserve_leaf; assumption)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "(\<forall>x0::nat. (bridge_rel4 (BridgeC0_0 x0)))"
by (intro allI; rule bridge_rel4.intro0; intro allI impI; erule bridge_rel2.cases; simp)
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
end
