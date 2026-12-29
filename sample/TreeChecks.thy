theory Replay imports Main "HOL.Rat" begin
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
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1))"
    by (induction x1 arbitrary: x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))"
    by (induction x3 arbitrary: x1 x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op2 (x1 + (1::nat)) (bridge_tree_op1 x2 x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op2 x1 (bridge_tree_op1 (x2 + (1::nat)) x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  fix x3 :: "bridge_data0"
  show "((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)"
    by (induction x2 arbitrary: x1 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x1 \<le> x2) \<longrightarrow> ((bridge_tree_op2 x2 (bridge_tree_op2 x1 x3 x4) x5) = (bridge_tree_op2 x1 (bridge_tree_op2 (x2 + (1::nat)) x3 (bridge_tree_op1 x1 x5)) (bridge_tree_op2 x2 x4 x5))))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
end
