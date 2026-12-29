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
fun bridge_tree_op3 :: "nat \<Rightarrow> bridge_data0 \<Rightarrow> (bridge_data0 list) \<Rightarrow> bridge_data0" where
  "(bridge_tree_op3 v1 (BridgeC0_0 v3) v2) = (if (v1 \<le> v3) then (if (v3 - v1) < length v2 then v2 ! (v3 - v1) else (BridgeC0_0 (v3 - (length v2)))) else (BridgeC0_0 v3))"
| "(bridge_tree_op3 v1 (BridgeC0_1 v3) v2) = (BridgeC0_1 (bridge_tree_op3 (v1 + (1::nat)) v3 (map (bridge_tree_op1 (0::nat)) v2)))"
| "(bridge_tree_op3 v1 (BridgeC0_2 v3 v4) v2) = (BridgeC0_2 (bridge_tree_op3 v1 v3 v2) (bridge_tree_op3 v1 v4 v2))"
lemma l0: "(\<forall>x0::nat. (\<forall>x1::(nat \<Rightarrow> (bridge_data0 \<Rightarrow> bool)). x1 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::(bridge_data0 \<Rightarrow> bool). x2 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> (\<forall>x3::(bridge_data0 \<Rightarrow> bool). x3 \<in> ({f. (\<forall>z. if z \<in> UNIV then f z \<in> UNIV else f z = undefined)}) \<longrightarrow> ((\<lambda>x4::nat. (if x4 < (x0 + (1::nat)) then (if x4 < (0::nat) then (x1 x4) else if x4 = (0::nat) then x3 else (x1 (x4 - (1::nat)))) else if x4 = (x0 + (1::nat)) then x2 else (if (x4 - (1::nat)) < (0::nat) then (x1 (x4 - (1::nat))) else if (x4 - (1::nat)) = (0::nat) then x3 else (x1 ((x4 - (1::nat)) - (1::nat)))))) = (\<lambda>x4::nat. (if x4 < (0::nat) then (if x4 < x0 then (x1 x4) else if x4 = x0 then x2 else (x1 (x4 - (1::nat)))) else if x4 = (0::nat) then x3 else (if (x4 - (1::nat)) < x0 then (x1 (x4 - (1::nat))) else if (x4 - (1::nat)) = x0 then x2 else (x1 ((x4 - (1::nat)) - (1::nat)))))))))))"
  by (auto simp: fun_eq_iff split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 (x2 + (1::nat)) (bridge_tree_op1 x3 (bridge_tree_op2 x3 x1 (BridgeC0_0 x2))) (BridgeC0_0 x3)) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). ((map (bridge_tree_op1 x1) (x2 # x3)) = ((bridge_tree_op1 x1 x2) # (map (bridge_tree_op1 x1) x3)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::(bridge_data0 list). (\<forall>x3::nat. (\<forall>x4::bridge_data0. ((if x3 < length (map (bridge_tree_op1 x1) x2) then (map (bridge_tree_op1 x1) x2) ! x3 else (bridge_tree_op1 x1 x4)) = (bridge_tree_op1 x1 (if x3 < length x2 then x2 ! x3 else x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::(bridge_data0 list). ((length (map (bridge_tree_op1 x1) x2)) = (length x2)))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>A0::'a0 set. (\<forall>x1::nat. ((map (bridge_tree_op1 x1) ([]::bridge_data0 list)) = ([]::bridge_data0 list))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 \<le> x1) \<longrightarrow> ((map (bridge_tree_op1 x2) (map (bridge_tree_op1 x1) x3)) = (map (bridge_tree_op1 (x1 + (1::nat))) (map (bridge_tree_op1 x2) x3))))))))"
proof -
  have comm: "d \<le> n \<Longrightarrow> bridge_tree_op1 d (bridge_tree_op1 n t) = bridge_tree_op1 (Suc n) (bridge_tree_op1 d t)" for d n t
    by (induction t arbitrary: n d; auto split: if_splits; presburger)
  show ?thesis by (auto simp: comm)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op1 x2 x1) = x1))"
    by (induction x1 arbitrary: x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op1 x2 (bridge_tree_op1 x1 x3)) = (bridge_tree_op1 (x1 + (1::nat)) (bridge_tree_op1 x2 x3))))"
    by (induction x3 arbitrary: x1 x2; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<le> x1) \<longrightarrow> ((bridge_tree_op2 (x1 + (1::nat)) (bridge_tree_op1 x2 x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op2 x1 (bridge_tree_op1 (x2 + (1::nat)) x3) (bridge_tree_op1 x2 x4)) = (bridge_tree_op1 x2 (bridge_tree_op2 x1 x3 x4)))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. ((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  fix x3 :: "bridge_data0"
  show "((bridge_tree_op2 x1 (bridge_tree_op1 x1 x2) x3) = x2)"
    by (induction x2 arbitrary: x1 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). ((bridge_tree_op3 x1 (BridgeC0_1 x2) x3) = (BridgeC0_1 (bridge_tree_op3 (x1 + (1::nat)) x2 (map (bridge_tree_op1 (0::nat)) x3))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::(bridge_data0 list). (\<forall>x4::bridge_data0. ((bridge_tree_op3 x1 x2 (x4 # x3)) = (bridge_tree_op2 x1 (bridge_tree_op3 (x1 + (1::nat)) x2 (map (bridge_tree_op1 x1) x3)) x4)))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 \<ge> x1) \<longrightarrow> ((bridge_tree_op3 x1 (BridgeC0_0 x2) x3) = (if (x2 - x1) < length x3 then x3 ! (x2 - x1) else (BridgeC0_0 (x2 - (length x3))))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::(bridge_data0 list). ((x2 < x1) \<longrightarrow> ((bridge_tree_op3 x1 (BridgeC0_0 x2) x3) = (BridgeC0_0 x2)))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. ((bridge_tree_op3 x1 x2 ([]::bridge_data0 list)) = x2))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "nat"
  fix x2 :: "bridge_data0"
  show "((bridge_tree_op3 x1 x2 ([]::bridge_data0 list)) = x2)"
    by (induction x2 arbitrary: x1; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::bridge_data0. (\<forall>x3::bridge_data0. (\<forall>x4::(bridge_data0 list). ((bridge_tree_op3 x1 (BridgeC0_2 x2 x3) x4) = (BridgeC0_2 (bridge_tree_op3 x1 x2 x4) (bridge_tree_op3 x1 x3 x4))))))))"
  by auto
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>A0::'a0 set. (\<forall>x1::bridge_data0. (\<forall>x2::nat. (\<forall>x3::bridge_data0. ((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))))))"
proof (intro allI)
  fix A0 :: "'a0 set"
  fix x1 :: "bridge_data0"
  fix x2 :: "nat"
  fix x3 :: "bridge_data0"
  show "((x2 \<ge> (bridge_tree_op0 x1)) \<longrightarrow> ((bridge_tree_op2 x2 x1 x3) = x1))"
    by (induction x1 arbitrary: x2 x3; auto split: if_splits; presburger)
qed
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>A0::'a0 set. (\<forall>x1::nat. (\<forall>x2::nat. (\<forall>x3::bridge_data0. (\<forall>x4::bridge_data0. (\<forall>x5::bridge_data0. ((x1 \<le> x2) \<longrightarrow> ((bridge_tree_op2 x2 (bridge_tree_op2 x1 x3 x4) x5) = (bridge_tree_op2 x1 (bridge_tree_op2 (x2 + (1::nat)) x3 (bridge_tree_op1 x1 x5)) (bridge_tree_op2 x2 x4 x5))))))))))"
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
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
end
