theory Survey940 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
definition bridge_assoc where
  "bridge_assoc A f = (\<forall>x\<in>A. \<forall>y\<in>A. \<forall>z\<in>A. f (f x y) z = f x (f y z))"
definition bridge_comm where
  "bridge_comm A f = (\<forall>x\<in>A. \<forall>y\<in>A. f x y = f y x)"
definition bridge_idem where
  "bridge_idem A f = (\<forall>x\<in>A. f x x = x)"
definition bridge_unit where
  "bridge_unit A f e = (\<forall>x\<in>A. f e x = x \<and> f x e = x)"
lemma bridge_swap:
  "bridge_assoc A f \<Longrightarrow> bridge_comm A f \<Longrightarrow>
   \<forall>x\<in>A. \<forall>y\<in>A. \<forall>z\<in>A. f x (f y z) = f y (f x z)"
  unfolding bridge_assoc_def bridge_comm_def by metis
lemma bridge_contract:
  "bridge_assoc A f \<Longrightarrow> bridge_idem A f \<Longrightarrow>
   \<forall>x\<in>A. \<forall>y\<in>A. f x (f x y) = f x y"
  unfolding bridge_assoc_def bridge_idem_def by metis
lemmas bridge_laws = bridge_assoc_def bridge_comm_def bridge_idem_def bridge_unit_def
lemma bridge_closed:
  "f \<in> {g. \<forall>x. if x \<in> A then g x \<in> {h. \<forall>y. if y \<in> A then h y \<in> A else h y = undefined} else g x = undefined} \<Longrightarrow> \<forall>x\<in>A. \<forall>y\<in>A. f x y \<in> A" by (auto split: if_splits)
lemma bridge_extend:
  assumes "bridge_assoc A f" "f a (f b c) = d" "a \<in> A" "b \<in> A" "c \<in> A" "\<forall>x\<in>A. \<forall>y\<in>A. f x y \<in> A"
  shows "\<forall>z\<in>A. f a (f b (f c z)) = f d z"
  using assms unfolding bridge_assoc_def by metis
lemma bridge_expand:
  assumes "bridge_assoc A f" "d = f a b" "a \<in> A" "b \<in> A"
  shows "\<forall>z\<in>A. f a (f b z) = f d z"
  using assms unfolding bridge_assoc_def by metis
lemma bridge_overlap:
  assumes "bridge_assoc A f" "f a (f b c) = d" "f b (f c e) = g"
    "a \<in> A" "b \<in> A" "c \<in> A" "e \<in> A" "\<forall>x\<in>A. \<forall>y\<in>A. f x y \<in> A"
  shows "f d e = f a g"
  using bridge_extend[OF assms(1,2,4,5,6,8)] assms(3,7) by auto
lemma bridge_shift:
  assumes "f a b = f c d" "bridge_assoc A f" "a \<in> A" "b \<in> A" "c \<in> A" "d \<in> A"
  shows "f a b = f c d \<and> (\<forall>z\<in>A. f a (f b z) = f c (f d z))"
  using assms unfolding bridge_assoc_def by metis
lemma bridge_squares: "f a a = f b b \<Longrightarrow> f b b = f a a" by simp
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (((x1 x3) ((x1 x4) x5)) = ((x1 ((x1 x3) x4)) x5))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_comm A0 x1) \<longrightarrow> ((bridge_idem A0 x1) \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> (\<forall>x7::'a0. x7 \<in> A0 \<longrightarrow> (((x1 ((x1 x5) x5)) ((x1 x6) x7)) = ((x1 ((x1 ((x1 x6) x5)) ((x1 x6) x6))) x7))))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_comm A0 x1) \<longrightarrow> ((bridge_idem A0 x1) \<longrightarrow> ((bridge_unit A0 x1 x2) \<longrightarrow> (\<forall>x7::'a0. x7 \<in> A0 \<longrightarrow> (\<forall>x8::'a0. x8 \<in> A0 \<longrightarrow> (\<forall>x9::'a0. x9 \<in> A0 \<longrightarrow> (((x1 ((x1 x7) x7)) ((x1 x8) x9)) = ((x1 ((x1 ((x1 x8) x7)) ((x1 ((x1 x2) x8)) x8))) x9))))))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 list). x1 \<in> (lists A0) \<longrightarrow> (\<forall>x2::('a0 list). x2 \<in> (lists A0) \<longrightarrow> (\<forall>x3::('a0 list). x3 \<in> (lists A0) \<longrightarrow> ((x1 @ (x2 @ x3)) = (((x1 @ ([]::'a0 list)) @ x2) @ (x3 @ ([]::'a0 list))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. ((max x0 (max x1 x2)) = (max (max x1 (0::nat)) (max x0 x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (\<forall>x1::nat. (\<forall>x2::nat. (((max x0 (max x1 x2)) = (max (max x1 (0::nat)) (max x0 x2))) \<and> ((min x0 x1) = (min x1 x0))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (((x1 x3) ((x1 x4) x5)) = ((x1 ((x1 x3) x4)) x5))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_unit A0 x1 x2) \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> (\<forall>x7::'a0. x7 \<in> A0 \<longrightarrow> (((x1 x5) ((x1 x6) x7)) = ((x1 ((x1 x5) x6)) ((x1 x7) x2)))))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_comm A0 x1) \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> (((x1 x6) ((x1 x5) x4)) = ((x1 ((x1 x5) x4)) x6)))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_comm A0 x1) \<longrightarrow> ((bridge_unit A0 x1 x2) \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> (\<forall>x7::'a0. x7 \<in> A0 \<longrightarrow> (\<forall>x8::'a0. x8 \<in> A0 \<longrightarrow> (((x1 x6) ((x1 x7) x8)) = ((x1 ((x1 x7) x6)) x8)))))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_comm A0 x1) \<longrightarrow> ((bridge_unit A0 x1 x2) \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> (\<forall>x7::'a0. x7 \<in> A0 \<longrightarrow> (\<forall>x8::'a0. x8 \<in> A0 \<longrightarrow> (((x1 x6) ((x1 x7) ((x1 x2) x8))) = ((x1 ((x1 x7) x6)) ((x1 x2) x8))))))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_idem A0 x1) \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> (((x1 ((x1 x4) x4)) ((x1 x5) x6)) = ((x1 ((x1 x4) ((x1 x5) x5))) x6)))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_comm A0 x1) \<longrightarrow> ((bridge_idem A0 x1) \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> (\<forall>x6::'a0. x6 \<in> A0 \<longrightarrow> (\<forall>x7::'a0. x7 \<in> A0 \<longrightarrow> (((x1 ((x1 x5) x5)) ((x1 x6) x7)) = ((x1 ((x1 ((x1 x6) x5)) ((x1 x6) x6))) x7))))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>A0::'a0 set. (\<forall>x1::('a0 \<Rightarrow> ('a0 \<Rightarrow> 'a0)). x1 \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> ({f. (\<forall>z. if z \<in> A0 then f z \<in> A0 else f z = undefined)}) else f z = undefined)}) \<longrightarrow> (\<forall>x2::'a0. x2 \<in> A0 \<longrightarrow> ((bridge_assoc A0 x1) \<longrightarrow> ((bridge_comm A0 x1) \<longrightarrow> ((bridge_idem A0 x1) \<longrightarrow> ((bridge_unit A0 x1 x2) \<longrightarrow> (\<forall>x7::'a0. x7 \<in> A0 \<longrightarrow> (\<forall>x8::'a0. x8 \<in> A0 \<longrightarrow> (\<forall>x9::'a0. x9 \<in> A0 \<longrightarrow> (((x1 ((x1 x7) x7)) ((x1 x8) x9)) = ((x1 ((x1 ((x1 x8) x7)) ((x1 ((x1 x2) x8)) x8))) x9))))))))))))"
  by ((intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?; hypsubst; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_extend, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_overlap, assumption, assumption, assumption, assumption, assumption, assumption, assumption)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; drule bridge_squares; simp; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (drule bridge_shift, assumption, assumption, assumption, assumption, assumption)+
       ; (frule bridge_swap, assumption); simp add: bridge_laws; fail)
    | (intro allI impI; (drule bridge_closed)?; (simp only: bridge_unit_def)?
       ; (frule bridge_expand, assumption, assumption, assumption); drule sym; (simp only:)?
       ; (frule bridge_swap, assumption)?
       ; (frule bridge_contract, assumption)?; simp add: bridge_laws; fail))
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
end
