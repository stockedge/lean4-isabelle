theory Replay imports Main begin
lemma l0: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 + x1) = (x1 + x0))))"
  by (auto simp: ac_simps; presburger?)
lemma l1: "(\<forall>x0::nat. ((x0 < (100::nat)) \<longrightarrow> ((x0 + (0::nat)) = x0)))"
  by (auto simp: ac_simps; presburger?)
lemma l2: "(\<forall>x0::nat. x0 < (100::nat) \<longrightarrow> ((x0 + (0::nat)) = x0))"
  by (auto simp: ac_simps; presburger?)
lemma l3: "(\<forall>x0::nat. ((x0 < (150::nat)) \<longrightarrow> ((x0 + (0::nat)) = x0)))"
  by (auto simp: ac_simps; presburger?)
lemma l4: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (x0 \<longrightarrow> (x1 \<longrightarrow> (x2 \<longrightarrow> ((x0 \<and> x1) \<and> (x1 \<and> (x2 \<and> x0)))))))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule impI)
  apply (rule impI)
  apply (rule conjI)
  apply (rule conjI)
  apply (assumption)
  apply (assumption)
  apply (rule conjI)
  apply (assumption)
  apply (rule conjI)
  apply (assumption)
  apply (assumption)
  done
lemma l5: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l6: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l7: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l8: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l9: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l10: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l11: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l12: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l13: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l14: "(\<forall>x0::nat. (\<forall>x1::nat. ((x0 < x1) \<longrightarrow> (x0 \<le> x1))))"
  by (auto simp: ac_simps; presburger?)
lemma l15: "(\<forall>x0::nat. (\<forall>x1::nat. (((x0 * x1) - (0::nat)) = (x1 * x0))))"
  by (auto simp: ac_simps; presburger?)
lemma l16: "(\<forall>x0::nat. ((max x0 x0) = x0))"
  by (auto simp: ac_simps; presburger?)
lemma l17: "(\<forall>x0::nat. ((Suc x0) \<noteq> (0::nat)))"
  by (auto simp: ac_simps; presburger?)
lemma l18: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<and> x1) \<longrightarrow> (x1 \<and> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule conjI)
  apply (erule conjunct2)
  apply (erule conjunct1)
  done
end
