theory Replay imports Main begin
lemma l0: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (x0 \<longrightarrow> (x1 \<longrightarrow> (x2 \<longrightarrow> ((x0 \<and> x1) \<and> (x1 \<and> (x2 \<and> x0)))))))))"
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
lemma l1: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l2: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l3: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
  apply (assumption)
  done
lemma l4: "(\<forall>x0::bool. (x0 \<longrightarrow> x0))"
  apply (rule allI)
  apply (rule impI)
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
lemma l10: "(\<forall>x0::nat. ((Suc x0) \<noteq> (0::nat)))"
  by (auto simp: add.commute mult.commute; presburger?)
lemma l11: "(\<forall>x0::bool. (\<forall>x1::bool. ((x0 \<and> x1) \<longrightarrow> (x1 \<and> x0))))"
  apply (rule allI)
  apply (rule allI)
  apply (rule impI)
  apply (rule conjI)
  apply (erule conjunct2)
  apply (erule conjunct1)
  done
end
