theory Survey970 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x0 = False) \<longrightarrow> ((x2 False) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l1: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x1 = True) \<longrightarrow> ((x2 True) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l2: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<or> x1) = x2) \<longrightarrow> ((x2 = False) \<longrightarrow> (((x3 x0) = (0::nat)) \<longrightarrow> ((x3 False) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l3: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<or> x1) = x2) \<longrightarrow> ((x2 = False) \<longrightarrow> (((x3 x1) = (0::nat)) \<longrightarrow> ((x3 False) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l4: "(\<forall>x0::bool. (\<forall>x1::(bool \<Rightarrow> nat). (((x1 (\<not> x0)) = (0::nat)) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x1 False) = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l5: "(\<forall>x0::bool. (\<forall>x1::(bool \<Rightarrow> nat). (((x1 (\<not> x0)) = (0::nat)) \<longrightarrow> ((x0 = False) \<longrightarrow> ((x1 True) = (0::nat))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l6: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((\<not> x0) = x1) \<longrightarrow> ((x1 = True) \<longrightarrow> (((x2 x0) = (0::nat)) \<longrightarrow> ((x2 False) = (0::nat))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l7: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((\<not> x0) = x1) \<longrightarrow> ((x1 = False) \<longrightarrow> (((x2 x0) = (0::nat)) \<longrightarrow> ((x2 True) = (0::nat))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l8: "(\<forall>x0::bool. (\<forall>x1::bool. (((\<not> x0) = x1) \<longrightarrow> ((x1 = x0) \<longrightarrow> False))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l9: "(\<forall>x0::nat. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (\<forall>x4::(bool \<Rightarrow> nat). (((x4 (x2 = x3)) = (0::nat)) \<longrightarrow> ((x2 = ([]::nat list)) \<longrightarrow> ((x3 = (x0 # x1)) \<longrightarrow> ((x4 False) = (0::nat))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l10: "(\<forall>x0::nat. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (\<forall>x4::(bool \<Rightarrow> nat). (((x4 (x2 = x3)) = (0::nat)) \<longrightarrow> ((x2 = ([]::nat list)) \<longrightarrow> ((x3 = (x0 # x1)) \<longrightarrow> ((x4 False) = (0::nat))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l11: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x1 = False) \<longrightarrow> ((x2 False) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l12: "(\<forall>x0::bool. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (((x1 = x2) = x0) \<longrightarrow> ((x0 = True) \<longrightarrow> (x1 = x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l13: "(\<forall>x0::bool. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (((x2 = x3) = x0) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x2 = x1) \<longrightarrow> (x3 = x1))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l14: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::nat. (\<forall>x3::nat. ((((x2 = x3), x0) = x1) \<longrightarrow> ((x1 = (True, True)) \<longrightarrow> (x2 = x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l15: "(\<forall>x0::nat. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (\<forall>x3::(nat list). (\<forall>x4::(bool \<Rightarrow> nat). (((x4 (\<not> (x2 = x3))) = (0::nat)) \<longrightarrow> ((x2 = ([]::nat list)) \<longrightarrow> ((x3 = (x0 # x1)) \<longrightarrow> ((x4 True) = (0::nat))))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l16: "(\<forall>x0::bool. (\<forall>x1::(nat list). (\<forall>x2::(nat list). (((\<not> (x1 = x2)) = x0) \<longrightarrow> ((x0 = True) \<longrightarrow> (x1 \<noteq> x2))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l17: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::nat. (\<forall>x3::nat. ((((\<not> (x2 = x3)), x0) = x1) \<longrightarrow> ((x1 = (False, True)) \<longrightarrow> (x2 = x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l18: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::bool. (\<forall>x3::bool. ((((x2 \<noteq> x3), x0) = x1) \<longrightarrow> ((x1 = (False, True)) \<longrightarrow> (x2 = x3)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l19: "(\<forall>x0::bool. (\<forall>x1::(bool \<times> bool). (\<forall>x2::bool. (\<forall>x3::bool. ((((x2 = x3), x0) = x1) \<longrightarrow> ((x1 = (True, True)) \<longrightarrow> ((x2 = True) \<longrightarrow> (True = x3))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l20: "(\<forall>A0::'a0 set. (\<forall>x3::'a0. x3 \<in> A0 \<longrightarrow> (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> ((x3 = x4) \<longrightarrow> (x3 = x4)))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l21: "(\<forall>A0::'a0 set. (\<forall>x3::nat. (\<forall>x4::'a0. x4 \<in> A0 \<longrightarrow> (\<forall>x5::'a0. x5 \<in> A0 \<longrightarrow> ((x3 = (if ((x4 = x5) = True) then (2::nat) else (1::nat))) \<longrightarrow> ((x3 = (if ((x5 = x4) = True) then (1::nat) else (2::nat))) \<longrightarrow> False))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l22: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x2 x1) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l23: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<and> x1)) = (0::nat)) \<longrightarrow> ((x1 = True) \<longrightarrow> ((x2 x0) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l24: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<and> x1) = x2) \<longrightarrow> ((x2 = True) \<longrightarrow> (((x3 x0) = (0::nat)) \<longrightarrow> ((x3 True) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l25: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::bool. (\<forall>x3::(bool \<Rightarrow> nat). (((x0 \<and> x1) = x2) \<longrightarrow> ((x2 = True) \<longrightarrow> (((x3 x1) = (0::nat)) \<longrightarrow> ((x3 True) = (0::nat)))))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l26: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x0 = False) \<longrightarrow> ((x2 x1) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l27: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x1 = False) \<longrightarrow> ((x2 x0) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l28: "(\<forall>x0::bool. (\<forall>x1::bool. (\<forall>x2::(bool \<Rightarrow> nat). (((x2 (x0 \<or> x1)) = (0::nat)) \<longrightarrow> ((x0 = True) \<longrightarrow> ((x2 True) = (0::nat)))))))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
end
