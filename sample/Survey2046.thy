theory Survey2046 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. (((keys5 \<inter> (keys4 \<union> keys3)) = {}) = (((keys5 \<inter> keys4) = {}) \<and> ((keys5 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. (((keys5 \<inter> (keys4 \<union> keys3)) = {}) = (((keys5 \<inter> keys4) = {}) \<and> ((keys5 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. (((keys5 \<inter> (keys4 \<union> keys3)) = {}) = (((keys5 \<inter> keys4) = {}) \<and> ((keys5 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. (((keys5 \<inter> (keys4 \<union> keys3)) = {}) = (((keys5 \<inter> keys4) = {}) \<and> ((keys5 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. (((keys5 \<inter> (keys4 \<union> keys3)) = {}) = (((keys5 \<inter> keys4) = {}) \<and> ((keys5 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. (((keys5 \<inter> (keys4 \<union> keys3)) = {}) = (((keys5 \<inter> keys4) = {}) \<and> ((keys5 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>keys3::'key set. (\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys3 \<union> keys2) \<inter> (keys1 \<union> keys0)) = {}) = ((((keys3 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys1) = {})) \<and> (((keys3 \<inter> keys0) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>keys3::'key set. (\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys3 \<union> keys2) \<inter> (keys1 \<union> keys0)) = {}) = ((((keys3 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys1) = {})) \<and> (((keys3 \<inter> keys0) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. (((keys5 \<inter> (keys4 \<union> keys3)) = {}) = (((keys5 \<inter> keys4) = {}) \<and> ((keys5 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(\<forall>keys5::'key set. (\<forall>keys4::'key set. (\<forall>keys3::'key set. ((((keys5 \<union> keys4) \<inter> keys3) = {}) = (((keys5 \<inter> keys3) = {}) \<and> ((keys4 \<inter> keys3) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. (((keys2 \<inter> (keys1 \<union> keys0)) = {}) = (((keys2 \<inter> keys1) = {}) \<and> ((keys2 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "(\<forall>keys2::'key set. (\<forall>keys1::'key set. (\<forall>keys0::'key set. ((((keys2 \<union> keys1) \<inter> keys0) = {}) = (((keys2 \<inter> keys0) = {}) \<and> ((keys1 \<inter> keys0) = {}))))))"
  by blast
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
end
