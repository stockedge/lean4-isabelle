theory Survey1837 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
definition bridge_digit_char :: "nat \<Rightarrow> nat" where
  "bridge_digit_char n = (if n < 10 then n + 48 else if n < 16 then n + 87 else 42)"
lemma l0: "(\<forall>x0::nat. (((bridge_digit_char x0) = (48::nat)) \<longleftrightarrow> (x0 = (0::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(\<forall>x0::nat. (((bridge_digit_char x0) = (57::nat)) \<longleftrightarrow> (x0 = (9::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "(\<forall>x0::nat. (((bridge_digit_char x0) = (97::nat)) \<longleftrightarrow> (x0 = (10::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "(\<forall>x0::nat. (((bridge_digit_char x0) = (98::nat)) \<longleftrightarrow> (x0 = (11::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "(\<forall>x0::nat. (((bridge_digit_char x0) = (99::nat)) \<longleftrightarrow> (x0 = (12::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "(\<forall>x0::nat. (((bridge_digit_char x0) = (100::nat)) \<longleftrightarrow> (x0 = (13::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "(\<forall>x0::nat. (((bridge_digit_char x0) = (101::nat)) \<longleftrightarrow> (x0 = (14::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "(\<forall>x0::nat. (((bridge_digit_char x0) = (102::nat)) \<longleftrightarrow> (x0 = (15::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "(\<forall>x0::nat. (((bridge_digit_char x0) = (42::nat)) \<longleftrightarrow> ((16::nat) \<le> x0)))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "(\<forall>x0::nat. (((48::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (0::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "(\<forall>x0::nat. (((49::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (1::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "(\<forall>x0::nat. (((bridge_digit_char x0) = (49::nat)) \<longleftrightarrow> (x0 = (1::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(\<forall>x0::nat. (((50::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (2::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "(\<forall>x0::nat. (((51::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (3::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "(\<forall>x0::nat. (((52::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (4::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(\<forall>x0::nat. (((53::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (5::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(\<forall>x0::nat. (((54::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (6::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "(\<forall>x0::nat. (((55::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (7::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "(\<forall>x0::nat. (((56::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (8::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "(\<forall>x0::nat. (((57::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (9::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "(\<forall>x0::nat. (((97::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (10::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "(\<forall>x0::nat. (((98::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (11::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "(\<forall>x0::nat. (((bridge_digit_char x0) = (50::nat)) \<longleftrightarrow> (x0 = (2::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(\<forall>x0::nat. (((99::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (12::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "(\<forall>x0::nat. (((100::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (13::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "(\<forall>x0::nat. (((101::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (14::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "(\<forall>x0::nat. (((102::nat) = (bridge_digit_char x0)) \<longleftrightarrow> (x0 = (15::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "(\<forall>x0::nat. (((42::nat) = (bridge_digit_char x0)) \<longleftrightarrow> ((16::nat) \<le> x0)))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "(\<forall>x0::nat. (((bridge_digit_char x0) = (33::nat)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "(\<forall>x0::nat. (((bridge_digit_char x0) = (122::nat)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "(\<forall>x0::nat. (((bridge_digit_char x0) = (65::nat)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "(\<forall>x0::nat. (((bridge_digit_char x0) = (32::nat)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "(\<forall>x0::nat. (((bridge_digit_char x0) = (103::nat)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "(\<forall>x0::nat. (((bridge_digit_char x0) = (51::nat)) \<longleftrightarrow> (x0 = (3::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(\<forall>x0::nat. (((33::nat) = (bridge_digit_char x0)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "(\<forall>x0::nat. (((122::nat) = (bridge_digit_char x0)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "(\<forall>x0::nat. (((65::nat) = (bridge_digit_char x0)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(\<forall>x0::nat. (((32::nat) = (bridge_digit_char x0)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(\<forall>x0::nat. (((103::nat) = (bridge_digit_char x0)) = False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "(\<forall>x0::nat. ((x0 = (0::nat)) \<longrightarrow> ((bridge_digit_char x0) = (48::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(\<forall>x0::nat. (((bridge_digit_char x0) = (48::nat)) \<longrightarrow> (x0 = (0::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(\<forall>x0::nat. (((16::nat) \<le> x0) \<longrightarrow> ((bridge_digit_char x0) = (42::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "(\<forall>x0::nat. (((bridge_digit_char x0) = (33::nat)) \<longrightarrow> False))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "(\<forall>x0::nat. ((bridge_digit_char x0) \<noteq> (33::nat)))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "(\<forall>x0::nat. (((bridge_digit_char x0) = (52::nat)) \<longleftrightarrow> (x0 = (4::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(\<forall>x0::nat. (((bridge_digit_char x0) = (53::nat)) \<longleftrightarrow> (x0 = (5::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "(\<forall>x0::nat. (((bridge_digit_char x0) = (54::nat)) \<longleftrightarrow> (x0 = (6::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "(\<forall>x0::nat. (((bridge_digit_char x0) = (55::nat)) \<longleftrightarrow> (x0 = (7::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "(\<forall>x0::nat. (((bridge_digit_char x0) = (56::nat)) \<longleftrightarrow> (x0 = (8::nat))))"
  by (auto simp: bridge_digit_char_def split: if_splits; presburger)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
end
