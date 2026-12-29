theory Survey2009 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((int (1::nat)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((int (1::nat)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((int (1::nat)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((int (1::nat)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((int (1::nat)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "((int (1::nat)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "((int (1::nat)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((((1::int) - (0::int)) mod ((999999999::int) - (0::int) + 1) + (0::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((((1::int) - (0::int)) mod ((999::int) - (0::int) + 1) + (0::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "((((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "((((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "((((1::int) - (0::int)) mod ((23::int) - (0::int) + 1) + (0::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "((((1::int) - (1::int)) mod ((31::int) - (1::int) + 1) + (1::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "((((1::int) - (1::int)) mod ((53::int) - (1::int) + 1) + (1::int)) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "((nat (((1::int) - (0::int)) mod ((999999999::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "((nat (((1::int) - (0::int)) mod ((999::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "((nat (((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "((nat (((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "((nat (((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "((nat (((1::int) - (0::int)) mod ((23::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "((nat (((1::int) - (1::int)) mod ((31::int) - (1::int) + 1) + (1::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "((nat (((1::int) - (1::int)) mod ((53::int) - (1::int) + 1) + (1::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "((nat (((1::int) - (0::int)) mod ((999999999::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "((nat (((1::int) - (0::int)) mod ((999::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "((nat (((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "((nat (((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "((nat (((1::int) - (0::int)) mod ((59::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "((nat (((1::int) - (0::int)) mod ((23::int) - (0::int) + 1) + (0::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "((nat (((1::int) - (1::int)) mod ((31::int) - (1::int) + 1) + (1::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "((nat (((1::int) - (1::int)) mod ((53::int) - (1::int) + 1) + (1::int))) = (1::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "((1::int) = (1::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "((((1::int) * 1) + ((1::int) * 1)) = (2::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "((((1::int) * 1) - ((1::int) * 1)) = (0::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "((((1::int) * 24) + ((1::int) * 1)) = (25::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "((((1::int) * 24) - ((1::int) * 1)) = (23::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "((((1::int) * 86400000) + ((1::int) * 1)) = (86400001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "((((1::int) * 86400000) - ((1::int) * 1)) = (86399999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "((((1::int) * 1440) + ((1::int) * 1)) = (1441::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "((((1::int) * 1440) - ((1::int) * 1)) = (1439::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "((((1::int) * 86400000000000) + ((1::int) * 1)) = (86400000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "((((1::int) * 86400000000000) - ((1::int) * 1)) = (86399999999999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "((((1::int) * 86400) + ((1::int) * 1)) = (86401::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "((((1::int) * 86400) - ((1::int) * 1)) = (86399::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "((((1::int) * 1) + ((1::int) * 7)) = (8::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "((((1::int) * 1) - ((1::int) * 7)) = (- (6::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "((((1::int) * 1) + ((1::int) * 24)) = (25::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "((((1::int) * 1) - ((1::int) * 24)) = (- (23::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "((((1::int) * 1) + ((1::int) * 1)) = (2::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "((((1::int) * 1) - ((1::int) * 1)) = (0::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "((((1::int) * 3600000) + ((1::int) * 1)) = (3600001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "((((1::int) * 3600000) - ((1::int) * 1)) = (3599999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "((((1::int) * 60) + ((1::int) * 1)) = (61::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "((((1::int) * 60) - ((1::int) * 1)) = (59::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "((((1::int) * 3600000000000) + ((1::int) * 1)) = (3600000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "((((1::int) * 3600000000000) - ((1::int) * 1)) = (3599999999999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "((((1::int) * 3600) + ((1::int) * 1)) = (3601::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "((((1::int) * 3600) - ((1::int) * 1)) = (3599::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "((((1::int) * 1) + ((1::int) * 168)) = (169::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "((((1::int) * 1) - ((1::int) * 168)) = (- (167::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "((((1::int) * 1) + ((1::int) * 86400000)) = (86400001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "((((1::int) * 1) - ((1::int) * 86400000)) = (- (86399999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "((((1::int) * 1) + ((1::int) * 3600000)) = (3600001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "((((1::int) * 1) - ((1::int) * 3600000)) = (- (3599999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "((((1::int) * 1) + ((1::int) * 1)) = (2::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "((((1::int) * 1) - ((1::int) * 1)) = (0::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "((((1::int) * 1) + ((1::int) * 60000)) = (60001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
lemma l80: "((((1::int) * 1) - ((1::int) * 60000)) = (- (59999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l80}) then () else error "oracle dependency: l80"\<close>
lemma l81: "((((1::int) * 1000000) + ((1::int) * 1)) = (1000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l81}) then () else error "oracle dependency: l81"\<close>
lemma l82: "((((1::int) * 1000000) - ((1::int) * 1)) = (999999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l82}) then () else error "oracle dependency: l82"\<close>
lemma l83: "((((1::int) * 1) + ((1::int) * 1000)) = (1001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l83}) then () else error "oracle dependency: l83"\<close>
lemma l84: "((((1::int) * 1) - ((1::int) * 1000)) = (- (999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l84}) then () else error "oracle dependency: l84"\<close>
lemma l85: "((((1::int) * 1) + ((1::int) * 604800000)) = (604800001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l85}) then () else error "oracle dependency: l85"\<close>
lemma l86: "((((1::int) * 1) - ((1::int) * 604800000)) = (- (604799999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l86}) then () else error "oracle dependency: l86"\<close>
lemma l87: "((((1::int) * 1) + ((1::int) * 1440)) = (1441::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l87}) then () else error "oracle dependency: l87"\<close>
lemma l88: "((((1::int) * 1) - ((1::int) * 1440)) = (- (1439::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l88}) then () else error "oracle dependency: l88"\<close>
lemma l89: "((((1::int) * 1) + ((1::int) * 60)) = (61::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l89}) then () else error "oracle dependency: l89"\<close>
lemma l90: "((((1::int) * 1) - ((1::int) * 60)) = (- (59::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l90}) then () else error "oracle dependency: l90"\<close>
lemma l91: "((((1::int) * 60000) + ((1::int) * 1)) = (60001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l91}) then () else error "oracle dependency: l91"\<close>
lemma l92: "((((1::int) * 60000) - ((1::int) * 1)) = (59999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l92}) then () else error "oracle dependency: l92"\<close>
lemma l93: "((((1::int) * 1) + ((1::int) * 1)) = (2::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l93}) then () else error "oracle dependency: l93"\<close>
lemma l94: "((((1::int) * 1) - ((1::int) * 1)) = (0::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l94}) then () else error "oracle dependency: l94"\<close>
lemma l95: "((((1::int) * 60000000000) + ((1::int) * 1)) = (60000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l95}) then () else error "oracle dependency: l95"\<close>
lemma l96: "((((1::int) * 60000000000) - ((1::int) * 1)) = (59999999999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l96}) then () else error "oracle dependency: l96"\<close>
lemma l97: "((((1::int) * 60) + ((1::int) * 1)) = (61::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l97}) then () else error "oracle dependency: l97"\<close>
lemma l98: "((((1::int) * 60) - ((1::int) * 1)) = (59::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l98}) then () else error "oracle dependency: l98"\<close>
lemma l99: "((((1::int) * 1) + ((1::int) * 10080)) = (10081::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l99}) then () else error "oracle dependency: l99"\<close>
lemma l100: "((((1::int) * 1) - ((1::int) * 10080)) = (- (10079::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l100}) then () else error "oracle dependency: l100"\<close>
lemma l101: "((((1::int) * 1) + ((1::int) * 86400000000000)) = (86400000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l101}) then () else error "oracle dependency: l101"\<close>
lemma l102: "((((1::int) * 1) - ((1::int) * 86400000000000)) = (- (86399999999999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l102}) then () else error "oracle dependency: l102"\<close>
lemma l103: "((((1::int) * 1) + ((1::int) * 3600000000000)) = (3600000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l103}) then () else error "oracle dependency: l103"\<close>
lemma l104: "((((1::int) * 1) - ((1::int) * 3600000000000)) = (- (3599999999999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l104}) then () else error "oracle dependency: l104"\<close>
lemma l105: "((((1::int) * 1) + ((1::int) * 1000000)) = (1000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l105}) then () else error "oracle dependency: l105"\<close>
lemma l106: "((((1::int) * 1) - ((1::int) * 1000000)) = (- (999999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l106}) then () else error "oracle dependency: l106"\<close>
lemma l107: "((((1::int) * 1) + ((1::int) * 60000000000)) = (60000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l107}) then () else error "oracle dependency: l107"\<close>
lemma l108: "((((1::int) * 1) - ((1::int) * 60000000000)) = (- (59999999999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l108}) then () else error "oracle dependency: l108"\<close>
lemma l109: "((((1::int) * 1) + ((1::int) * 1)) = (2::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l109}) then () else error "oracle dependency: l109"\<close>
lemma l110: "((((1::int) * 1) - ((1::int) * 1)) = (0::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l110}) then () else error "oracle dependency: l110"\<close>
lemma l111: "((((1::int) * 1) + ((1::int) * 1000000000)) = (1000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l111}) then () else error "oracle dependency: l111"\<close>
lemma l112: "((((1::int) * 1) - ((1::int) * 1000000000)) = (- (999999999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l112}) then () else error "oracle dependency: l112"\<close>
lemma l113: "((((1::int) * 1) + ((1::int) * 604800000000000)) = (604800000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l113}) then () else error "oracle dependency: l113"\<close>
lemma l114: "((((1::int) * 1) - ((1::int) * 604800000000000)) = (- (604799999999999::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l114}) then () else error "oracle dependency: l114"\<close>
lemma l115: "((((1::int) * 1) + ((1::int) * 86400)) = (86401::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l115}) then () else error "oracle dependency: l115"\<close>
lemma l116: "((((1::int) * 1) - ((1::int) * 86400)) = (- (86399::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l116}) then () else error "oracle dependency: l116"\<close>
lemma l117: "((((1::int) * 1) + ((1::int) * 3600)) = (3601::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l117}) then () else error "oracle dependency: l117"\<close>
lemma l118: "((((1::int) * 1) - ((1::int) * 3600)) = (- (3599::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l118}) then () else error "oracle dependency: l118"\<close>
lemma l119: "((((1::int) * 1000) + ((1::int) * 1)) = (1001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l119}) then () else error "oracle dependency: l119"\<close>
lemma l120: "((((1::int) * 1000) - ((1::int) * 1)) = (999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l120}) then () else error "oracle dependency: l120"\<close>
lemma l121: "((((1::int) * 1) + ((1::int) * 60)) = (61::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l121}) then () else error "oracle dependency: l121"\<close>
lemma l122: "((((1::int) * 1) - ((1::int) * 60)) = (- (59::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l122}) then () else error "oracle dependency: l122"\<close>
lemma l123: "((((1::int) * 1000000000) + ((1::int) * 1)) = (1000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l123}) then () else error "oracle dependency: l123"\<close>
lemma l124: "((((1::int) * 1000000000) - ((1::int) * 1)) = (999999999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l124}) then () else error "oracle dependency: l124"\<close>
lemma l125: "((((1::int) * 1) + ((1::int) * 1)) = (2::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l125}) then () else error "oracle dependency: l125"\<close>
lemma l126: "((((1::int) * 1) - ((1::int) * 1)) = (0::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l126}) then () else error "oracle dependency: l126"\<close>
lemma l127: "((((1::int) * 1) + ((1::int) * 604800)) = (604801::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l127}) then () else error "oracle dependency: l127"\<close>
lemma l128: "((((1::int) * 1) - ((1::int) * 604800)) = (- (604799::int)))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l128}) then () else error "oracle dependency: l128"\<close>
lemma l129: "((((1::int) * 7) + ((1::int) * 1)) = (8::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l129}) then () else error "oracle dependency: l129"\<close>
lemma l130: "((((1::int) * 7) - ((1::int) * 1)) = (6::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l130}) then () else error "oracle dependency: l130"\<close>
lemma l131: "((((1::int) * 168) + ((1::int) * 1)) = (169::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l131}) then () else error "oracle dependency: l131"\<close>
lemma l132: "((((1::int) * 168) - ((1::int) * 1)) = (167::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l132}) then () else error "oracle dependency: l132"\<close>
lemma l133: "((((1::int) * 604800000) + ((1::int) * 1)) = (604800001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l133}) then () else error "oracle dependency: l133"\<close>
lemma l134: "((((1::int) * 604800000) - ((1::int) * 1)) = (604799999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l134}) then () else error "oracle dependency: l134"\<close>
lemma l135: "((((1::int) * 10080) + ((1::int) * 1)) = (10081::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l135}) then () else error "oracle dependency: l135"\<close>
lemma l136: "((((1::int) * 10080) - ((1::int) * 1)) = (10079::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l136}) then () else error "oracle dependency: l136"\<close>
lemma l137: "((((1::int) * 604800000000000) + ((1::int) * 1)) = (604800000000001::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l137}) then () else error "oracle dependency: l137"\<close>
lemma l138: "((((1::int) * 604800000000000) - ((1::int) * 1)) = (604799999999999::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l138}) then () else error "oracle dependency: l138"\<close>
lemma l139: "((((1::int) * 604800) + ((1::int) * 1)) = (604801::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l139}) then () else error "oracle dependency: l139"\<close>
lemma l140: "((((1::int) * 604800) - ((1::int) * 1)) = (604799::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l140}) then () else error "oracle dependency: l140"\<close>
lemma l141: "((((1::int) * 1) + ((1::int) * 1)) = (2::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l141}) then () else error "oracle dependency: l141"\<close>
lemma l142: "((((1::int) * 1) - ((1::int) * 1)) = (0::int))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l142}) then () else error "oracle dependency: l142"\<close>
end
