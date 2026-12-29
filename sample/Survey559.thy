theory Survey559 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(((if (3::nat) = (3::nat) then Some (0::nat) else (None::nat option)) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(((if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((case (if (1::nat) = (3::nat) then Some (5::nat) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (8::nat)))) (1::nat) hv) then Some hv else None)) = (Some (10::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((case (if (3::nat) = (3::nat) then Some (5::nat) else (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (8::nat)))) (3::nat) hv) then Some hv else None)) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
lemma l4: "((case (case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (2::nat) hv) then Some hv else None)) of None => (0::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l4}) then () else error "oracle dependency: l4"\<close>
lemma l5: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (1::nat) hv) then Some hv else None)) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l5}) then () else error "oracle dependency: l5"\<close>
lemma l6: "((case (case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (2::nat) hv) then Some hv else None)) of None => (999::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l6}) then () else error "oracle dependency: l6"\<close>
lemma l7: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (1::nat) hv) then Some hv else None)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l7}) then () else error "oracle dependency: l7"\<close>
lemma l8: "((case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (2::nat) hv)) = (Some (40::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l8}) then () else error "oracle dependency: l8"\<close>
lemma l9: "((case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (1::nat) hv)) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l9}) then () else error "oracle dependency: l9"\<close>
lemma l10: "((case (case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (2::nat) hv)) of None => (0::nat) | Some hv => hv) = (40::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l10}) then () else error "oracle dependency: l10"\<close>
lemma l11: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (1::nat) hv)) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l11}) then () else error "oracle dependency: l11"\<close>
lemma l12: "(((None::nat option) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l12}) then () else error "oracle dependency: l12"\<close>
lemma l13: "((case (case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (2::nat) hv)) of None => (999::nat) | Some hv => hv) = (40::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l13}) then () else error "oracle dependency: l13"\<close>
lemma l14: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (1::nat) hv)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l14}) then () else error "oracle dependency: l14"\<close>
lemma l15: "(((if (2::nat) = (3::nat) then Some (30::nat) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l15}) then () else error "oracle dependency: l15"\<close>
lemma l16: "(((if (4::nat) = (3::nat) then Some (30::nat) else (if (4::nat) = (2::nat) then Some (20::nat) else (if (4::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l16}) then () else error "oracle dependency: l16"\<close>
lemma l17: "((if (1::nat) = (1::nat) then Some (2::nat) else (None::nat option)) = (Some (2::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l17}) then () else error "oracle dependency: l17"\<close>
lemma l18: "((if (3::nat) = (1::nat) then Some (2::nat) else (None::nat option)) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l18}) then () else error "oracle dependency: l18"\<close>
lemma l19: "((None::nat option) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l19}) then () else error "oracle dependency: l19"\<close>
lemma l20: "((if (1::nat) = (3::nat) then Some (30::nat) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (Some (10::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l20}) then () else error "oracle dependency: l20"\<close>
lemma l21: "((if (2::nat) = (3::nat) then Some (30::nat) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (Some (20::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l21}) then () else error "oracle dependency: l21"\<close>
lemma l22: "((if (3::nat) = (3::nat) then Some (30::nat) else (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (Some (30::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l22}) then () else error "oracle dependency: l22"\<close>
lemma l23: "(((if (4::nat) = (3::nat) then Some (0::nat) else (None::nat option)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l23}) then () else error "oracle dependency: l23"\<close>
lemma l24: "((if (4::nat) = (3::nat) then Some (30::nat) else (if (4::nat) = (2::nat) then Some (20::nat) else (if (4::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l24}) then () else error "oracle dependency: l24"\<close>
lemma l25: "((if (1::nat) = (1::nat) then Some (99::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) = (Some (99::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l25}) then () else error "oracle dependency: l25"\<close>
lemma l26: "((case (if (1::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (0::nat) | Some hv => hv) = (42::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l26}) then () else error "oracle dependency: l26"\<close>
lemma l27: "((case (if (2::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l27}) then () else error "oracle dependency: l27"\<close>
lemma l28: "((case (None::nat option) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l28}) then () else error "oracle dependency: l28"\<close>
lemma l29: "((case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => (0::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l29}) then () else error "oracle dependency: l29"\<close>
lemma l30: "((case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l30}) then () else error "oracle dependency: l30"\<close>
lemma l31: "((case (if (1::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (999::nat) | Some hv => hv) = (42::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l31}) then () else error "oracle dependency: l31"\<close>
lemma l32: "((case (if (2::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l32}) then () else error "oracle dependency: l32"\<close>
lemma l33: "((case (None::nat option) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l33}) then () else error "oracle dependency: l33"\<close>
lemma l34: "(((None::nat option) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l34}) then () else error "oracle dependency: l34"\<close>
lemma l35: "((case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => (0::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l35}) then () else error "oracle dependency: l35"\<close>
lemma l36: "((case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l36}) then () else error "oracle dependency: l36"\<close>
lemma l37: "(((if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l37}) then () else error "oracle dependency: l37"\<close>
lemma l38: "(((if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l38}) then () else error "oracle dependency: l38"\<close>
lemma l39: "(((None::nat option) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l39}) then () else error "oracle dependency: l39"\<close>
lemma l40: "(((if (2::nat) = (3::nat) then Some (30::nat) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l40}) then () else error "oracle dependency: l40"\<close>
lemma l41: "(((if (4::nat) = (3::nat) then Some (30::nat) else (if (4::nat) = (2::nat) then Some (20::nat) else (if (4::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l41}) then () else error "oracle dependency: l41"\<close>
lemma l42: "((if (1::nat) = (1::nat) then Some (2::nat) else (None::nat option)) = (Some (2::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l42}) then () else error "oracle dependency: l42"\<close>
lemma l43: "((if (3::nat) = (1::nat) then Some (2::nat) else (None::nat option)) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l43}) then () else error "oracle dependency: l43"\<close>
lemma l44: "((None::nat option) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l44}) then () else error "oracle dependency: l44"\<close>
lemma l45: "(((if (2::nat) = (3::nat) then Some (0::nat) else (if (2::nat) = (2::nat) then Some (0::nat) else (if (2::nat) = (1::nat) then Some (0::nat) else (None::nat option)))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l45}) then () else error "oracle dependency: l45"\<close>
lemma l46: "((if (1::nat) = (3::nat) then Some (30::nat) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (Some (10::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l46}) then () else error "oracle dependency: l46"\<close>
lemma l47: "((if (2::nat) = (3::nat) then Some (30::nat) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (Some (20::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l47}) then () else error "oracle dependency: l47"\<close>
lemma l48: "((if (4::nat) = (3::nat) then Some (30::nat) else (if (4::nat) = (2::nat) then Some (20::nat) else (if (4::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l48}) then () else error "oracle dependency: l48"\<close>
lemma l49: "((if (1::nat) = (1::nat) then Some (99::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) = (Some (99::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l49}) then () else error "oracle dependency: l49"\<close>
lemma l50: "((case (if (1::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (0::nat) | Some hv => hv) = (42::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l50}) then () else error "oracle dependency: l50"\<close>
lemma l51: "((case (if (2::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l51}) then () else error "oracle dependency: l51"\<close>
lemma l52: "((case (None::nat option) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l52}) then () else error "oracle dependency: l52"\<close>
lemma l53: "((case (if (1::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (999::nat) | Some hv => hv) = (42::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l53}) then () else error "oracle dependency: l53"\<close>
lemma l54: "((case (if (2::nat) = (1::nat) then Some (42::nat) else (None::nat option)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l54}) then () else error "oracle dependency: l54"\<close>
lemma l55: "((case (None::nat option) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l55}) then () else error "oracle dependency: l55"\<close>
lemma l56: "(((if (5::nat) = (3::nat) then Some (0::nat) else (if (5::nat) = (2::nat) then Some (0::nat) else (if (5::nat) = (1::nat) then Some (0::nat) else (None::nat option)))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l56}) then () else error "oracle dependency: l56"\<close>
lemma l57: "(((if (1::nat) = (1::nat) then (None::nat option) else (None::nat option)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l57}) then () else error "oracle dependency: l57"\<close>
lemma l58: "(((if (2::nat) = (2::nat) then (None::nat option) else (if (2::nat) = (3::nat) then Some (0::nat) else (if (2::nat) = (2::nat) then Some (0::nat) else (if (2::nat) = (1::nat) then Some (0::nat) else (None::nat option))))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l58}) then () else error "oracle dependency: l58"\<close>
lemma l59: "(((if (1::nat) = (2::nat) then (None::nat option) else (if (1::nat) = (3::nat) then Some (0::nat) else (if (1::nat) = (2::nat) then Some (0::nat) else (if (1::nat) = (1::nat) then Some (0::nat) else (None::nat option))))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l59}) then () else error "oracle dependency: l59"\<close>
lemma l60: "(((if (3::nat) = (2::nat) then (None::nat option) else (if (3::nat) = (3::nat) then Some (0::nat) else (if (3::nat) = (2::nat) then Some (0::nat) else (if (3::nat) = (1::nat) then Some (0::nat) else (None::nat option))))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l60}) then () else error "oracle dependency: l60"\<close>
lemma l61: "(((if (1::nat) = (5::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (0::nat) else (if (1::nat) = (1::nat) then Some (0::nat) else (None::nat option)))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l61}) then () else error "oracle dependency: l61"\<close>
lemma l62: "(((if (5::nat) = (5::nat) then (None::nat option) else (if (5::nat) = (2::nat) then Some (0::nat) else (if (5::nat) = (1::nat) then Some (0::nat) else (None::nat option)))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l62}) then () else error "oracle dependency: l62"\<close>
lemma l63: "(((if (1::nat) = (1::nat) then (None::nat option) else (None::nat option)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l63}) then () else error "oracle dependency: l63"\<close>
lemma l64: "(((if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l64}) then () else error "oracle dependency: l64"\<close>
lemma l65: "(((if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l65}) then () else error "oracle dependency: l65"\<close>
lemma l66: "((if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l66}) then () else error "oracle dependency: l66"\<close>
lemma l67: "(((if (10::nat) = (20::nat) then Some (0::nat) else (if (10::nat) = (10::nat) then Some (0::nat) else (None::nat option))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l67}) then () else error "oracle dependency: l67"\<close>
lemma l68: "((if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (Some (20::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l68}) then () else error "oracle dependency: l68"\<close>
lemma l69: "((if (1::nat) = (1::nat) then (None::nat option) else (None::nat option)) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l69}) then () else error "oracle dependency: l69"\<close>
lemma l70: "((case (if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l70}) then () else error "oracle dependency: l70"\<close>
lemma l71: "((case (if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (0::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l71}) then () else error "oracle dependency: l71"\<close>
lemma l72: "((case (if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l72}) then () else error "oracle dependency: l72"\<close>
lemma l73: "((case (if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (999::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l73}) then () else error "oracle dependency: l73"\<close>
lemma l74: "(((if (1::nat) = (1::nat) then (None::nat option) else (None::nat option)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l74}) then () else error "oracle dependency: l74"\<close>
lemma l75: "(((if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l75}) then () else error "oracle dependency: l75"\<close>
lemma l76: "(((if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l76}) then () else error "oracle dependency: l76"\<close>
lemma l77: "((if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l77}) then () else error "oracle dependency: l77"\<close>
lemma l78: "(((if (20::nat) = (20::nat) then Some (0::nat) else (if (20::nat) = (10::nat) then Some (0::nat) else (None::nat option))) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l78}) then () else error "oracle dependency: l78"\<close>
lemma l79: "((if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) = (Some (20::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l79}) then () else error "oracle dependency: l79"\<close>
lemma l80: "((case (if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l80}) then () else error "oracle dependency: l80"\<close>
lemma l81: "((case (if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (0::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l81}) then () else error "oracle dependency: l81"\<close>
lemma l82: "((case (if (1::nat) = (1::nat) then (None::nat option) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l82}) then () else error "oracle dependency: l82"\<close>
lemma l83: "((case (if (2::nat) = (1::nat) then (None::nat option) else (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => (999::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l83}) then () else error "oracle dependency: l83"\<close>
lemma l84: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (1::nat) hv)) of None => (999::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l84}) then () else error "oracle dependency: l84"\<close>
lemma l85: "((case (case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (2::nat) hv)) of None => (999::nat) | Some hv => hv) = (40::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l85}) then () else error "oracle dependency: l85"\<close>
lemma l86: "((case (case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (3::nat) hv)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l86}) then () else error "oracle dependency: l86"\<close>
lemma l87: "((case (case (None::nat option) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 + (1::nat)))) (1::nat) hv)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l87}) then () else error "oracle dependency: l87"\<close>
lemma l88: "(((case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (1::nat) hv)) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l88}) then () else error "oracle dependency: l88"\<close>
lemma l89: "(((if (30::nat) = (20::nat) then Some (0::nat) else (if (30::nat) = (10::nat) then Some (0::nat) else (None::nat option))) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l89}) then () else error "oracle dependency: l89"\<close>
lemma l90: "(((case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (3::nat) hv)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l90}) then () else error "oracle dependency: l90"\<close>
lemma l91: "((case (case (if (1::nat) = (3::nat) then Some (5::nat) else (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (8::nat)))) (1::nat) hv) then Some hv else None)) of None => (999::nat) | Some hv => hv) = (10::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l91}) then () else error "oracle dependency: l91"\<close>
lemma l92: "((case (case (if (3::nat) = (3::nat) then Some (5::nat) else (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (8::nat)))) (3::nat) hv) then Some hv else None)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l92}) then () else error "oracle dependency: l92"\<close>
lemma l93: "((case (case (if (4::nat) = (3::nat) then Some (5::nat) else (if (4::nat) = (2::nat) then Some (20::nat) else (if (4::nat) = (1::nat) then Some (10::nat) else (None::nat option)))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (8::nat)))) (4::nat) hv) then Some hv else None)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l93}) then () else error "oracle dependency: l93"\<close>
lemma l94: "((case (case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (2::nat) hv) then Some hv else None)) of None => (999::nat) | Some hv => hv) = (20::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l94}) then () else error "oracle dependency: l94"\<close>
lemma l95: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (1::nat) hv) then Some hv else None)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l95}) then () else error "oracle dependency: l95"\<close>
lemma l96: "((case (case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (2::nat) hv)) of None => (999::nat) | Some hv => hv) = (40::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l96}) then () else error "oracle dependency: l96"\<close>
lemma l97: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (1::nat) hv)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l97}) then () else error "oracle dependency: l97"\<close>
lemma l98: "((case (case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => ((\<lambda>x0::nat. (\<lambda>x1::nat. (if (x1 > (15::nat)) then (Some (x1 * (2::nat))) else (None::nat option)))) (3::nat) hv)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l98}) then () else error "oracle dependency: l98"\<close>
lemma l99: "((case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (1::nat) hv)) = (Some (20::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l99}) then () else error "oracle dependency: l99"\<close>
lemma l100: "(((if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l100}) then () else error "oracle dependency: l100"\<close>
lemma l101: "((case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (2::nat) hv)) = (Some (40::nat)))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l101}) then () else error "oracle dependency: l101"\<close>
lemma l102: "((case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (3::nat) hv)) = (None::nat option))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l102}) then () else error "oracle dependency: l102"\<close>
lemma l103: "((case (case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 + (1::nat)))) (1::nat) hv)) of None => (0::nat) | Some hv => hv) = (11::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l103}) then () else error "oracle dependency: l103"\<close>
lemma l104: "((case (case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 + (1::nat)))) (3::nat) hv)) of None => (0::nat) | Some hv => hv) = (0::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l104}) then () else error "oracle dependency: l104"\<close>
lemma l105: "((case (case (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option)) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 + (5::nat)))) (1::nat) hv)) of None => (999::nat) | Some hv => hv) = (15::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l105}) then () else error "oracle dependency: l105"\<close>
lemma l106: "((case (case (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option)) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 + (5::nat)))) (2::nat) hv)) of None => (999::nat) | Some hv => hv) = (999::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l106}) then () else error "oracle dependency: l106"\<close>
lemma l107: "(((case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (1::nat) hv)) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l107}) then () else error "oracle dependency: l107"\<close>
lemma l108: "(((case (if (3::nat) = (2::nat) then Some (20::nat) else (if (3::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => Some ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 * (2::nat)))) (3::nat) hv)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l108}) then () else error "oracle dependency: l108"\<close>
lemma l109: "(((case (if (2::nat) = (2::nat) then Some (20::nat) else (if (2::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (2::nat) hv) then Some hv else None)) \<noteq> None) = True)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l109}) then () else error "oracle dependency: l109"\<close>
lemma l110: "(((case (if (1::nat) = (2::nat) then Some (20::nat) else (if (1::nat) = (1::nat) then Some (10::nat) else (None::nat option))) of None => None | Some hv => (if ((\<lambda>x0::nat. (\<lambda>x1::nat. (x1 > (15::nat)))) (1::nat) hv) then Some hv else None)) \<noteq> None) = False)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l110}) then () else error "oracle dependency: l110"\<close>
end
