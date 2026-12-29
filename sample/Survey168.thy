theory Survey168 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "((if (([116,114,97,112,95,101,120,105,116]::nat list) = ([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list)) then (1::nat) else (3::nat)) = (3::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l1: "((if (([116,114,97,112,95,101,120,105,116]::nat list) = ([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list)) then (1::nat) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l2: "((if (([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list) = ([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list)) then (1::nat) else (2::nat)) = (1::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l3: "((if ((116::nat) = (114::nat)) then (1::nat) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l4: "((if ((7654321::nat) = (1234567::nat)) then (1::nat) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l5: "((if (([116,114,97,112,95,101,120,105,116]::nat list) = ([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list)) then (1::nat) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l6: "((if (([116,114,97,112,95,101,120,105,116]::nat list) = ([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list)) then (1::nat) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l7: "((if (([116,114,97,112,95,101,120,105,116]::nat list) = ([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list)) then (1::nat) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l8: "((if (([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list) = ([114,101,103,105,115,116,101,114,101,100,95,110,97,109,101]::nat list)) then (1::nat) else (2::nat)) = (1::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l9: "((if (([122]::nat list) = ([97]::nat list)) then (1::nat) else (if (([122]::nat list) = ([98]::nat list)) then (2::nat) else (if (([122]::nat list) = ([99]::nat list)) then (3::nat) else (4::nat)))) = (4::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l10: "((if (([99]::nat list) = ([97]::nat list)) then (1::nat) else (if (([99]::nat list) = ([98]::nat list)) then (2::nat) else (if (([99]::nat list) = ([99]::nat list)) then (3::nat) else (4::nat)))) = (3::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l11: "((if (([120]::nat list) = ([97]::nat list)) then (if (([98]::nat list) = ([98]::nat list)) then (1::nat) else (2::nat)) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
lemma l12: "((if (([97]::nat list) = ([97]::nat list)) then (if (([99]::nat list) = ([98]::nat list)) then (1::nat) else (2::nat)) else (2::nat)) = (2::nat))"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
end
