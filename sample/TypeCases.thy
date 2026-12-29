theory Replay imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
datatype bridge_type = BridgeTyNat | BridgeTyInt | BridgeTyUnit | BridgeTyBool | BridgeTyEmpty | BridgeTyString | BridgeTyChar
lemma l0: "(BridgeTyEmpty = BridgeTyEmpty)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((if ([97,108,112,104,97]::nat list) = ([97,108,112,104,97]::nat list) then BridgeTyNat else (if ([97,108,112,104,97]::nat list) = ([98,101,116,97]::nat list) then BridgeTyString else BridgeTyEmpty)) = BridgeTyNat)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((if ([98,101,116,97]::nat list) = ([97,108,112,104,97]::nat list) then BridgeTyNat else (if ([98,101,116,97]::nat list) = ([98,101,116,97]::nat list) then BridgeTyString else BridgeTyEmpty)) = BridgeTyString)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((if ([103,97,109,109,97]::nat list) = ([97,108,112,104,97]::nat list) then BridgeTyNat else (if ([103,97,109,109,97]::nat list) = ([98,101,116,97]::nat list) then BridgeTyString else BridgeTyEmpty)) = BridgeTyEmpty)"
  by (auto simp: ac_simps algebra_simps power2_eq_square intro: residue_mono; (linarith | presburger)?)
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
end
