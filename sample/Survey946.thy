theory Survey946 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma bridge_concat_last:
  "xs \<noteq> [] \<Longrightarrow> last xs \<noteq> [] \<Longrightarrow> last (concat xs) = last (last xs)"
  by (cases xs rule: rev_cases) (auto simp: last_append)
lemma bridge_concat_head:
  "xs \<noteq> [] \<Longrightarrow> hd xs \<noteq> [] \<Longrightarrow> hd (concat xs) = hd (hd xs)"
  by (cases xs) (auto simp: hd_append)
lemma l0: "(\<forall>A0::'a0 set. (\<forall>x1::(('a0 list) list). x1 \<in> (lists (lists A0)) \<longrightarrow> ((x1 \<noteq> ([]::('a0 list) list)) \<longrightarrow> (((last x1) \<noteq> ([]::'a0 list)) \<longrightarrow> ((last (last x1)) = (last (concat x1)))))))"
  by (auto simp: bridge_concat_last bridge_concat_head hd_map last_map hd_rev last_rev)
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
end
