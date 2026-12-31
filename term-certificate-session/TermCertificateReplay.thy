theory TermCertificateReplay
  imports MinimalTermCertificate
begin

lemma certificate_source_identity: "check [] (Lam (Hyp 0)) (Imp (Atom 0) (Atom 0))" by (simp add: check.simps)

lemma semantic_source_identity: "holds rho (Imp (Atom 0) (Atom 0))" for rho :: "nat \<Rightarrow> bool"
  using checked_certificate_sound[OF certificate_source_identity] .

lemma certificate_source_second: "check [] (Lam (Lam (Hyp 0))) (Imp (Atom 0) (Imp (Atom 1) (Atom 1)))" by (simp add: check.simps)

lemma semantic_source_second: "holds rho (Imp (Atom 0) (Imp (Atom 1) (Atom 1)))" for rho :: "nat \<Rightarrow> bool"
  using checked_certificate_sound[OF certificate_source_second] .

lemma rejects_swapped_ill_typed_reference:
  "check [] (Lam (Lam (Hyp 1))) (Imp (Atom 0) (Imp (Atom 1) (Atom 1))) = False" by (simp add: check.simps)

ML \<open>
val source_thms = [@{thm check_sound}, @{thm has_type_sound}, @{thm checked_certificate_sound},
  @{thm certificate_source_identity}, @{thm semantic_source_identity},
  @{thm certificate_source_second}, @{thm semantic_source_second},
  @{thm rejects_swapped_ill_typed_reference}];
val source_oracles = Thm_Deps.all_oracles source_thms;
if null source_oracles then () else error "oracle dependency in term certificate replay"
\<close>

end
