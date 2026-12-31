theory MinimalTermCertificate
  imports Main
begin

datatype formula = Atom nat | Imp formula formula
datatype proof_term = Hyp nat | Lam proof_term

fun check :: "formula list \<Rightarrow> proof_term \<Rightarrow> formula \<Rightarrow> bool" where
  "check Gamma (Hyp n) A = (n < length Gamma \<and> nth Gamma n = A)"
| "check Gamma (Lam p) (Imp A B) = check (A # Gamma) p B"
| "check Gamma (Lam p) A = False"

inductive has_type :: "formula list \<Rightarrow> proof_term \<Rightarrow> formula \<Rightarrow> bool" where
  hypI: "n < length Gamma \<Longrightarrow> nth Gamma n = A \<Longrightarrow> has_type Gamma (Hyp n) A"
| lamI: "has_type (A # Gamma) p B \<Longrightarrow> has_type Gamma (Lam p) (Imp A B)"

lemma check_sound: "check Gamma p A \<Longrightarrow> has_type Gamma p A"
proof (induction p arbitrary: Gamma A)
  case (Hyp n)
  then show ?case by (auto intro: has_type.hypI)
next
  case (Lam p)
  then show ?case
  proof (cases A)
    case (Atom n)
    then show ?thesis using Lam.prems by simp
  next
    case (Imp B C)
    have body: "has_type (B # Gamma) p C"
      using Lam.IH[of "B # Gamma" C] Lam.prems Imp by simp
    show ?thesis using has_type.lamI[OF body] Imp by simp
  qed
qed

fun holds :: "(nat \<Rightarrow> bool) \<Rightarrow> formula \<Rightarrow> bool" where
  "holds rho (Atom a) = rho a"
| "holds rho (Imp A B) = (holds rho A \<longrightarrow> holds rho B)"

lemma has_type_sound:
  "has_type Gamma p A \<Longrightarrow> (\<forall>B \<in> set Gamma. holds rho B) \<Longrightarrow> holds rho A"
  by (induction rule: has_type.induct) (auto simp: nth_mem)

lemma checked_certificate_sound:
  assumes "check [] p A"
  shows "holds rho A"
  using has_type_sound[OF check_sound[OF assms]] by simp

end
