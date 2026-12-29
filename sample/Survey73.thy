theory Survey73 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
lemma l0: "(((rec_list (\<lambda>x0::((nat \<times> nat) list). if (\<forall>z0_0::(nat \<times> nat). z0_0 \<in> set x0 \<longrightarrow> (snd z0_0) \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then x0 else undefined) (\<lambda>arg0 rest0 prior0. (\<lambda>x3::((nat \<times> nat) list). if (\<forall>z3_0::(nat \<times> nat). z3_0 \<in> set x3 \<longrightarrow> (snd z3_0) \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then ((rec_list (\<lambda>x4::((nat \<times> nat) list). if (\<forall>z4_0::(nat \<times> nat). z4_0 \<in> set x4 \<longrightarrow> (snd z4_0) \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then x4 else undefined) (\<lambda>arg4 rest4 prior4. (\<lambda>x7::((nat \<times> nat) list). if (\<forall>z7_0::(nat \<times> nat). z7_0 \<in> set x7 \<longrightarrow> (snd z7_0) \<in> {c::nat. c < 55296 \<or> (57344 \<le> c \<and> c < 1114112)}) then (prior4 ((arg0, arg4) # x7)) else undefined)) ((97::nat) # ((98::nat) # ([]::nat list)))) (prior0 x3)) else undefined)) ((1::nat) # ((2::nat) # ((3::nat) # ([]::nat list))))) ([]::(nat \<times> nat) list)) = (((1::nat), (98::nat)) # (((1::nat), (97::nat)) # (((2::nat), (98::nat)) # (((2::nat), (97::nat)) # (((3::nat), (98::nat)) # (((3::nat), (97::nat)) # ([]::(nat \<times> nat) list))))))))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "((length ((rec_list (\<lambda>x0::((nat \<times> nat) list). x0) (\<lambda>arg0 rest0 prior0. (\<lambda>x3::((nat \<times> nat) list). ((rec_list (\<lambda>x4::((nat \<times> nat) list). x4) (\<lambda>arg4 rest4 prior4. (\<lambda>x7::((nat \<times> nat) list). (prior4 ((arg0, arg4) # x7)))) ([0,1,2,3]::nat list)) (prior0 x3)))) ([0,1,2]::nat list)) ([]::(nat \<times> nat) list))) = (12::nat))"
  apply (rule refl | simp)
  done
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
end
