theory CasesReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "(case (0::nat) of 0 \<Rightarrow> (\<lambda>u::unit. 1) () | Suc n \<Rightarrow> (\<lambda>k. k) n) = (1::nat)"}
  val _ = check @{thm Replay.l1} @{prop "ALL A::'a0 set. ALL a. a \<in> A --> (ALL b. b \<in> A --> ((a=b) = (b=a)))"}
  val _ = check @{thm Replay.l2} @{prop "ALL A::'a0 set. ALL a. a \<in> A --> (ALL b. b \<in> A --> ((a=b) = (b=a)))"}
  val _ = check @{thm Replay.l3} @{prop "ALL n x::nat. ALL xs::nat list. (case x # xs of [] \<Rightarrow> (\<lambda>u::unit. n) () | a # rest \<Rightarrow> (\<lambda>y ys. y + length ys + n) a rest) = x + length xs + n"}
  val _ = check @{thm Replay.l4} @{prop "ALL n x::nat. (case Some x of None \<Rightarrow> (\<lambda>u::unit. n) () | Some a \<Rightarrow> (\<lambda>y. y+n) a) = x + n"}
  val _ = check @{thm Replay.l5} @{prop "(if False then (\<lambda>u::unit. 1) () else (\<lambda>u::unit. 0) ()) = (0::nat)"}
  val _ = check @{thm Replay.l6} @{prop "ALL x::nat. x=x"}
  val _ = check @{thm Replay.l7} @{prop "rec_nat 0 (\<lambda>k r. r+1) (Suc 0) = (1::nat)"}
  val _ = check @{thm Replay.l8} @{prop "ALL x::nat. rec_list 0 (\<lambda>h t r. h+r) [x] = x"}
  val _ = check @{thm Replay.l9} @{prop "ALL x::unit. x = ()"}
  val _ = check @{thm Replay.l10} @{prop "ALL n::nat. rec_nat 0 (\<lambda>k r. r+k) (n+1) = rec_nat 0 (\<lambda>k r. r+k) n + n"}
  val _ = check @{thm Replay.l11} @{prop "ALL n x::nat. ALL xs::nat list. rec_list n (\<lambda>h t r. h+r) (x#xs) = x + rec_list n (\<lambda>h t r. h+r) xs"}
  val _ = check @{thm Replay.l12} @{prop "ALL x::(bool \<times> nat) option list. (x = x) = True"}
  val _ = check @{thm Replay.l13} @{prop "ALL x::nat. False = False"}
  val _ = check @{thm Replay.l14} @{prop "ALL a b::bool. ((a = b) = True) \<longleftrightarrow> (a = b)"}
end
\<close>
end
