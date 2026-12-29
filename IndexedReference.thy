theory IndexedReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "rec_nat (0::nat) (\<lambda>k r. Suc r) (Suc (Suc 0)) = 2"}
  val _ = check @{thm Replay.range_0_0} @{prop "ALL n. rec_nat (0::nat) (\<lambda>k r. Suc r) n < n + 1"}
  val _ = check @{thm Replay.l1} @{prop "ALL n. rec_nat (1::nat) (\<lambda>k r. r) (n+1) = rec_nat (1::nat) (\<lambda>k r. r) n"}
  val _ = check @{thm Replay.range_1_0} @{prop "ALL n. rec_nat (1::nat) (\<lambda>k r. r) n < n + 2"}
  val _ = check @{thm Replay.l2} @{prop "ALL n. rec_nat (0::nat) (\<lambda>k r. Suc r) (n+1) = rec_nat (0::nat) (\<lambda>k r. Suc r) n + 1"}
  val _ = check @{thm Replay.range_2_0} @{prop "ALL n. rec_nat (0::nat) (\<lambda>k r. Suc r) n < n + 1"}
end
\<close>
end
