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
  val _ = check @{thm Replay.l3} @{prop "ALL m::nat. rec_nat (0::nat) (\<lambda>i r. Suc r) (Suc (Suc 0)) = 2"}
  val _ = check @{thm Replay.range_3_0} @{prop "ALL m n::nat. rec_nat (0::nat) (\<lambda>i r. Suc r) n < m + n + 1"}
  val _ = check @{thm Replay.l4} @{prop "ALL m::nat. ALL k::nat. ALL n::nat. rec_nat m (\<lambda>i r. Suc r) (n+1) = rec_nat m (\<lambda>i r. Suc r) n + 1"}
  val _ = check @{thm Replay.range_4_0} @{prop "ALL m::nat. ALL k::nat. ALL n::nat. rec_nat m (\<lambda>i r. Suc r) n < m + k + n + 1"}
  val _ = check @{thm Replay.l5} @{prop "ALL xs::nat list. ALL n::nat. rec_nat (length xs) (\<lambda>i r. Suc r) (n+1) = rec_nat (length xs) (\<lambda>i r. Suc r) n + 1"}
  val _ = check @{thm Replay.range_5_0} @{prop "ALL xs::nat list. ALL n::nat. rec_nat (length xs) (\<lambda>i r. Suc r) n < length xs + n + 1"}
  val _ = check @{thm Replay.l6} @{prop "ALL m::bool. rec_nat (0::nat) (\<lambda>i r. Suc r) (Suc (Suc 0)) = 2"}
  val _ = check @{thm Replay.range_6_0} @{prop "ALL m::bool. ALL n::nat. rec_nat (0::nat) (\<lambda>i r. Suc r) n < (if m = True then 1 else 2) + n + 1"}
  val _ = check @{thm Replay.l7} @{prop "ALL m::nat. m < 4 \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) 0 = m"}
  val _ = check @{thm Replay.range_7_0} @{prop "ALL m n::nat. m < 4 \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) n < n + 4"}
  val _ = check @{thm Replay.l8} @{prop "ALL k m::nat. m < k \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) 0 = m"}
  val _ = check @{thm Replay.range_8_0} @{prop "ALL k m n::nat. m < k \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) n < m + n + 1"}
  val _ = check @{thm Replay.l9} @{prop "(ALL m::nat. m < 2 ^ 32 \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) 0 = m) \<and> (ALL m::nat. m < 2 ^ 64 \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) 0 = m)"}
  val _ = check @{thm Replay.range_9_0} @{prop "ALL m n::nat. m < 2 ^ 32 \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) n < m + n + 1"}
  val _ = check @{thm Replay.range_9_1} @{prop "ALL m n::nat. m < 2 ^ 64 \<longrightarrow> rec_nat m (\<lambda>i r. Suc r) n < m + n + 1"}
end
\<close>
end
