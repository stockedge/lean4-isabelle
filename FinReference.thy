theory FinReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "Suc (2 mod 5) = (3 mod (5+1)::nat)"}
  val _ = check @{thm Replay.l1} @{prop "5 - 1 - (2 mod 5) = (2 mod 5::nat)"}
  val _ = check @{thm Replay.l2} @{prop "5 = (5 mod (5+1)::nat)"}
  val _ = check @{thm Replay.l3} @{prop "(2 mod 5 + 3 mod 5) mod 5 = (0 mod 5::nat)"}
  val _ = check @{thm Replay.l4} @{prop "((2 mod 5) * (3 mod 5)) mod 5 = (1 mod 5::nat)"}
  val _ = check @{thm Replay.l5} @{prop "(5 - (1 mod 5) + (3 mod 5)) mod 5 = (2 mod 5::nat)"}
  val _ = check @{thm Replay.l6} @{prop "(4 mod 5) div (2 mod 5) = (2 mod 5::nat)"}
  val _ = check @{thm Replay.l7} @{prop "(4 mod 5) mod (3 mod 5) = (1 mod 5::nat)"}
  val _ = check @{thm Replay.l8} @{prop "((3 mod 8) AND (5 mod 8)) mod 8 = (1 mod 8::nat)"}
  val _ = check @{thm Replay.l9} @{prop "((3 mod 8) OR (5 mod 8)) mod 8 = (7 mod 8::nat)"}
  val _ = check @{thm Replay.l10} @{prop "((3 mod 8) XOR (5 mod 8)) mod 8 = (6 mod 8::nat)"}
  val _ = check @{thm Replay.l11} @{prop "((3 mod 8) * 2^(1 mod 8)) mod 8 = (6 mod 8::nat)"}
  val _ = check @{thm Replay.l12} @{prop "((4 mod 8) div 2^(1 mod 8)) mod 8 = (2 mod 8::nat)"}
  val _ = check @{thm Replay.l13} @{prop "((3::nat) mod 5 = 3 mod 5) = True"}
  val _ = check @{thm Replay.l14} @{prop "(~ ((3::nat) mod 5 = 4 mod 5)) = True"}
  val _ = check @{thm Replay.l15} @{prop "3 mod 5 = (3::nat)"}
  val _ = check @{thm Replay.l16} @{prop "3 = (3 mod 5::nat)"}
  val _ = check @{thm Replay.l17} @{prop "3 mod 5 = (3 mod 5::nat)"}
  val _ = check @{thm Replay.l18} @{prop "3 mod 5 = (3 mod (5+1)::nat)"}
  val _ = check @{thm Replay.l19} @{prop "2 mod 5 = (2 mod (5+3)::nat)"}
  val _ = check @{thm Replay.l20} @{prop "2 mod 5 + 3 = (5 mod (5+3)::nat)"}
  val _ = check @{thm Replay.l21} @{prop "3 + 2 mod 5 = (5 mod (3+5)::nat)"}
  val _ = check @{thm Replay.l22} @{prop "2 mod 5 = (2 mod 3::nat)"}
  val _ = check @{thm Replay.l23} @{prop "2 mod 5 = (2 mod 8::nat)"}
  val _ = check @{thm Replay.l24} @{prop "5 mod 8 - 2 = (3 mod 6::nat)"}
  val _ = check @{thm Replay.l25} @{prop "3 mod 6 - 1 = (2 mod 5::nat)"}
end
\<close>
end
