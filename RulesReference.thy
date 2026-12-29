theory RulesReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "ALL x::nat. x <= x"}
  val _ = check @{thm Replay.l1} @{prop "ALL x y z::nat. x+y+z = x+(y+z)"}
  val _ = check @{thm Replay.l2} @{prop "ALL x y z::nat. x*y*z = x*(y*z)"}
  val _ = check @{thm Replay.l3} @{prop "ALL x y z::nat. x <= y --> y <= z --> x <= z"}
  val _ = check @{thm Replay.l4} @{prop "ALL x y z::nat. x < y --> y < z --> x < z"}
  val _ = check @{thm Replay.l5} @{prop "ALL x y z::nat. x < y --> y <= z --> x < z"}
  val _ = check @{thm Replay.l6} @{prop "ALL x y z::nat. x <= y --> y < z --> x < z"}
  val _ = check @{thm Replay.l7} @{prop "ALL x y::nat. x <= y --> y <= x --> x = y"}
  val _ = check @{thm Replay.l8} @{prop "ALL p q::bool. (p=q) --> p --> q"}
  val _ = check @{thm Replay.l9} @{prop "ALL p q::bool. (p=q) --> q --> p"}
  val _ = check @{thm Replay.l10} @{prop "ALL a b c d::nat. a <= b --> b < c --> c <= d --> a < d"}
end
\<close>
end
