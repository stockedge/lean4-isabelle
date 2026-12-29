theory ListOpsReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "length (filter (\<lambda>x::nat. x < 3) [1,2,3]) = 2"}
  val _ = check @{thm Replay.l1} @{prop "filter (\<lambda>x::nat. x < 3) [1,2,3] = [1,2]"}
  val _ = check @{thm Replay.l2} @{prop "map the (filter (\<lambda>v. v \<noteq> None) (map (\<lambda>x::nat. if x = 2 then None else Some x) [1,2,3])) = [1,3]"}
  val _ = check @{thm Replay.l3} @{prop "concat (map (\<lambda>x::nat. [x,0]) [1,2]) = [1,0,2,0]"}
  val _ = check @{thm Replay.l4} @{prop "concat [[1,2],[],[3]] = [1,2,3::nat]"}
  val _ = check @{thm Replay.l5} @{prop "foldl (\<lambda>a x. a*10+x) 0 [1,2,3] = (123::nat)"}
  val _ = check @{thm Replay.l6} @{prop "foldr (\<lambda>x a. a*10+x) [1,2,3] 0 = (321::nat)"}
  val _ = check @{thm Replay.l7} @{prop "(\<forall>i\<in>set [1,2::nat]. (\<lambda>x. x < 3) i) = True"}
  val _ = check @{thm Replay.l8} @{prop "(\<exists>i\<in>set [1,2::nat]. (\<lambda>x. x = 3) i) = False"}
  val _ = check @{thm Replay.l9} @{prop "count_list [1,2,1::nat] 1 = 2"}
  val _ = check @{thm Replay.l10} @{prop "([1,2,3::nat])[1 := 4] = [1,4,3]"}
  val _ = check @{thm Replay.l11} @{prop "([1,2::nat])[3 := 4] = [1,2]"}
  val _ = check @{thm Replay.l12} @{prop "length (takeWhile (\<lambda>i. \<not> ((\<lambda>x. x = 3) i)) [1,2::nat]) = 2"}
  val _ = check @{thm Replay.l13} @{prop "hd [1,2::nat] = 1"}
  val _ = check @{thm Replay.l14} @{prop "last [1,2::nat] = 2"}
  val _ = check @{thm Replay.l15} @{prop "(if [1,2::nat] = [] then None else Some (hd [1,2])) = Some (1::nat)"}
  val _ = check @{thm Replay.l16} @{prop "(if [1,2::nat] = [] then None else Some (last [1,2])) = Some (2::nat)"}
  val _ = check @{thm Replay.l17} @{prop "tl [1,2::nat] = [2]"}
  val _ = check @{thm Replay.l18} @{prop "butlast [1,2::nat] = [1]"}
  val _ = check @{thm Replay.l19} @{prop "(if ([]::nat list) = [] then None else Some (hd [])) = (None::nat option)"}
  val _ = check @{thm Replay.l20} @{prop "(if ([]::nat list) = [] then None else Some (last [])) = (None::nat option)"}
end
\<close>
end
