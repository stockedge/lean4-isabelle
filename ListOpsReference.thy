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
  val _ = check @{thm Replay.l21} @{prop "([1,2::nat] = []) = False"}
  val _ = check @{thm Replay.l22} @{prop "(if ([]::nat list) = [] then None else Some (tl [])) = (None::nat list option)"}
  val _ = check @{thm Replay.l23} @{prop "(if [1,2::nat] = [] then None else Some (tl [1,2])) = Some [2::nat]"}
  val _ = check @{thm Replay.l24} @{prop "(if ([]::nat list) = [] then 7 else hd []) = (7::nat)"}
  val _ = check @{thm Replay.l25} @{prop "(if [1,2::nat] = [] then [7] else tl [1,2]) = [2::nat]"}
  val _ = check @{thm Replay.l26} @{prop "(if [1,2::nat] = [] then 7 else last [1,2]) = (2::nat)"}
  val _ = check @{thm Replay.l27} @{prop "(if (None::nat option) = None then 7 else the None) = (7::nat)"}
  val _ = check @{thm Replay.l28} @{prop "take 3 [1,2::nat] = [1,2]"}
  val _ = check @{thm Replay.l29} @{prop "drop 1 [1,2::nat] = [2]"}
  val _ = check @{thm Replay.l30} @{prop "(if 2 < length [1,2::nat] then [1,2::nat] ! 2 else 7) = 7"}
  val _ = check @{thm Replay.l31} @{prop "(if 1 < length [1,2::nat] then [1,2::nat] ! 1 else 7) = 2"}
  val _ = check @{thm Replay.l32} @{prop "zip [1,2::nat] [3::nat] = [(1,3)]"}
  val _ = check @{thm Replay.l33} @{prop "(filter (\<lambda>x. x < 3) [1,2,3::nat], filter (\<lambda>i. \<not> ((\<lambda>x. x < 3) i)) [1,2,3::nat]) = ([1,2],[3])"}
  val _ = check @{thm Replay.l34} @{prop "((2::nat) \<in> set [1,2]) = True"}
  val _ = check @{thm Replay.l35} @{prop "((3::nat) \<in> set [1,2]) = False"}
  val _ = check @{thm Replay.l36} @{prop "(\<exists>i\<in>set [3::nat]. (\<lambda>x y. x < y) (2::nat) i) = True"}
  val _ = check @{thm Replay.l37} @{prop "(\<exists>i\<in>set [2::nat]. (\<lambda>x y. x < y) (3::nat) i) = False"}
  val _ = check @{thm Replay.l38} @{prop "ALL cmp::nat => nat => bool. ALL a b::nat. (\<exists>i\<in>set [a]. cmp b i) = cmp b a"}
  val _ = check @{thm Replay.l39} @{prop "ALL cmp::nat => nat => bool. ALL a b::nat. list_all2 cmp [a] [b] = cmp a b"}
  val _ = check @{thm Replay.l40} @{prop "map (\<lambda>x::nat. x * 2 + 3) [1,2] = [5,7]"}
  val _ = check @{thm Replay.l41} @{prop "ALL f::(nat => nat). ALL g::(nat => nat). ALL x::nat. f (g x) = f (g x)"}
  val _ = check @{thm Replay.l42} @{prop "list_update [1,2::nat] 1 7 = [1,7]"}
  val _ = check @{thm Replay.l43} @{prop "list_update [1,2::nat] 1 7 = [1,7]"}
  val _ = check @{thm Replay.l44} @{prop "list_update [1,2::nat] 2 7 = [1,2]"}
  val _ = check @{thm Replay.l45} @{prop "sum_list [2,3,4::nat] = 9"}
  val _ = check @{thm Replay.l46} @{prop "(if (1::nat) \<in> set [2,1] then [2,1] else 1 # [2,1]) = [2,1::nat]"}
  val _ = check @{thm Replay.l47} @{prop "(if (3::nat) \<in> set [2,1] then [2,1] else 3 # [2,1]) = [3,2,1::nat]"}
  val _ = check @{thm Replay.l48} @{prop "(Some (4::nat) \<noteq> None) = True"}
  val _ = check @{thm Replay.l49} @{prop "((None::nat option) = None) = True"}
  val _ = check @{thm Replay.l50} @{prop "(if Some (5::nat) = None then [] else [the (Some 5)]) = [5::nat]"}
  val _ = check @{thm Replay.l51} @{prop "(if (None::nat option) = None then [] else [the None]) = ([]::nat list)"}
  val _ = check @{thm Replay.l52} @{prop "the (Some (6::nat)) = 6"}
  val _ = check @{thm Replay.l53} @{prop "(if Some (4::nat) = None then Some 5 else Some 4) = Some (4::nat)"}
  val _ = check @{thm Replay.l54} @{prop "(if (None::nat option) = None then Some 5 else None) = Some (5::nat)"}
  val _ = check @{thm Replay.l55} @{prop "(if (None::nat option) = None then True else (\<lambda>x::nat. x < 2) (the None)) = True"}
  val _ = check @{thm Replay.l56} @{prop "(if Some (3::nat) = None then False else (\<lambda>x::nat. x < 2) (the (Some 3))) = False"}
  val _ = check @{thm Replay.l57} @{prop "map_option (\<lambda>x::nat. x + 2) (Some 3) = Some 5"}
  val _ = check @{thm Replay.l58} @{prop "map (\<lambda>x::nat. x) [1,2] = [1,2]"}
  val _ = check @{thm Replay.l59} @{prop "map the (filter (\<lambda>v. v \<noteq> None) (map (\<lambda>x::nat. Some x) [1,2])) = [1,2]"}
  val _ = check @{thm Replay.l60} @{prop "foldr (\<lambda>x::nat. \<lambda>xs::nat list. x # xs) [1,2] [3] = [1,2,3]"}
  val _ = check @{thm Replay.l61} @{prop "map (\<lambda>xs::nat list. rev xs) [[1,2],[3]] = [[2,1],[3]]"}
  val _ = check @{thm Replay.l62} @{prop "map (\<lambda>xs::nat list. length xs) [[1,2],[3]] = [2,1]"}
  val _ = check @{thm Replay.l63} @{prop "map (\<lambda>xs::nat list. map (\<lambda>x. x+1) xs) [[1,2]] = [[2,3]]"}
  val _ = check @{thm Replay.l64} @{prop "[1,2::nat] ! 1 = 2"}
  val _ = check @{thm Replay.l65} @{prop "rev [1,2::nat] @ [3] = [2,1,3]"}
  val _ = check @{thm Replay.l66} @{prop "(if Some (4::nat) = None then None else (\<lambda>x::nat. Some (x+1)) (the (Some 4))) = Some 5"}
  val _ = check @{thm Replay.l67} @{prop "Some (3::nat) = Some 3"}
  val _ = check @{thm Replay.l68} @{prop "(let zs = filter (\<lambda>v. v \<noteq> None) (map (\<lambda>v::nat option. v) [None,Some 3,Some 4]) in if zs = [] then None else hd zs) = Some 3"}
  val _ = check @{thm Replay.l69} @{prop "map (\<lambda>zs::nat list list. concat zs) [[[1],[2]]] = [[1,2]]"}
  val _ = check @{thm Replay.l70} @{prop "map (case_prod (\<lambda>n::nat. \<lambda>b::bool. (b,n))) (zip [1,2,3] [True,False]) = [(True,1),(False,2)]"}
  val _ = check @{thm Replay.l71} @{prop "map (case_prod (\<lambda>n::nat. \<lambda>m::nat. n-m)) (zip [9,2] [5,4,8]) = [4,0]"}
end
\<close>
end
