theory HistoryReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "hd (rec_list [([],[])] (\<lambda>a xs prev. (case xs of [] \<Rightarrow> ([a],[]) | b # ys \<Rightarrow> (a # fst (prev ! 1), b # snd (prev ! 1))) # prev) [1,2,3,4,5::nat]) = ([1,3,5],[2,4])"}
  val _ = check @{thm Replay.l1} @{prop "hd (rec_nat [0] (\<lambda>n prev. (case n of 0 \<Rightarrow> 1 | Suc k \<Rightarrow> prev ! 0 + prev ! 1) # prev) (Suc (Suc (Suc 0)))) = (2::nat)"}
  val _ = check @{thm Replay.l2} @{prop "ALL s::nat. hd (rec_nat [s] (\<lambda>n prev. (case n of 0 \<Rightarrow> 2 | Suc k \<Rightarrow> (case k of 0 \<Rightarrow> 3 | Suc j \<Rightarrow> prev ! 0 + 10 * (prev ! 1) + 100 * (prev ! 2))) # prev) (Suc (Suc (Suc 0)))) = 3 + 10 * 2 + 100 * s"}
end
\<close>
end
