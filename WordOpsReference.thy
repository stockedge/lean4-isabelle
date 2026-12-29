theory WordOpsReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "(2::nat)^(0-1) mod 2^0 = 0"}
  val _ = check @{thm Replay.l1} @{prop "(2::nat)^(4-1) - 1 = 7"}
  val _ = check @{thm Replay.l2} @{prop "(2::nat)^4 mod 2^4 = 0"}
  val _ = check @{thm Replay.l3} @{prop "(if True then (1::nat) else 0) = 1"}
  val _ = check @{thm Replay.l4} @{prop "min (19::nat) (2^4-1) = 15"}
  val _ = check @{thm Replay.l5} @{prop "(if True then (2::nat)^4 - 1 else 0) = 15"}
  val _ = check @{thm Replay.l6} @{prop "(if True then (2::nat)^4 else 0) + 3 mod 2^4 = 19"}
  val _ = check @{thm Replay.l7} @{prop "2 * ((3::nat) mod 2^4) + (if True then 1 else 0) = 7"}
  val _ = check @{thm Replay.l8} @{prop "(2 * ((9::nat) mod 2^4) + (if True then 1 else 0)) mod 2^4 = 3"}
  val _ = check @{thm Replay.l9} @{prop "((13::nat) mod 2^4 div 2^1) mod 2^(3-1+1) = 6"}
  val _ = check @{thm Replay.l10} @{prop "nat (((let u = (12::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m) div (2^(1 mod 2^2))) mod 2^4) = 14"}
  val _ = check @{thm Replay.l11} @{prop "(5::nat) = 5"}
  val _ = check @{thm Replay.l12} @{prop "(7::nat) mod 2^4 mod 2^2 = 3"}
  val _ = check @{thm Replay.l13} @{prop "((let u = (8::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m) = -(2^(4-1))) = True"}
  val _ = check @{thm Replay.l14} @{prop "((2::nat)^4 \<le> 15 mod 2^4 + 1 mod 2^4) = True"}
  val _ = check @{thm Replay.l15} @{prop "((0::nat) mod 2^4 < 1 mod 2^4) = True"}
  val _ = check @{thm Replay.l16} @{prop "((2::nat)^4 \<le> (8 mod 2^4) * (2 mod 2^4)) = True"}
  val _ = check @{thm Replay.l17} @{prop "(let v = (let u = (7::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m) + (let u = (1::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m); bound = (2::int)^(4-1) in bound \<le> v \<or> v < -bound) = True"}
  val _ = check @{thm Replay.l18} @{prop "(let v = (let u = (8::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m) - (let u = (1::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m); bound = (2::int)^(4-1) in bound \<le> v \<or> v < -bound) = True"}
  val _ = check @{thm Replay.l19} @{prop "(let v = (let u = (12::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m) * (let u = (3::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m); bound = (2::int)^(4-1) in bound \<le> v \<or> v < -bound) = True"}
  val _ = check @{thm Replay.l20} @{prop "(let v = (let u = (12::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m) * (let u = (2::nat) mod 2^4; m = 2^4::nat in if 2*u < m then int u else int u - int m); bound = (2::int)^(4-1) in bound \<le> v \<or> v < -bound) = False"}
  val _ = check @{thm Replay.l21} @{prop "((let u = (0::nat) mod 2^0; m = 2^0::nat in if 2*u < m then int u else int u - int m) = -(2^(0-1))) = False"}
  val _ = check @{thm Replay.l22} @{prop "foldl (\<lambda>a k. 2*a + (if (13 mod 2^4::nat) div (2^k) mod 2 = 1 then 1 else 0)) (0::nat) [0,1,2,3] = 11"}
  val _ = check @{thm Replay.l23} @{prop "ALL n x::nat. x < n --> (ALL k::nat. x^k mod n = x^k mod n)"}
  val _ = check @{thm Replay.l24} @{prop "ALL w x::nat. x < 2^w --> (ALL k::nat. x^k mod (2^w) = x^k mod (2^w))"}
  val _ = check @{thm Replay.l25} @{prop "((0::nat) mod 2^0)^0 mod 2^0 = 0"}
  val _ = check @{thm Replay.l26} @{prop "((4::nat) mod 5)^3 mod 5 = 4"}
  val _ = check @{thm Replay.l27} @{prop "((5::nat) mod 2^3)^3 mod 2^3 = 5"}
end
\<close>
end
