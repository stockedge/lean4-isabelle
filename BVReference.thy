theory BVReference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "((2^3 - (0 mod 2^3::nat)) mod 2^3) = (0 mod 2^3::nat)"}
  val _ = check @{thm Replay.l1} @{prop "(2^3 - 1 - (0 mod 2^3::nat)) = ((2^3 - (1 mod 2^3::nat)) mod 2^3)"}
  val _ = check @{thm Replay.l2} @{prop "(nat (abs (let u = ((2^3 - (1 mod 2^3::nat)) mod 2^3); m = (2^3::nat) in if 2*u < m then int u else int u - int m)) mod 2^3) = (1 mod 2^3::nat)"}
  val _ = check @{thm Replay.l3} @{prop "((3 mod 2^3::nat) AND (5 mod 2^3::nat)) = (1 mod 2^3::nat)"}
  val _ = check @{thm Replay.l4} @{prop "((3 mod 2^3::nat) OR (5 mod 2^3::nat)) = (7 mod 2^3::nat)"}
  val _ = check @{thm Replay.l5} @{prop "((3 mod 2^3::nat) XOR (5 mod 2^3::nat)) = (6 mod 2^3::nat)"}
  val _ = check @{thm Replay.l6} @{prop "(((3 mod 2^8::nat) + (5 mod 2^8::nat)) mod 2^8) = (8 mod 2^8::nat)"}
  val _ = check @{thm Replay.l7} @{prop "(((5 mod 2^8::nat) + 2^8 - (3 mod 2^8::nat)) mod 2^8) = (2 mod 2^8::nat)"}
  val _ = check @{thm Replay.l8} @{prop "(((3 mod 2^8::nat) * (5 mod 2^8::nat)) mod 2^8) = (15 mod 2^8::nat)"}
  val _ = check @{thm Replay.l9} @{prop "((13 mod 2^8::nat) div (5 mod 2^8::nat)) = (2 mod 2^8::nat)"}
  val _ = check @{thm Replay.l10} @{prop "((13 mod 2^8::nat) mod (5 mod 2^8::nat)) = (3 mod 2^8::nat)"}
  val _ = check @{thm Replay.l11} @{prop "((13 mod 2^8::nat) div (5 mod 2^8::nat)) = (2 mod 2^8::nat)"}
  val _ = check @{thm Replay.l12} @{prop "((13 mod 2^8::nat) mod (5 mod 2^8::nat)) = (3 mod 2^8::nat)"}
  val _ = check @{thm Replay.l13} @{prop "(if (5 mod 2^8::nat)=0 then 2^8-1 else (13 mod 2^8::nat) div (5 mod 2^8::nat)) = (2 mod 2^8::nat)"}
  val _ = check @{thm Replay.l14} @{prop "(nat (((let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (let u = (5 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m)) mod (2^8::int))) = (3 mod 2^8::nat)"}
  val _ = check @{thm Replay.l15} @{prop "(nat ((sgn (let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * (abs (let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod abs (let u = (5 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m))) mod (2^8::int))) = (3 mod 2^8::nat)"}
  val _ = check @{thm Replay.l16} @{prop "(nat ((sgn (let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * sgn (let u = (5 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * (abs (let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) div abs (let u = (5 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m))) mod (2^8::int))) = (2 mod 2^8::nat)"}
  val _ = check @{thm Replay.l17} @{prop "(nat ((if (5 mod 2^8::nat)=0 then (if (let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m)<0 then 1 else -1) else sgn (let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * sgn (let u = (5 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * (abs (let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) div abs (let u = (5 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m))) mod (2^8::int))) = (2 mod 2^8::nat)"}
  val _ = check @{thm Replay.l18} @{prop "(((13 mod 2^8::nat) div 2^(0) mod 2 = 1)) = True"}
  val _ = check @{thm Replay.l19} @{prop "(0 < (8::nat) & ((13 mod 2^8::nat) div 2^(8-1-0) mod 2 = 1)) = False"}
  val _ = check @{thm Replay.l20} @{prop "(length (takeWhile (\<lambda>k. ~ ((13 mod 2^8::nat) div 2^(k) mod 2 = 1)) (rev [0,1,2,3,4,5,6,7]))) = (4 mod 2^8::nat)"}
  val _ = check @{thm Replay.l21} @{prop "(length (filter (\<lambda>k. ((13 mod 2^8::nat) div 2^(k) mod 2 = 1)) [0,1,2,3,4,5,6,7])) = (3 mod 2^8::nat)"}
  val _ = check @{thm Replay.l22} @{prop "(((13 mod 2^8::nat) div 2^(0) mod 2 = 1)) = True"}
  val _ = check @{thm Replay.l23} @{prop "(((13 mod 2^8::nat) * 2^1) mod 2^8) = (26 mod 2^8::nat)"}
  val _ = check @{thm Replay.l24} @{prop "((13 mod 2^8::nat) div 2^1) = (6 mod 2^8::nat)"}
  val _ = check @{thm Replay.l25} @{prop "(nat (((let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) div 2^1) mod (2^8::int))) = (6 mod 2^8::nat)"}
  val _ = check @{thm Replay.l26} @{prop "(((13 mod 2^8::nat) * 2^1) mod 2^8) = (26 mod 2^8::nat)"}
  val _ = check @{thm Replay.l27} @{prop "(((13 mod 2^8::nat) * 2^(1 mod 2^3::nat)) mod 2^8) = (26 mod 2^8::nat)"}
  val _ = check @{thm Replay.l28} @{prop "((13 mod 2^8::nat) div 2^1) = (6 mod 2^8::nat)"}
  val _ = check @{thm Replay.l29} @{prop "((13 mod 2^8::nat) div 2^(1 mod 2^3::nat)) = (6 mod 2^8::nat)"}
  val _ = check @{thm Replay.l30} @{prop "(((13 mod 2^8::nat) * 2^(1 mod 8)) mod 2^8 + (13 mod 2^8::nat) div 2^(8-(1 mod 8))) = (26 mod 2^8::nat)"}
  val _ = check @{thm Replay.l31} @{prop "(((13 mod 2^8::nat) * 2^(8 - (1 mod 8))) mod 2^8 + (13 mod 2^8::nat) div 2^(8-(8 - (1 mod 8)))) = (134 mod 2^8::nat)"}
  val _ = check @{thm Replay.l32} @{prop "((1 mod 2^4::nat) * 2^4 + (1 mod 2^4::nat)) = (17 mod 2^8::nat)"}
  val _ = check @{thm Replay.l33} @{prop "((13 mod 2^8::nat)) = 13"}
  val _ = check @{thm Replay.l34} @{prop "((let u = (13 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m)) = 13"}
  val _ = check @{thm Replay.l35} @{prop "(nat ((13) mod (2^8::int))) = (13 mod 2^8::nat)"}
  val _ = check @{thm Replay.l36} @{prop "((13 mod 2^8::nat)) = (13 mod 2^8::nat)"}
  val _ = check @{thm Replay.l37} @{prop "((13 mod 2^8::nat) = (12 mod 2^8::nat)) = False"}
  val _ = check @{thm Replay.l38} @{prop "(~ ((13 mod 2^8::nat) = (12 mod 2^8::nat))) = True"}
  val _ = check @{thm Replay.l39} @{prop "((12 mod 2^8::nat) < (13 mod 2^8::nat)) = True"}
  val _ = check @{thm Replay.l40} @{prop "((12 mod 2^8::nat) <= (13 mod 2^8::nat)) = True"}
  val _ = check @{thm Replay.l41} @{prop "((let u = ((2^8 - (1 mod 2^8::nat)) mod 2^8); m = (2^8::nat) in if 2*u < m then int u else int u - int m) < (let u = (0 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m)) = True"}
  val _ = check @{thm Replay.l42} @{prop "((let u = ((2^8 - (1 mod 2^8::nat)) mod 2^8); m = (2^8::nat) in if 2*u < m then int u else int u - int m) <= (let u = (0 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m)) = True"}
  val _ = check @{thm Replay.l43} @{prop "((1 mod 2^2::nat)) = (1 mod 2^4::nat)"}
  val _ = check @{thm Replay.l44} @{prop "((13 mod 2^8::nat) * 2^1) = (26 mod 2^9::nat)"}
  val _ = check @{thm Replay.l45} @{prop "((13 mod 2^8::nat) div 2^1 mod 2^1) = (0 mod 2^1::nat)"}
  val _ = check @{thm Replay.l46} @{prop "((1 mod 2^1::nat) * ((2^(1*8) - 1) div (2^1 - 1))) = (255 mod 2^8::nat)"}
  val _ = check @{thm Replay.l47} @{prop "((13 mod 2^8::nat) mod 2^4) = (13 mod 2^4::nat)"}
  val _ = check @{thm Replay.l48} @{prop "((15 mod 2^4::nat) mod 2^8) = (15 mod 2^8::nat)"}
  val _ = check @{thm Replay.l49} @{prop "(nat (((let u = (15 mod 2^4::nat); m = (2^4::nat) in if 2*u < m then int u else int u - int m)) mod (2^8::int))) = (255 mod 2^8::nat)"}
  val _ = check @{thm Replay.l50} @{prop "(2^8 - 1) = (255 mod 2^8::nat)"}
  val _ = check @{thm Replay.l51} @{prop "(3) = (3 mod 2^8::nat)"}
  val _ = check @{thm Replay.l52} @{prop "((3 mod 2^8::nat)) = 3"}
end
\<close>
end
