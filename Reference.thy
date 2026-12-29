theory Reference imports Replay begin
unbundle bit_operations_syntax
ML \<open>
local
  fun check th expected =
    if Logic.unvarify_types_global (Thm.prop_of th) aconv expected then ()
    else error ("statement mismatch: " ^ fst (Thm.get_name_hint th))
in
  val _ = check @{thm Replay.l0} @{prop "ALL a b::nat. a + b = b + a"}
  val _ = check @{thm Replay.l1} @{prop "ALL n::nat. ALL a::nat. a<n --> (ALL b::nat. b<n --> a mod b = a mod b)"}
  val _ = check @{thm Replay.l2} @{prop "ALL n::nat. ALL a::nat. a<n --> (ALL b::nat. b<n --> (a*b) mod n = (a*b) mod n)"}
  val _ = check @{thm Replay.l3} @{prop "ALL n::nat. ALL a::nat. a<n --> (ALL b::nat. b<n --> ((a <= b) = (a <= b)))"}
  val _ = check @{thm Replay.l4} @{prop "ALL n::nat. ALL a::nat. a<n --> (ALL b::nat. b<n --> ((a < b) = (a < b)))"}
  val _ = check @{thm Replay.l5} @{prop "ALL n::nat. ALL a::nat. a<n --> (ALL b::nat. b<n --> (a+b) mod n = (a+b) mod n)"}
  val _ = check @{thm Replay.l6} @{prop "ALL i::nat. i<100 --> i+0=i"}
  val _ = check @{thm Replay.l7} @{prop "ALL i::nat. i<100 --> i+0=i"}
  val _ = check @{thm Replay.l8} @{prop "ALL i::nat. i<150 --> i+0=i"}
  val _ = check @{thm Replay.l9} @{prop "ALL p q r::bool. p --> q --> r --> (p & q) & q & r & p"}
  val _ = check @{thm Replay.l10} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l11} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l12} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l13} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l14} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l15} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l16} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l17} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l18} @{prop "ALL P::bool. P --> P"}
  val _ = check @{thm Replay.l19} @{prop "ALL x y::nat. x+y>10 --> x<5 --> y<5 --> False"}
  val _ = check @{thm Replay.l20} @{prop "ALL a b c d e::int. 2*a+b+c+d+e=4 --> a+2*b+c+d+e=5 --> a+b+2*c+d+e=6 --> a+b+c+2*d+e=7 --> a+b+c+d+2*e=8 --> e=3"}
  val _ = check @{thm Replay.l21} @{prop "ALL a b c d e::int. 2*a+b+c+d+e=4 --> a+2*b+c+d+e=5 --> a+b+2*c+d+e=6 --> a+b+c+2*d+e=7 --> (a+b+c+d+2*e=8 | e=3) --> e=3"}
  val _ = check @{thm Replay.l22} @{prop "ALL x::int. x>0 --> (x-2 <= x div 3 + x div 2 + x div 2 & x div 3 + x div 4 + x div 5 <= x)"}
  val _ = check @{thm Replay.l23} @{prop "ALL x::int. 0 <= 2*x+1 --> 2*x+1 <= 0 --> False"}
  val _ = check @{thm Replay.l24} @{prop "ALL x y::nat. x+y>10 --> 2*x<11 --> y<5 --> False"}
  val _ = check @{thm Replay.l25} @{prop "ALL x y::nat. 2*x+4*y=5 --> False"}
  val _ = check @{thm Replay.l26} @{prop "ALL x y::nat. 6*x+7*y=5 --> False"}
  val _ = check @{thm Replay.l27} @{prop "ALL x y z::nat. x-y-z=0 --> x>y+z --> False"}
  val _ = check @{thm Replay.l28} @{prop "ALL x y::nat. x div 2 - y div 3 < 1 --> 3*x >= 2*y+4 --> False"}
  val _ = check @{thm Replay.l29} @{prop "ALL x::nat. 1 < (1 + int (x+1) + 2) div 2"}
  val _ = check @{thm Replay.l30} @{prop "ALL x::nat. 10000 dvd x --> (~ 100 dvd x) --> False"}
  val _ = check @{thm Replay.l31} @{prop "ALL x::nat. x mod 1024 - x mod 2048 = 0"}
  val _ = check @{thm Replay.l32} @{prop "ALL x y::nat. x<y --> x<=y"}
  val _ = check @{thm Replay.l33} @{prop "ALL x y::nat. x*y-0=y*x"}
  val _ = check @{thm Replay.l34} @{prop "ALL x::nat. max x x=x"}
  val _ = check @{thm Replay.l35} @{prop "ALL x::int. (-x) mod 3 >= 0"}
  val _ = check @{thm Replay.l36} @{prop "ALL n::nat. Suc n ~= 0"}
  val _ = check @{thm Replay.l37} @{prop "ALL p q::bool. p & q --> q & p"}
  val _ = check @{thm Replay.l38} @{prop "ALL P::nat => bool. (ALL n. P n) --> P 0"}
  val _ = check @{thm Replay.l39} @{prop "(\<lambda>x::nat. x) = (\<lambda>y. y)"}
  val _ = check @{thm Replay.l40} @{prop "ALL p q::bool. p --> p | q"}
  val _ = check @{thm Replay.l41} @{prop "ALL P::nat => bool. ALL n. P n --> (EX x. P x)"}
  val _ = check @{thm Replay.l42} @{prop "ALL p q::bool. (p | q) --> q | p"}
  val _ = check @{thm Replay.l43} @{prop "ALL f::nat => nat. ALL a. EX b. b = f a"}
  val _ = check @{thm Replay.l44} @{prop "ALL a b::bool. (a & b) = (b & a)"}
  val _ = check @{thm Replay.l45} @{prop "ALL a::bool. (a | ~ a) = True"}
  val _ = check @{thm Replay.l46} @{prop "ALL xs ys::nat list. length (xs @ ys) = length xs + length ys"}
  val _ = check @{thm Replay.l47} @{prop "ALL xs::nat list. xs @ [] = xs"}
  val _ = check @{thm Replay.l48} @{prop "ALL n::nat. length [n] = 1"}
  val _ = check @{thm Replay.l49} @{prop "ALL xs::nat list. rev (rev xs) = xs"}
  val _ = check @{thm Replay.l50} @{prop "ALL n::nat. n^2 = n*n"}
  val _ = check @{thm Replay.l51} @{prop "ALL n::nat. Some n ~= None"}
  val _ = check @{thm Replay.l52} @{prop "ALL n::nat. (n+n)+(n+n) = n+n+(n+n)"}
  val _ = check @{thm Replay.l53} @{prop "ALL n::nat. n=n"}
  val _ = check @{thm Replay.l54} @{prop "ALL A::'a0 set. ALL x. x \<in> A --> x=x"}
  val _ = check @{thm Replay.l55} @{prop "ALL A::'a0 set. ALL x. x \<in> A --> (EX y. y \<in> A & y=x)"}
  val _ = check @{thm Replay.l56} @{prop "ALL A::'a0 set. ALL x. x \<in> A --> (ALL B::'a2 set. ALL y. y \<in> B --> (x=x & y=y))"}
  val _ = check @{thm Replay.l57} @{prop "~ (ALL A::'a0 set. EX x. x \<in> A & True)"}
  val _ = check @{thm Replay.l58} @{prop "ALL A::'a0 set. ALL xs. xs \<in> lists A --> xs @ [] = xs"}
  val _ = check @{thm Replay.l59} @{prop "ALL A::'a0 set. ALL B::'a1 set. ALL f. f \<in> {g. ALL x. if x \<in> A then g x \<in> B else g x = undefined} --> (ALL a. a \<in> A --> (EX b. b \<in> B & b = f a))"}
  val _ = check @{thm Replay.l60} @{prop "ALL n::nat. n < 3 --> n = 0 | n = 1 | n = 2"}
  val _ = check @{thm Replay.l61} @{prop "(0::nat) ~= 1"}
  val _ = check @{thm Replay.l62} @{prop "ALL x::nat. ALL a b::bridge_data0. BridgeC0_0 x ~= BridgeC0_1 a b"}
  val _ = check @{thm Replay.l63} @{prop "ALL x y::nat. BridgeC0_0 x = BridgeC0_0 y --> x = y"}
  val _ = check @{thm Replay.l64} @{prop "ALL p::bridge_data1. BridgeC1_0 (bridge_field1_0 p) (bridge_field1_1 p) = p"}
  val _ = check @{thm Replay.l65} @{prop "ALL a b::nat. bridge_field1_0 (BridgeC1_0 a b) = a"}
  val _ = check @{thm Replay.l66} @{prop "ALL f::nat => nat. ALL a b. a = b --> f a = f b"}
  val _ = check @{thm Replay.l67} @{prop "ALL p q::bool. (p --> q) --> (q --> p) --> (p = q)"}
  val _ = check @{thm Replay.l68} @{prop "ALL a b::nat. a = b --> b = a"}
  val _ = check @{thm Replay.l69} @{prop "ALL a b c::nat. a = b --> b = c --> a = c"}
  val _ = check @{thm Replay.l70} @{prop "ALL a b::nat. (((a=b) = True) = (a=b))"}
  val _ = check @{thm Replay.l71} @{prop "ALL p::bool. ALL n::nat. (if p then n else n) = n"}
  val _ = check @{thm Replay.l72} @{prop "ALL p::bool. ALL n::nat. (if p then n else n) = n"}
  val _ = check @{thm Replay.l73} @{prop "((255::nat) mod 2^8 + 1 mod 2^8) mod 2^8 = 0"}
  val _ = check @{thm Replay.l74} @{prop "ALL p::nat * bool. (fst p, snd p) = p"}
  val _ = check @{thm Replay.l75} @{prop "ALL n::nat. n < 2^8 --> (n + 0 mod 2^8) mod 2^8 = n"}
  val _ = check @{thm Replay.l76} @{prop "ALL n::nat. n < 2^8 --> (n * (1 mod 2^8)) mod 2^8 = n"}
  val _ = check @{thm Replay.l77} @{prop "ALL n::nat. n < 2^8 --> (n + 2^8 - n) mod 2^8 = 0 mod 2^8"}
  val _ = check @{thm Replay.l78} @{prop "ALL n::nat. (if n = 0 then 1 else 1 :: nat) = 1"}
  val _ = check @{thm Replay.l79} @{prop "ALL n::nat. nat (int n) = n"}
  val _ = check @{thm Replay.l80} @{prop "nat (-3) = 0"}
  val _ = check @{thm Replay.l81} @{prop "sgn (-2) * ((5::int) div abs (-2)) = -2"}
  val _ = check @{thm Replay.l82} @{prop "(-5::int) mod abs (-2) = 1"}
  val _ = check @{thm Replay.l83} @{prop "(5::int) div (-2) = -3"}
  val _ = check @{thm Replay.l84} @{prop "(5::int) mod (-2) = -1"}
  val _ = check @{thm Replay.l85} @{prop "(-2::int)^3 = -8"}
  val _ = check @{thm Replay.l86} @{prop "ALL x::int. sgn 0 * (x div abs 0) = 0"}
  val _ = check @{thm Replay.l87} @{prop "ALL x::int. x mod abs 0 = x"}
  val bound = @{prop "ALL n a b :: nat. (int b)^(n+1) + int (n+1) * (int b)^(n+1-1) * (int a - int b) <= (int b + (int a - int b))^(n+1) --> (n+1)*a*b^n <= a^(n+1) + n*b*b^n"}
  val _ = check @{thm Replay.l88} bound
  val _ = check @{thm Replay.l89} bound
  val _ = check @{thm Replay.l90} @{prop "sgn (-7) * sgn 3 * (abs (-7) div abs 3) = (-2::int)"}
  val _ = check @{thm Replay.l91} @{prop "sgn (-7) * (abs (-7) mod abs 3) = (-1::int)"}
  val _ = check @{thm Replay.l92} @{prop "sgn 7 * (abs 7 mod abs 0) = (7::int)"}
  val _ = check @{thm Replay.l93} @{prop "nat (abs (-7)) = 7"}
  val _ = check @{thm Replay.l94} @{prop "min (3::int) (-1) = -1"}
  val _ = check @{thm Replay.l95} @{prop "max (-2::int) (-1) = -1"}
  val _ = check @{thm Replay.l96} @{prop "min (4::nat) 2 = 2"}
  val _ = check @{thm Replay.l97} @{prop "max (4::nat) 2 = 4"}
  val _ = check @{thm Replay.l98} @{prop "ALL x::int. (x = x) = True"}
  val _ = check @{thm Replay.l99} @{prop "ALL x::int. (x < x) = False"}
  val _ = check @{thm Replay.l100} @{prop "(3::rat) * 2 = 6"}
  val _ = check @{thm Replay.l101} @{prop "(3::rat) + 2 = 5"}
  val _ = check @{thm Replay.l102} @{prop "(3::rat) - 2 = 1"}
  val _ = check @{thm Replay.l103} @{prop "(6::rat) / 2 = 3"}
  val _ = check @{thm Replay.l104} @{prop "ALL x::rat. x = 3 * 2 --> x = 6"}
  val _ = check @{thm Replay.l105} @{prop "(let u = (128::nat) mod 2^8; m = (2::nat)^8 in if 2*u < m then int u else int u - int m) = -128"}
  val _ = check @{thm Replay.l106} @{prop "(2 * ((0::nat) mod 2^0) >= 2^0) = False"}
  val _ = check @{thm Replay.l107} @{prop "(((5::nat) mod 2^3) div 2^2 mod 2 = 1) = True"}
  val _ = check @{thm Replay.l108} @{prop "((3::nat) < 3 & ((5::nat) mod 2^3) div 2^((3::nat)-1-3) mod 2 = 1) = False"}
  val _ = check @{thm Replay.l109} @{prop "nat ((let u = (15::nat) mod 2^4; m = (2::nat)^4 in if 2*u < m then int u else int u - int m) mod 2^8) = 255 mod 2^8"}
  val _ = check @{thm Replay.l110} @{prop "(15::nat) mod 2^4 mod 2^8 = 15 mod 2^8"}
  val _ = check @{thm Replay.l111} @{prop "(15::nat) mod 2^4 mod 2^2 = 3 mod 2^2"}
  val _ = check @{thm Replay.l112} @{prop "(13::nat) mod 2^4 div 2^1 mod 2^2 = 2 mod 2^2"}
  val _ = check @{thm Replay.l113} @{prop "nat ((-2::int) mod 2^4) = 14 mod 2^4"}
  val _ = check @{thm Replay.l114} @{prop "ALL w v::nat. v < 2^w --> v = v"}
  val _ = check @{thm Replay.l115} @{prop "map (\<lambda>x::nat. x+1) [1,2] = [2,3]"}
  val _ = check @{thm Replay.l116} @{prop "map (\<lambda>x::nat. x+1) [] = []"}
  val _ = check @{thm Replay.l117} @{prop "map (\<lambda>x::nat. x+1) [1,2] = [2,3]"}
  val _ = check @{thm Replay.l118} @{prop "ALL n::nat. ALL xs::nat list. length xs = n --> length xs = n"}
  val _ = check @{thm Replay.l119} @{prop "ALL n::nat. ALL xs::nat list. length xs = n --> (EX ys::nat list. length ys = n & ys = xs)"}
  val _ = check @{thm Replay.l120} @{prop "(if 2 < length [1,2::nat] then Some ([1,2::nat] ! 2) else None) = None"}
  val _ = check @{thm Replay.l121} @{prop "[1,2::nat] ! 1 = 2"}
  val _ = check @{thm Replay.l122} @{prop "list_update [1,2::nat] 1 (Suc ([1,2] ! 1)) = [1,3]"}
  val _ = check @{thm Replay.l123} @{prop "list_update [1,2::nat] 3 (Suc ([1,2] ! 3)) = [1,2]"}
  val _ = check @{thm Replay.l124} @{prop "drop 1 (take 5 [1,2,3::nat]) = [2,3]"}
  val _ = check @{thm Replay.l125} @{prop "ALL xs::nat list. length (xs @ [3]) = length xs + 1"}
  val _ = check @{thm Replay.l126} @{prop "length [12354,128512::nat] = 2"}
  val _ = check @{thm Replay.l127} @{prop "[101,769::nat] ~= [233]"}
  val _ = check @{thm Replay.l128} @{prop "[12354::nat] @ [128512] = [12354,128512]"}
  val _ = check @{thm Replay.l129} @{prop "(([]::nat list) = []) = True"}
  val _ = check @{thm Replay.l130} @{prop "([128512::nat] = [12354]) = False"}
  val _ = check @{thm Replay.l131} @{prop "ALL s::nat list. s \<in> lists {c::nat. c < 55296 | (57344 <= c & c < 1114112)} --> s @ [] = s"}
  val _ = check @{thm Replay.l132} @{prop "ALL c::nat. c \<in> {v::nat. v < 55296 | (57344 <= v & v < 1114112)} --> c = c"}
  val _ = check @{thm Replay.l133} @{prop "[97,98,99::nat] @ [100,101,102] = [97,98,99,100,101,102]"}
  val _ = check @{thm Replay.l134} @{prop "True"}
  val _ = check @{thm Replay.l135} @{prop "ALL n i::nat. i < n --> i < n"}
  val _ = check @{thm Replay.l136} @{prop "~ (EX i::nat. i < 0 & True)"}
  val _ = check @{thm Replay.l137} @{prop "ALL p::nat => bool. ALL x::nat. p x --> (ALL y::nat. p y --> x = y --> x = y)"}
  val _ = check @{thm Replay.l138} @{prop "ALL n i::nat. i < n & i ~= 0 --> i < n"}
  val _ = check @{thm Replay.l139} @{prop "ALL n::nat. 0 < n --> (0::nat) = 0"}
  val _ = check @{thm Replay.l140} @{prop "ALL n i::nat. i < n & 0 < i --> 0 < i"}
  val _ = check @{thm Replay.l141} @{prop "ALL n i::nat. i < n --> (EX j::nat. j < n & j = i)"}
  val _ = check @{thm Replay.l142} @{prop "ALL x::int. x < 0 & x > 0 --> False"}
  val _ = check @{thm Replay.l143} @{prop "ALL x y::int. x < y --> (ALL z::int. y <= z & z <= x --> False)"}
  val _ = check @{thm Replay.l144} @{prop "ALL n a::nat. a < n --> (ALL b::nat. b < n --> a = b --> a = b)"}
  val congr = @{prop "ALL n a::nat. a < n --> (ALL b::nat. b < n --> (ALL f::nat => nat. (ALL z. if z < n then True else f z = undefined) --> a = b --> f a = f b))"}
  val _ = check @{thm Replay.l145} congr
  val _ = check @{thm Replay.l146} congr
  val _ = check @{thm Replay.l147} @{prop "ALL n a::nat. a < n --> (ALL f::nat => nat. (ALL z. if z < n+1 then True else f z = undefined) --> f (Suc a) = (if a+1 < n+1 then f (a+1) else 0))"}
  val _ = check @{thm Replay.l148} @{prop "ALL n i::nat. i < n --> (ALL f::nat => nat. (ALL z. if z < n then True else f z = undefined) --> min i (n-1) < n --> f (min i (n-1)) = f i)"}
  val _ = check @{thm Replay.l149} @{prop "ALL f::nat => nat. (ALL i. f i < i+1) --> (ALL n. f n < n+1)"}
  val _ = check @{thm Replay.l150} @{prop "ALL f::nat => nat. (ALL i. if i < 0 then True else f i = undefined) --> (ALL g::nat => nat. (ALL i. if i < 0 then True else g i = undefined) --> f = g)"}
  val _ = check @{thm Replay.l151} @{prop "(\<lambda>i::nat. if i < 2 then i else undefined) = (\<lambda>i::nat. if i < 2 then i else undefined)"}
  val _ = check @{thm Replay.l152} @{prop "ALL x y::nat. (x AND y, x OR y, x XOR y, x * 2^y, x div 2^y) = (x AND y, x OR y, x XOR y, x * 2^y, x div 2^y)"}
  val _ = check @{thm Replay.l153} @{prop "ALL x::nat. x < 2^4 --> (ALL y::nat. y < 2^4 --> (x AND y, x OR y, x XOR y, 2^4 - 1 - x, (2^4 - y) mod 2^4, x = y) = (x AND y, x OR y, x XOR y, 2^4 - 1 - x, (2^4 - y) mod 2^4, x = y))"}
  val _ = check @{thm Replay.l154} @{prop "(((3 mod 2^4) * 2^(5 mod 2^3)) mod 2^4, (12 mod 2^4) div 2^(2 mod 2^3), ((9 mod 2^4) * 2^1) mod 2^4, (15 mod 2^4) div 2^4) = (0::nat,3::nat,2::nat,0::nat)"}
  val _ = check @{thm Replay.l155} @{prop "ALL n::nat. ALL p::nat * nat. fst p < n & snd p < 2^5 --> fst p < n"}
  val _ = check @{thm Replay.l156} @{prop "ALL n::nat. ALL xs::(nat * nat) option list. (ALL o1. o1 \<in> set xs --> (ALL p. o1 = Some p --> fst p < n)) --> rev (rev xs) = xs"}
  val _ = check @{thm Replay.l157} @{prop "ALL p::nat * nat. snd p < 0 --> False"}
  val _ = check @{thm Replay.l158} @{prop "ALL n::nat. ALL xs::nat list. (ALL z. z \<in> set xs --> z < 2^n) & length xs = 3 --> length xs = 3"}
  val _ = check @{thm Replay.l159} @{prop "ALL n::nat. ([]::nat list) = []"}
  val _ = check @{thm Replay.l160} @{prop "ALL n x::nat. x < n --> (ALL xs::nat list. (ALL y. y \<in> set xs --> y < n) --> ((x \<in> set (rev xs)) = (x \<in> set xs)))"}
  val _ = check @{thm Replay.l161} @{prop "ALL A::'a0 set. ALL x::'a0. x \<in> A --> (ALL xs::'a0 list. xs \<in> lists A --> ((x \<in> set xs) = (x \<in> set xs)))"}
  val _ = check @{thm Replay.l162} @{prop "ALL n::nat. ~ (n \<in> set [])"}
  val _ = check @{thm Replay.l163} @{prop "((255 mod 2^8 + 1 mod 2^8) mod 2^8::nat) = 0 mod 2^8"}
  val _ = check @{thm Replay.l164} @{prop "((0 mod 2^16 + 2^16 - 1 mod 2^16) mod 2^16::nat) = 65535 mod 2^16"}
  val _ = check @{thm Replay.l165} @{prop "nat ((let u = ((2^8 - 1 mod 2^8) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = (2^32 - 1 mod 2^32) mod 2^32"}
  val _ = check @{thm Replay.l166} @{prop "(let u = ((127 mod 2^8 + 1 mod 2^8) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) < (let u = (0 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m)"}
  val _ = check @{thm Replay.l167} @{prop "ALL x::nat. x < 2^64 --> x < 2^64"}
  val _ = check @{thm Replay.l168} @{prop "((((300 mod 2^32) * (2 mod 2^32)) mod 2^32) mod 2^8::nat) = 88 mod 2^8"}
  val _ = check @{thm Replay.l169} @{prop "nat (abs (let u = (2^7::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m)) mod 2^8 = 2^7"}
  val _ = check @{thm Replay.l170} @{prop "nat (abs (let u = (2^15::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m)) mod 2^16 = 2^15"}
  val _ = check @{thm Replay.l171} @{prop "nat (abs (let u = (2^31::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m)) mod 2^32 = 2^31"}
  val _ = check @{thm Replay.l172} @{prop "nat (abs (let u = (2^63::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m)) mod 2^64 = 2^63"}
  val _ = check @{thm Replay.l173} @{prop "nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16)"}
  val _ = check @{thm Replay.l174} @{prop "nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16)"}
  val _ = check @{thm Replay.l175} @{prop "nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = ((2^32 - 1 mod 2^32) mod 2^32)"}
  val _ = check @{thm Replay.l176} @{prop "nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = ((2^32 - 1 mod 2^32) mod 2^32)"}
  val _ = check @{thm Replay.l177} @{prop "nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 1 mod 2^64) mod 2^64)"}
  val _ = check @{thm Replay.l178} @{prop "nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 1 mod 2^64) mod 2^64)"}
  val _ = check @{thm Replay.l179} @{prop "(nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = ((2^32 - 1 mod 2^32) mod 2^32)) & (nat ((let u = (((2^8 - 2147483649 mod 2^8) mod 2^8)::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 1 mod 2^64) mod 2^64))"}
  val _ = check @{thm Replay.l180} @{prop "nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8)"}
  val _ = check @{thm Replay.l181} @{prop "nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8)"}
  val _ = check @{thm Replay.l182} @{prop "nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = ((2^32 - 1 mod 2^32) mod 2^32)"}
  val _ = check @{thm Replay.l183} @{prop "nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = ((2^32 - 1 mod 2^32) mod 2^32)"}
  val _ = check @{thm Replay.l184} @{prop "nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 1 mod 2^64) mod 2^64)"}
  val _ = check @{thm Replay.l185} @{prop "nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 1 mod 2^64) mod 2^64)"}
  val _ = check @{thm Replay.l186} @{prop "(nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = ((2^32 - 1 mod 2^32) mod 2^32)) & (nat ((let u = (((2^16 - 2147483649 mod 2^16) mod 2^16)::nat); m = (2^16::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 1 mod 2^64) mod 2^64))"}
  val _ = check @{thm Replay.l187} @{prop "nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8)"}
  val _ = check @{thm Replay.l188} @{prop "nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8)"}
  val _ = check @{thm Replay.l189} @{prop "nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16)"}
  val _ = check @{thm Replay.l190} @{prop "nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16)"}
  val _ = check @{thm Replay.l191} @{prop "nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = 2147483647 mod 2^64"}
  val _ = check @{thm Replay.l192} @{prop "nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = 2147483647 mod 2^64"}
  val _ = check @{thm Replay.l193} @{prop "(nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = 2147483647 mod 2^32) & (nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = 2147483647 mod 2^64)"}
  val _ = check @{thm Replay.l194} @{prop "(nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = 2147483647 mod 2^32) & (nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = 2147483647 mod 2^64)"}
  val _ = check @{thm Replay.l195} @{prop "nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8)"}
  val _ = check @{thm Replay.l196} @{prop "nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8)"}
  val _ = check @{thm Replay.l197} @{prop "nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16)"}
  val _ = check @{thm Replay.l198} @{prop "nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16)"}
  val _ = check @{thm Replay.l199} @{prop "nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = 2147483647 mod 2^32"}
  val _ = check @{thm Replay.l200} @{prop "nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = 2147483647 mod 2^32"}
  val _ = check @{thm Replay.l201} @{prop "(nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = 2147483647 mod 2^32 | nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = ((2^32 - 2147483649 mod 2^32) mod 2^32)) & (nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = 2147483647 mod 2^64 | nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 2147483649 mod 2^64) mod 2^64))"}
  val _ = check @{thm Replay.l202} @{prop "(nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8)) & (nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^8::int)) = ((2^8 - 1 mod 2^8) mod 2^8))"}
  val _ = check @{thm Replay.l203} @{prop "(nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16)) & (nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^16::int)) = ((2^16 - 1 mod 2^16) mod 2^16))"}
  val _ = check @{thm Replay.l204} @{prop "(nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = 2147483647 mod 2^32) & (nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^32::int)) = 2147483647 mod 2^32)"}
  val _ = check @{thm Replay.l205} @{prop "(nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = 2147483647 mod 2^64 | nat ((let u = (((2^32 - 2147483649 mod 2^32) mod 2^32)::nat); m = (2^32::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 2147483649 mod 2^64) mod 2^64)) & (nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = 2147483647 mod 2^64 | nat ((let u = (((2^64 - 2147483649 mod 2^64) mod 2^64)::nat); m = (2^64::nat) in if 2*u < m then int u else int u - int m) mod (2^64::int)) = ((2^64 - 2147483649 mod 2^64) mod 2^64))"}
  val _ = check @{thm Replay.l206} @{prop "(ALL x::nat. x < 2^32 --> x < 2^32) & (ALL x::nat. x < 2^64 --> x < 2^64)"}
  val _ = check @{thm Replay.l207} @{prop "((32::nat) = 32 | (32::nat) = 64) & ((64::nat) = 32 | (64::nat) = 64)"}
  val _ = check @{thm Replay.l208} @{prop "(42 mod 2^8::nat) = (42 mod 2^8::nat)"}
  val _ = check @{thm Replay.l209} @{prop "(42 mod 2^16::nat) = (42 mod 2^16::nat)"}
  val _ = check @{thm Replay.l210} @{prop "(42 mod 2^32::nat) = (42 mod 2^32::nat)"}
  val _ = check @{thm Replay.l211} @{prop "(42 mod 2^64::nat) = (42 mod 2^64::nat)"}
  val _ = check @{thm Replay.l212} @{prop "((42 mod 2^32::nat) = (42 mod 2^32::nat)) & ((42 mod 2^64::nat) = (42 mod 2^64::nat))"}
  val _ = check @{thm Replay.l213} @{prop "(42 mod 2^8::nat) = (42 mod 2^8::nat)"}
  val _ = check @{thm Replay.l214} @{prop "(42 mod 2^16::nat) = (42 mod 2^16::nat)"}
  val _ = check @{thm Replay.l215} @{prop "(42 mod 2^32::nat) = (42 mod 2^32::nat)"}
  val _ = check @{thm Replay.l216} @{prop "(42 mod 2^64::nat) = (42 mod 2^64::nat)"}
  val _ = check @{thm Replay.l217} @{prop "((42 mod 2^32::nat) = (42 mod 2^32::nat)) & ((42 mod 2^64::nat) = (42 mod 2^64::nat))"}
  val _ = check @{thm Replay.l218} @{prop "(42 mod 2^8::nat) = (42 mod 2^8::nat)"}
  val _ = check @{thm Replay.l219} @{prop "(42 mod 2^16::nat) = (42 mod 2^16::nat)"}
  val _ = check @{thm Replay.l220} @{prop "(42 mod 2^32::nat) = (42 mod 2^32::nat)"}
  val _ = check @{thm Replay.l221} @{prop "(42 mod 2^64::nat) = (42 mod 2^64::nat)"}
  val _ = check @{thm Replay.l222} @{prop "((42 mod 2^32::nat) = (42 mod 2^32::nat)) & ((42 mod 2^64::nat) = (42 mod 2^64::nat))"}
  val _ = check @{thm Replay.l223} @{prop "((2^8 - (1 mod 2^8::nat)) mod 2^8::nat) = (255 mod 2^8::nat)"}
  val _ = check @{thm Replay.l224} @{prop "((2^8 - (1 mod 2^8::nat)) mod 2^8::nat) = (255 mod 2^8::nat)"}
  val _ = check @{thm Replay.l225} @{prop "((2^16 - (1 mod 2^16::nat)) mod 2^16::nat) = (65535 mod 2^16::nat)"}
  val _ = check @{thm Replay.l226} @{prop "((2^16 - (1 mod 2^16::nat)) mod 2^16::nat) = (65535 mod 2^16::nat)"}
  val _ = check @{thm Replay.l227} @{prop "((2^32 - (1 mod 2^32::nat)) mod 2^32::nat) = (4294967295 mod 2^32::nat)"}
  val _ = check @{thm Replay.l228} @{prop "((2^32 - (1 mod 2^32::nat)) mod 2^32::nat) = (4294967295 mod 2^32::nat)"}
  val _ = check @{thm Replay.l229} @{prop "((2^64 - (1 mod 2^64::nat)) mod 2^64::nat) = (18446744073709551615 mod 2^64::nat)"}
  val _ = check @{thm Replay.l230} @{prop "((2^64 - (1 mod 2^64::nat)) mod 2^64::nat) = (18446744073709551615 mod 2^64::nat)"}
  val _ = check @{thm Replay.l231} @{prop "(((2^32 - (1 mod 2^32::nat)) mod 2^32::nat) = (18446744073709551615 mod 2^32::nat)) & (((2^64 - (1 mod 2^64::nat)) mod 2^64::nat) = (18446744073709551615 mod 2^64::nat))"}
  val _ = check @{thm Replay.l232} @{prop "(((2^32 - (1 mod 2^32::nat)) mod 2^32::nat) = (18446744073709551615 mod 2^32::nat)) & (((2^64 - (1 mod 2^64::nat)) mod 2^64::nat) = (18446744073709551615 mod 2^64::nat))"}
  val _ = check @{thm Replay.l233} @{prop "(42 mod 2^8::nat) = (42 mod 2^8::nat)"}
  val _ = check @{thm Replay.l234} @{prop "(42 mod 2^16::nat) = (42 mod 2^16::nat)"}
  val _ = check @{thm Replay.l235} @{prop "(42 mod 2^32::nat) = (42 mod 2^32::nat)"}
  val _ = check @{thm Replay.l236} @{prop "(42 mod 2^64::nat) = (42 mod 2^64::nat)"}
  val _ = check @{thm Replay.l237} @{prop "((42 mod 2^32::nat) = (42 mod 2^32::nat)) & ((42 mod 2^64::nat) = (42 mod 2^64::nat))"}
  val _ = check @{thm Replay.l238} @{prop "(nat ((sgn (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * sgn (let u = (3 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * (abs (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) div abs (let u = (3 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m))) mod (2^8::int)), nat ((sgn (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * (abs (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod abs (let u = (3 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m))) mod (2^8::int))) = (((2^8 - (2 mod 2^8::nat)) mod 2^8::nat), ((2^8 - (1 mod 2^8::nat)) mod 2^8::nat))"}
  val _ = check @{thm Replay.l239} @{prop "(nat ((sgn (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * sgn (let u = (0 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * (abs (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) div abs (let u = (0 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m))) mod (2^8::int)), nat ((sgn (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) * (abs (let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) mod abs (let u = (0 mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m))) mod (2^8::int))) = ((0 mod 2^8::nat), ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat))"}
  val _ = check @{thm Replay.l240} @{prop "(nat (((let u = ((2^8 - (7 mod 2^8::nat)) mod 2^8::nat); m = (2^8::nat) in if 2*u < m then int u else int u - int m) div 2^(((2^8 - (1 mod 2^8::nat)) mod 2^8::nat) mod 8)) mod (2^8::int)), ((1 mod 2^8::nat) * 2^((9 mod 2^8::nat) mod 8)) mod 2^8, (12 mod 2^8::nat) div 2^((10 mod 2^8::nat) mod 8)) = (((2^8 - (1 mod 2^8::nat)) mod 2^8::nat), (2 mod 2^8::nat), (3 mod 2^8::nat))"}
  val _ = check @{thm Replay.l241} @{prop "ALL x::nat. x < 2^16 --> (ALL y::nat. y < 2^16 --> (x AND y, x OR y, x XOR y, 2^16 - 1 - x) = (x AND y, x OR y, x XOR y, 2^16 - 1 - x))"}
  val _ = check @{thm Replay.l242} @{prop "((13 mod 2^8::nat) div (5 mod 2^8::nat), (13 mod 2^8::nat) mod (5 mod 2^8::nat), (7 mod 2^32::nat) div (0 mod 2^32::nat), (7 mod 2^32::nat) mod (0 mod 2^32::nat)) = ((2 mod 2^8::nat), (3 mod 2^8::nat), (0 mod 2^32::nat), (7 mod 2^32::nat))"}
  val _ = check @{thm Replay.l243} @{prop "(10::nat) mod 3 = 1"}
end
\<close>
end
