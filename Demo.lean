theorem swap (p q : Prop) : p ∧ q → q ∧ p := fun h => ⟨h.2,h.1⟩
theorem suc (n : Nat) : n.succ ≠ 0 := Nat.succ_ne_zero n
theorem add (x y : Nat) : x + y = y + x := Nat.add_comm x y
theorem lt (x y : Nat) : x < y → x ≤ y := Nat.le_of_lt
theorem mul (x y : Nat) : x * y - 0 = y * x := by simp [Nat.mul_comm]
theorem mx (x : Nat) : max x x = x := by simp
theorem neg (x : Int) : (-x) % 3 ≥ 0 := by omega
theorem f1 (n : Nat) (a b : Fin n) : (a % b).val = a.val % b.val := by grind
theorem f2 (n : Nat) (a b : Fin n) : (a * b).val = (a.val * b.val) % n := by grind
theorem f3 (n : Nat) (a b : Fin n) : a ≤ b ↔ a.val ≤ b.val := by grind
theorem f4 (n : Nat) (a b : Fin n) : a < b ↔ a.val < b.val := by grind
theorem f5 (n : Nat) (a b : Fin n) : (a + b).val = (a.val + b.val) % n := by grind
theorem z_witness (f : Nat → Nat) (a : Nat) : ∃ b : Nat, b = f a := ⟨_,rfl⟩
theorem z_pred (P : Nat → Prop) (n : Nat) : P n → ∃ x, P x := fun h => ⟨n,h⟩
theorem z_higher (P : Nat → Prop) : (∀ x, P x) → P 0 := fun h => h 0
theorem z_left (p q : Prop) : p → p ∨ q := Or.inl
theorem z_swapOr (p q : Prop) : p ∨ q → q ∨ p := Or.symm
theorem z_idnat : (fun a : Nat => a) = (fun b => b) := rfl
theorem zz_bool_and (p q : Bool) : (p && q) = (q && p) := by cases p <;> cases q <;> rfl
theorem zz_bool_or (p : Bool) : (p || !p) = true := by cases p <;> rfl
theorem zz_list_rev (xs : List Nat) : xs.reverse.reverse = xs := List.reverse_reverse xs
theorem zz_list_app (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by simp
theorem zz_list_nil (xs : List Nat) : xs ++ [] = xs := by simp
theorem zz_list_one (x : Nat) : [x].length = 1 := rfl
theorem zz_option_some (x : Nat) : some x ≠ none := by simp
theorem zz_nat_pow (x : Nat) : x^2 = x*x := by simp [Nat.pow_succ]
def twice (a : Nat) := a + a
def fourTimes (a : Nat) := twice (twice a)
def identityLocal {α : Type} (a : α) := a
theorem zzz_four (x : Nat) : fourTimes x = x + x + (x + x) := rfl
theorem zzz_id (x : Nat) : identityLocal x = x := rfl
theorem zzzz_carrier (α : Type) (x : α) : x = x := rfl
theorem zzzz_exists {α : Type u} (x : α) : ∃ y : α, y = x := ⟨x,rfl⟩
theorem zzzz_two (α : Type) (x : α) (β : Type) (y : β) : x = x ∧ y = y := ⟨rfl,rfl⟩
theorem zzzzz_empty : ¬ (∀ α : Type, ∃ _ : α, True) := by
  intro h
  obtain ⟨x, _⟩ := h Empty
  exact x.elim
theorem zzzzzz_list (α : Type) (xs : List α) : xs ++ [] = xs := by simp
theorem zzzzzz_map (α β : Type) (f : α → β) (a : α) : ∃ b, b = f a := ⟨_,rfl⟩
inductive Light where
  | red | green | amber
theorem zzzzzzz_light : Light.red ≠ Light.green := by simp
theorem zzzzzzz_cases (x : Light) : x = .red ∨ x = .green ∨ x = .amber := by cases x <;> simp
inductive Tree where
  | leaf (n : Nat)
  | branch (a b : Tree)
theorem zzzzzzzz_leaf (x y : Nat) (h : Tree.leaf x = Tree.leaf y) : x = y := by injection h
theorem zzzzzzzz_branch (x : Nat) (a b : Tree) : Tree.leaf x ≠ Tree.branch a b := by simp
structure ZPixel where
  x : Nat
  y : Nat
theorem zzzzzzzzz_proj (a b : Nat) : (ZPixel.mk a b).x = a := rfl
theorem zzzzzzzzz_eta (p : ZPixel) : ZPixel.mk p.x p.y = p := rfl
theorem zzzzzzzzzz_congr (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := congrArg f h
theorem zzzzzzzzzz_iff (p q : Prop) (h : p → q) (k : q → p) : p ↔ q := Iff.intro h k
theorem zzzzzzzzzz_sym (a b : Nat) (h : a = b) : b = a := Eq.symm h
theorem zzzzzzzzzz_trans (a b c : Nat) (h : a = b) (k : b = c) : a = c := Eq.trans h k
theorem zzzzzzzzzzz_testIf (p : Prop) [Decidable p] (a : Nat) : (if p then a else a) = a := by simp
theorem zzzzzzzzzzz_testBool (x : Bool) (a : Nat) : (bif x then a else a) = a := by cases x <;> rfl
theorem zzzzzzzzzzz_testBEq (a b : Nat) : (a == b) = true ↔ a = b := by simp
theorem zzzzzzzzzzz_testPair (p : Nat × Bool) : (p.1,p.2) = p := rfl
theorem zzzzzzzzzzz_testVec (x : BitVec 8) : x + 0 = x := by simp
theorem zzzzzzzzzzz_testOverflow : (255#8 + 1#8).toNat = 0 := rfl
theorem zzzzzzzzzzz_testVecMul (x : BitVec 8) : x * 1 = x := by simp
theorem zzzzzzzzzzz_testVecSub (x : BitVec 8) : x - x = 0 := by simp
theorem zzzzzzzzzzzz_cond (n : Nat) : (if _h : n = 0 then 1 else 1 : Nat) = 1 := by split <;> rfl
theorem zzzzzzzzzzzz_round (n : Nat) : (Int.ofNat n).toNat = n := rfl
theorem zzzzzzzzzzzz_zero : (-3 : Int).toNat = 0 := rfl
theorem zzzzzzzzzzzzz_a : (5 : Int) / (-2) = -2 := rfl
theorem zzzzzzzzzzzzz_b : (-5 : Int) % (-2) = 1 := rfl
theorem zzzzzzzzzzzzz_c : Int.fdiv 5 (-2) = -3 := rfl
theorem zzzzzzzzzzzzz_d : Int.fmod 5 (-2) = -1 := rfl
theorem zzzzzzzzzzzzz_e : (-2 : Int) ^ 3 = -8 := rfl
theorem zzzzzzzzzzzzz_f (x : Int) : x / 0 = 0 := by simp
theorem zzzzzzzzzzzzz_g (x : Int) : x % 0 = x := by simp
theorem zzzzzzzzzzzzzzz_a : Int.tdiv (-7) 3 = -2 := rfl
theorem zzzzzzzzzzzzzzz_b : Int.tmod (-7) 3 = -1 := rfl
theorem zzzzzzzzzzzzzzz_c : Int.tmod 7 0 = 7 := rfl
theorem zzzzzzzzzzzzzzz_d : Int.natAbs (-7) = 7 := rfl
theorem zzzzzzzzzzzzzzz_e : min (3 : Int) (-1) = -1 := rfl
theorem zzzzzzzzzzzzzzz_f : max (-2 : Int) (-1) = -1 := rfl
theorem zzzzzzzzzzzzzzz_g : min (4 : Nat) 2 = 2 := rfl
theorem zzzzzzzzzzzzzzz_h : max (4 : Nat) 2 = 4 := rfl
theorem zzzzzzzzzzzzzzzz_a (x : Int) : (x == x) = true := by simp
theorem zzzzzzzzzzzzzzzz_b (x : Int) : decide (x < x) = false := by simp
theorem zzzzzzzzzzzzzzzzzz_a : (128#8).toInt = -128 := rfl
theorem zzzzzzzzzzzzzzzzzz_b : (0#0).msb = false := rfl
theorem zzzzzzzzzzzzzzzzzz_c : (5#3).getLsbD 2 = true := rfl
theorem zzzzzzzzzzzzzzzzzz_d : (5#3).getMsbD 3 = false := rfl
theorem zzzzzzzzzzzzzzzzzz_e : (15#4).signExtend 8 = 255#8 := rfl
theorem zzzzzzzzzzzzzzzzzz_f : (15#4).zeroExtend 8 = 15#8 := rfl
theorem zzzzzzzzzzzzzzzzzz_g : (15#4).setWidth 2 = 3#2 := rfl
theorem zzzzzzzzzzzzzzzzzz_h : (13#4).extractLsb' 1 2 = 2#2 := rfl
theorem zzzzzzzzzzzzzzzzzz_i : BitVec.ofInt 4 (-2) = 14#4 := rfl
theorem zzzzzzzzzzzzzzzzzz_j (w : Nat) (v : BitVec w) : BitVec.ofFin v.toFin = v := rfl
theorem zzzzzzzzzzzzzzzzzzzz_a (n : Nat) (xs : Vector Nat n) : xs.toArray.size = n := xs.size_toArray
theorem zzzzzzzzzzzzzzzzzzzz_b (n : Nat) (xs : Vector Nat n) : ∃ ys : Vector Nat n, ys = xs := ⟨xs,rfl⟩
theorem zzzzzzzzzzzzzzzzzzzz_c : (#[1,2] : Array Nat)[2]? = none := by decide
theorem zzzzzzzzzzzzzzzzzzzz_d : (#[1,2] : Array Nat)[1] = 2 := by decide
theorem zzzzzzzzzzzzzzzzzzzz_e : (#[1,2] : Array Nat).modify 1 Nat.succ = #[1,3] := by decide
theorem zzzzzzzzzzzzzzzzzzzz_f : (#[1,2] : Array Nat).modify 3 Nat.succ = #[1,2] := by decide
theorem zzzzzzzzzzzzzzzzzzzz_g : (#[1,2,3] : Array Nat).extract 1 5 = #[2,3] := by decide
theorem zzzzzzzzzzzzzzzzzzzz_h (xs : Array Nat) : (xs.push 3).size = xs.size + 1 := by simp
theorem zzzzzzzzzzzzzzzzzzzzzz_a : "あ😀".length = 2 := by decide
theorem zzzzzzzzzzzzzzzzzzzzzz_b : "é" ≠ "é" := by decide
theorem zzzzzzzzzzzzzzzzzzzzzz_c : "あ".push '😀' = "あ😀" := by decide
theorem zzzzzzzzzzzzzzzzzzzzzz_d : "".isEmpty = true := by decide
theorem zzzzzzzzzzzzzzzzzzzzzz_e : ("😀" == "あ") = false := by decide
theorem zzzzzzzzzzzzzzzzzzzzzz_f (s : String) : s ++ "" = s := by simp
theorem zzzzzzzzzzzzzzzzzzzzzz_g (c : Char) : c = c := rfl

namespace zzzzzzzzzzzzzzzzzzzzz_subtype
theorem bound (n : Nat) (x : {i : Nat // i < n}) : x.val < n := x.property
theorem empty : ¬ ∃ _ : {i : Nat // i < 0}, True := by simp
theorem eq (p : Nat → Prop) (x y : Subtype p) (h : x.val = y.val) : x = y := Subtype.ext h
theorem fin (n : Nat) (x : {i : Fin n // i.val ≠ 0}) : x.val.val < n := x.val.isLt
theorem mk (n : Nat) (h : 0 < n) : (⟨0,h⟩ : {i : Nat // i < n}).val = 0 := rfl
theorem nested (n : Nat) (x : {a : {i : Nat // i < n} // 0 < a.val}) : 0 < x.val.val := x.property
theorem witness (n : Nat) (x : {i : Nat // i < n}) : ∃ y : {i : Nat // i < n}, y = x := ⟨x,rfl⟩
end zzzzzzzzzzzzzzzzzzzzz_subtype

namespace zzzzzzzzzzzzzzzzzzzzz_typedPi
theorem bound (f : (i : Nat) → Fin (i + 1)) (n : Nat) : (f n).val < n + 1 := (f n).isLt
theorem empty (f g : Fin 0 → Nat) : f = g := by funext i; exact Fin.elim0 i
theorem lam : (fun i : Fin 2 => i.val) = (fun i : Fin 2 => i.val) := rfl
end zzzzzzzzzzzzzzzzzzzzz_typedPi

namespace zzzzzzzzzzzzzzzzzzzzz_word
theorem a (x y : Nat) : (x &&& y, x ||| y, x ^^^ y, x <<< y, x >>> y) =
    (x &&& y, x ||| y, x ^^^ y, x <<< y, x >>> y) := rfl
theorem b (x y : BitVec 4) : ((x &&& y), (x ||| y), (x ^^^ y), (~~~x), (-y), x == y) =
    ((x &&& y), (x ||| y), (x ^^^ y), (~~~x), (-y), x == y) := rfl
theorem c : ((3#4 <<< 5#3).toNat, (12#4 >>> 2#3).toNat, (9#4 <<< 1).toNat, (15#4 >>> 4).toNat) =
    (0, 3, 2, 0) := by decide
theorem d (n : Nat) (p : Fin n × BitVec 5) : p.1.val < n := p.1.isLt
theorem e (n : Nat) (xs : List (Option (Fin n × Nat))) : xs.reverse.reverse = xs := List.reverse_reverse xs
theorem f (p : Nat × Fin 0) : False := Fin.elim0 p.2
theorem g (n : Nat) (v : Vector (BitVec n) 3) : v.toArray.size = 3 := v.size_toArray
theorem h (n : Nat) : ([] : List (Fin n)) = [] := rfl
theorem i (n : Nat) (x : Fin n) (xs : List (Fin n)) : x ∈ xs.reverse ↔ x ∈ xs := List.mem_reverse
theorem j (α : Type) (x : α) (xs : Array α) : x ∈ xs.toList ↔ x ∈ xs := by simp
theorem k (n : Nat) : n ∉ ([] : List Nat) := by simp
end zzzzzzzzzzzzzzzzzzzzz_word

namespace zzzzzzzzzzzzzzzzzzzzz_xmachine
theorem a : (255 : UInt8) + 1 = 0 := rfl
theorem b : (0 : UInt16) - 1 = 65535 := rfl
theorem c : (-1 : Int8).toInt32 = -1 := rfl
theorem d : (127 : Int8) + 1 < 0 := by decide
theorem e (x : UInt64) : x.toNat < 2^64 := x.toBitVec.isLt
theorem f : ((300 : UInt32) * 2).toUInt8 = 88 := rfl
end zzzzzzzzzzzzzzzzzzzzz_xmachine

namespace zzzzzzzzzzzzzzzzzzzzz_zwidth
theorem a (x : USize) : x.toNat < USize.size := x.toBitVec.isLt
theorem b : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 := System.Platform.numBits_eq
end zzzzzzzzzzzzzzzzzzzzz_zwidth

namespace zzzzzzzzzzzzzzzzzzzzz_zzzops
theorem a : ((-7 : Int8) / 3, (-7 : Int8) % 3) = (-2, -1) := by decide
theorem b : ((-7 : Int8) / 0, (-7 : Int8) % 0) = (0, -7) := by decide
theorem c : ((-7 : Int8) >>> (-1), (1 : UInt8) <<< 9, (12 : UInt8) >>> 10) = (-1, 2, 3) := by decide
theorem d (x y : UInt16) : (x &&& y, x ||| y, x ^^^ y, ~~~x) = (x &&& y, x ||| y, x ^^^ y, ~~~x) := rfl
theorem e : (13#8 / 5#8, 13#8 % 5#8, (7 : UInt32) / 0, (7 : UInt32) % 0) = (2#8,3#8,0,7) := by decide
theorem f : (10 : Fin 3).val = 1 := rfl
end zzzzzzzzzzzzzzzzzzzzz_zzzops
