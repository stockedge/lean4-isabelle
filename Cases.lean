namespace ZCases
def hd (n : Nat) (xs : List Nat) :=
  match xs with
  | [] => n
  | h :: t => h + t.length + n
def unpack (n : Nat) (x : Option Nat) :=
  match x with
  | none => n
  | some k => k + n
def flag (b : Bool) := match b with | true => 1 | false => 0
theorem a (n x : Nat) (xs : List Nat) : hd n (x::xs) = x + xs.length + n := rfl
theorem b (n x : Nat) : unpack n (some x) = x + n := rfl
theorem c : flag false = 0 := rfl
theorem d (x : Nat) : id (Id.run x) = x := rfl
theorem e : (Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r+1) (Nat.succ 0)) = 1 := rfl
theorem f (x : Nat) : List.rec (motive := fun _ => Nat) 0 (fun h _ r => h+r) [x] = x := rfl
theorem g (x : Unit) : x = () := by cases x; rfl
def sumTo : Nat → Nat
  | 0 => 0
  | n+1 => sumTo n + n
def total (offset : Nat) : List Nat → Nat
  | [] => offset
  | x :: xs => x + total offset xs
theorem h (n : Nat) : sumTo (n+1) = sumTo n + n := rfl
theorem i (n x : Nat) (xs : List Nat) : total n (x::xs) = x + total n xs := rfl
theorem j (x : List (Option (Bool × Nat))) : (x == x) = true := by simp
theorem k (x : Nat) : @BEq.beq Nat ⟨fun _ _ => false⟩ x x = false := rfl
theorem l (a b : Bool) : (a == b) = true ↔ a = b := by simp
end ZCases
