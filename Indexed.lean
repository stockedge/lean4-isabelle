def bounded : (n : Nat) → Fin (n+1)
  | 0 => ⟨0, Nat.zero_lt_succ _⟩
  | n+1 => (bounded n).succ
theorem boundTest : (bounded 2).val = 2 := rfl
theorem stepIndex (n : Nat) : (bounded (n+1)).val = (bounded n).val + 1 := rfl
def stay : (n : Nat) → Fin (n+2)
  | 0 => ⟨1, by decide⟩
  | n+1 => (stay n).castSucc
theorem stayStep (n : Nat) : (stay (n+1)).val = (stay n).val := rfl

def dependent (m : Nat) : (n : Nat) → Fin (m+n+1)
  | 0 => ⟨0, Nat.zero_lt_succ _⟩
  | n+1 => (dependent m n).succ
theorem zOpen (m : Nat) : (dependent m 2).val = 2 := rfl

def offset (m k : Nat) : (n : Nat) → Fin (m+k+n+1)
  | 0 => ⟨m, by omega⟩
  | n+1 => (offset m k n).succ
theorem zPair (m k n : Nat) :
    (offset m k (n+1)).val = (offset m k n).val + 1 := rfl

def flagged (m : Bool) : (n : Nat) → Fin ((if m then 1 else 2)+n+1)
  | 0 => ⟨0, Nat.zero_lt_succ _⟩
  | n+1 => (flagged m n).succ
theorem zToggle (m : Bool) : (flagged m 2).val = 2 := rfl

def sized (xs : List Nat) : (n : Nat) → Fin (xs.length+n+1)
  | 0 => ⟨xs.length, by omega⟩
  | n+1 => (sized xs n).succ
theorem zSized (xs : List Nat) (n : Nat) :
    (sized xs (n+1)).val = (sized xs n).val + 1 := rfl

def startAt (m : Fin 4) : (n : Nat) → Fin (n+4)
  | 0 => ⟨m.val, m.isLt⟩
  | n+1 => (startAt m n).succ
theorem zzFixed (m : Fin 4) : (startAt m 0).val = m.val := rfl

def fromIndex (k : Nat) (m : Fin k) : (n : Nat) → Fin (m.val+n+1)
  | 0 => ⟨m.val, by omega⟩
  | n+1 => (fromIndex k m n).succ
theorem zzOpen (k : Nat) (m : Fin k) : (fromIndex k m 0).val = m.val := rfl

def wordStart (m : USize) : (n : Nat) → Fin (m.toNat+n+1)
  | 0 => ⟨m.toNat, by omega⟩
  | n+1 => (wordStart m n).succ
theorem zzWord (m : USize) : (wordStart m 0).val = m.toNat := rfl
