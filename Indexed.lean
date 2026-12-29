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
