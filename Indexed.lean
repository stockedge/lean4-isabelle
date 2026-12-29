def bounded : (n : Nat) → Fin (n+1)
  | 0 => ⟨0, Nat.zero_lt_succ _⟩
  | n+1 => (bounded n).succ
theorem boundTest : (bounded 2).val = 2 := rfl
theorem stepIndex (n : Nat) : (bounded (n+1)).val = (bounded n).val + 1 := rfl
def stay : (n : Nat) → Fin (n+2)
  | 0 => ⟨1, by decide⟩
  | n+1 => (stay n).castSucc
theorem stayStep (n : Nat) : (stay (n+1)).val = (stay n).val := rfl
