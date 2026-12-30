example
    (n : Nat) :
    n = n := rfl
example : False := by exact True.intro
