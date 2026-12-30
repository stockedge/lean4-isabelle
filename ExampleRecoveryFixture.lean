namespace ExampleRecoveryFixture
example : True := by trivial
example (n : Nat) : n = n := rfl
example : False := by exact True.intro
example : True := by sorry
example : True := by trivial
end ExampleRecoveryFixture
