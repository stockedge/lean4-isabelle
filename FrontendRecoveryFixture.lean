namespace FrontendRecoveryFixture

local infixl:65 " ⊗ " => Nat.add
def shadowed : Nat := 7

theorem intentionalError : False := by
  exact True.intro

theorem survivesError : shadowed ⊗ 1 = 8 := by
  rfl

end FrontendRecoveryFixture
