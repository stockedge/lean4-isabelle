open Lean

def selectType : Name → Type
  | `alpha => Nat
  | `beta => String
  | _ => Empty

theorem firstBranch : selectType `alpha = Nat := rfl
theorem secondBranch : selectType `beta = String := rfl
theorem unmatched : selectType `gamma = Empty := rfl
theorem anonymousCase : selectType Name.anonymous = Empty := rfl
