module

open Lean.Grind

theorem intmodule_duplicate_dictionary {α} [first : IntModule α] [second : IntModule α] (x : α) :
    (1 : Nat) • x = x := by
  simp
