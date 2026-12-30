module

open Lean.Grind

theorem intmodule_duplicate_dictionary {α} [first : IntModule α] [second : IntModule α] (x : α) :
    x = x := by
  rfl
