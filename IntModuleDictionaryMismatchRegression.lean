module

open Lean.Grind

theorem intmodule_duplicate_dictionary {α} [_first : IntModule α] [_second : IntModule α] (x : α) :
    x = x := by
  rfl
