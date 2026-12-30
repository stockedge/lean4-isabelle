theorem array_foldl_toList (f : Nat → Nat → Nat) (init : Nat) (xs : Array Nat) :
    Array.foldl f init xs = xs.toList.foldl f init := by
  simpa using (Array.foldl_toList f (init := init) (xs := xs)).symm

theorem array_foldr_toList (f : Nat → Nat → Nat) (init : Nat) (xs : Array Nat) :
    Array.foldr f init xs = xs.toList.foldr f init := by
  simpa using (Array.foldr_toList f (init := init) (xs := xs)).symm

theorem array_foldl_clamps_stop (f : Nat → Nat → Nat) (init : Nat) (xs : Array Nat) :
    Array.foldl (fun acc x => acc + x) 7 #[2, 3] 0 99 = 12 := by
  rfl

theorem array_foldr_start_past_end :
    Array.foldr (fun x acc => x + acc) 7 #[2, 3] 3 1 = 10 := by
  rfl

theorem array_flatMap_toList (f : Nat → Array Nat) (xs : Array Nat) :
    (xs.flatMap f).toList = xs.toList.flatMap (fun x => (f x).toList) := by
  simp

theorem array_filterMap_toList (f : Nat → Option Nat) (xs : Array Nat) :
    (xs.filterMap f).toList = xs.toList.filterMap f := by
  simp
