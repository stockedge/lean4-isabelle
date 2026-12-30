theorem flatMap_append_regression {α β : Type} {xs ys : List α} {f : α → List β} :
    (xs ++ ys).flatMap f = xs.flatMap f ++ ys.flatMap f := by
  induction xs with grind

theorem flatMap_congr_regression {α β : Type} {xs : List α}
    {f g : α → List β} (h : ∀ x, x ∈ xs → f x = g x) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with grind
