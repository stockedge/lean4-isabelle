import Lean

-- Both relations have the same public type. Only the first follows R.
inductive PathForward {A : Type} (R : A → A → Prop) : A → A → Prop where
  | here : ∀ x, PathForward R x x
  | next : ∀ x y z, R x y → PathForward R y z → PathForward R x z

inductive ReflTransClosure {A : Type} (R : A → A → Prop) : A → A → Prop where
  | refl : ∀ x, ReflTransClosure R x x
  | trans : ∀ x y z, R y x → ReflTransClosure R y z → ReflTransClosure R x z

theorem forward {A : Type} (R : A → A → Prop) (x : A) : PathForward R x x := .here x
theorem reversed {A : Type} (R : A → A → Prop) (x : A) : ReflTransClosure R x x := .refl x
