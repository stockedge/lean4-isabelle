module
@[expose] public section
universe u v

namespace CategoryTheory

class Category (obj : Type u) : Type (max u (v + 1)) where
  Hom : obj → obj → Type v
  id : ∀ X : obj, Hom X X
  comp : ∀ {X Y Z : obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

end CategoryTheory

theorem category_id_left {C : Type u} [CategoryTheory.Category C] {X Y : C}
    (f : CategoryTheory.Category.Hom X Y) :
    CategoryTheory.Category.comp (CategoryTheory.Category.id X) f = f :=
  CategoryTheory.Category.id_comp f

theorem category_object_refl {C : Type u} [CategoryTheory.Category C] (x : C) : x = x := rfl

theorem category_pair {C D : Type u} [CategoryTheory.Category C] [CategoryTheory.Category D]
    {X : C} {Y : D} (f : CategoryTheory.Category.Hom X X)
    (g : CategoryTheory.Category.Hom Y Y) :
    CategoryTheory.Category.id X = CategoryTheory.Category.id X ∧
      CategoryTheory.Category.id Y = CategoryTheory.Category.id Y := by
  exact ⟨rfl, rfl⟩

theorem category_interleaved {C D : Type u} [CategoryTheory.Category C] [CategoryTheory.Category D]
    {X : C} {Y : D} (f : CategoryTheory.Category.Hom X X)
    (g : CategoryTheory.Category.Hom Y Y) :
    CategoryTheory.Category.id X = CategoryTheory.Category.id X ∧
      CategoryTheory.Category.id Y = CategoryTheory.Category.id Y := by
  exact ⟨rfl, rfl⟩

theorem category_swapped {C D : Type u} [CategoryTheory.Category D] [CategoryTheory.Category C]
    {X : C} {Y : D} (f : CategoryTheory.Category.Hom X X)
    (g : CategoryTheory.Category.Hom Y Y) :
    CategoryTheory.Category.id X = CategoryTheory.Category.id X ∧
      CategoryTheory.Category.id Y = CategoryTheory.Category.id Y := by
  exact ⟨rfl, rfl⟩
