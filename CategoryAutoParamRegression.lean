module
@[expose] public section
universe u v

namespace CategoryTheory

class Category (obj : Type u) : Type (max u (v + 1)) where
  Hom : obj → obj → Type v
  id : ∀ X : obj, Hom X X
  comp : ∀ {X Y Z : obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : obj} (f : Hom X Y), comp (id X) f = f := by grind
  comp_id : ∀ {X Y : obj} (f : Hom X Y), comp f (id Y) = f := by grind
  assoc : ∀ {W X Y Z : obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h) := by grind

end CategoryTheory

theorem category_autoParam_id_left {C : Type u} [CategoryTheory.Category C]
    {X Y : C} (f : CategoryTheory.Category.Hom X Y) :
    CategoryTheory.Category.comp (CategoryTheory.Category.id X) f = f :=
  CategoryTheory.Category.id_comp f
