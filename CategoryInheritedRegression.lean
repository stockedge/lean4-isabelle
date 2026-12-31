module
@[expose] public section
universe v u

class Quiver (obj : Type u) where
  Hom : obj → obj → Sort v
infixr:10 " ⟶ " => Quiver.Hom

namespace CategoryTheory

class CategoryStruct (obj : Type u) : Type (max u (v + 1)) extends Quiver.{v + 1} obj where
  id : ∀ X : obj, Hom X X
  comp : ∀ {X Y Z : obj}, Hom X Y → Hom Y Z → Hom X Z
scoped notation "𝟙" => CategoryStruct.id
scoped infixr:80 " ≫ " => CategoryStruct.comp

class Category (obj : Type u) : Type (max u (v + 1)) extends CategoryStruct.{v} obj where
  id_comp : ∀ {X Y : obj} (f : X ⟶ Y), 𝟙 X ≫ f = f := by grind
  comp_id : ∀ {X Y : obj} (f : X ⟶ Y), f ≫ 𝟙 Y = f := by grind

end CategoryTheory

theorem category_inherited_id_left {C : Type u} [CategoryTheory.Category C]
    {X Y : C} (f : Quiver.Hom X Y) :
    CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id X) f = f :=
  CategoryTheory.Category.id_comp f

theorem category_inherited_nested_comp_refl {C : Type u} [CategoryTheory.Category C]
    {W X Y Z : C} (f : Quiver.Hom W X) (g : Quiver.Hom X Y) (h : Quiver.Hom Y Z) :
    CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp f g) h =
      CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp f g) h := rfl
