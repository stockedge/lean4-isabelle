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

class Category (obj : Type u) : Type (max u (v + 1)) extends CategoryStruct.{v} obj where
  id_comp : ∀ {X Y : obj} (f : X ⟶ Y), CategoryStruct.comp (CategoryStruct.id X) f = f
  comp_id : ∀ {X Y : obj} (f : X ⟶ Y), CategoryStruct.comp f (CategoryStruct.id Y) = f
  assoc : ∀ {W X Y Z : obj} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
    CategoryStruct.comp (CategoryStruct.comp f g) h =
      CategoryStruct.comp f (CategoryStruct.comp g h)

end CategoryTheory

theorem category_inherited_assoc {C : Type u} [CategoryTheory.Category C]
    {W X Y Z : C} (f : Quiver.Hom W X) (g : Quiver.Hom X Y) (h : Quiver.Hom Y Z) :
    CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp f g) h =
      CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h) :=
  CategoryTheory.Category.assoc f g h
