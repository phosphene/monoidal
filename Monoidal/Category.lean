universe u v

/-!
# Monoidal.Category (Core Categorical and Monoidal Foundations)

## Mathematical Specification
A category `C` consists of:
- A type of objects `Obj : Type u`.
- A morphism type `Hom : Obj → Obj → Type v`.
- Identity morphisms `id : Hom X X`.
- Composition `comp : Hom X Y → Hom Y Z → Hom X Z` (written `f ≫ g`).
- Associativity: `(f ≫ g) ≫ h = f ≫ (g ≫ h)`.
- Left and right identity laws.

A **strict monoidal category** (or monoidal structure on a thin category/poset)
equips `C` with:
- A bifunctorial tensor product `tensorObj : Obj → Obj → Obj` (written `X ⊗ Y`).
- A tensor unit `unitObj : Obj` (written `I`).
- Natural isomorphisms for associator `α : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`,
  left unitor `λ : I ⊗ X ≅ X`, and right unitor `ρ : X ⊗ I ≅ X`,
  satisfying the Mac Lane pentagon and triangle coherence axioms.
-/

namespace Monoidal

/-- NL: Category signature without external heavy dependencies. -/
class Category (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id (X : Obj) : Hom X X
  comp {X Y Z : Obj} : Hom X Y → Hom Y Z → Hom X Z
  id_comp {X Y : Obj} (f : Hom X Y) : comp (id X) f = f
  comp_id {X Y : Obj} (f : Hom X Y) : comp f (id Y) = f
  assoc {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h)

namespace Category

scoped infixr:80 " ≫ " => Category.comp

/-- NL: Two-sided isomorphism in a category. -/
structure Iso {Obj : Type u} [Category Obj] (X Y : Obj) where
  hom : Category.Hom X Y
  inv : Category.Hom Y X
  hom_inv_id : Category.comp hom inv = Category.id X
  inv_hom_id : Category.comp inv hom = Category.id Y

scoped infix:50 " ≅ " => Iso

end Category

open Category

/-- NL: Monoidal structure on category `Obj`. -/
class MonoidalCategory (Obj : Type u) [Category.{u, v} Obj] where
  tensorObj : Obj → Obj → Obj
  unitObj : Obj
  tensorHom {X₁ Y₁ X₂ Y₂ : Obj} : Category.Hom X₁ Y₁ → Category.Hom X₂ Y₂ → Category.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id (X Y : Obj) :
    tensorHom (Category.id X) (Category.id Y) = Category.id (tensorObj X Y)
  tensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (f₁ : Category.Hom X₁ Y₁) (g₁ : Category.Hom Y₁ Z₁)
    (f₂ : Category.Hom X₂ Y₂) (g₂ : Category.Hom Y₂ Z₂) :
    tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) = (tensorHom f₁ f₂) ≫ (tensorHom g₁ g₂)
  associator (X Y Z : Obj) :
    Iso (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  leftUnitor (X : Obj) :
    Iso (tensorObj unitObj X) X
  rightUnitor (X : Obj) :
    Iso (tensorObj X unitObj) X
  pentagon (W X Y Z : Obj) :
    (tensorHom (associator W X Y).hom (Category.id Z)) ≫
    (associator W (tensorObj X Y) Z).hom ≫
    (tensorHom (Category.id W) (associator X Y Z).hom) =
    (associator (tensorObj W X) Y Z).hom ≫
    (associator W X (tensorObj Y Z)).hom
  triangle (X Y : Obj) :
    (associator X unitObj Y).hom ≫ (tensorHom (Category.id X) (leftUnitor Y).hom) =
    tensorHom (rightUnitor X).hom (Category.id Y)

namespace MonoidalCategory

scoped infixr:70 " ⊗ " => MonoidalCategory.tensorObj
scoped notation "𝟙" => MonoidalCategory.unitObj

end MonoidalCategory

end Monoidal
