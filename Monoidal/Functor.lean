import Monoidal.Functor.ObjectMap
import Monoidal.Functor.ArrowMap
import Monoidal.Functor.PreservesId
import Monoidal.Functor.PreservesComp
import Monoidal.Functor.Basic

/-!
# Monoidal.Functor (Functor Primitives and Functorial Calculus)

This module provides atomic functor components:
- `HasObjectMap`: 0-cell object mapping `obj : C → D`.
- `Prefunctor`: Quiver morphism (`obj` + `map`).
- `PreservesId`: Identity preservation axiom `F.map (𝟙 X) = 𝟙 (F.obj X)`.
- `PreservesComp`: Composition preservation axiom `F.map (f ≫ g) = F.map f ≫ F.map g`.
- `Semifunctor`: Morphism between semicategories (`Prefunctor` + `PreservesComp`).
- `Functor`: Full categorical functor (`Prefunctor` + `PreservesId` + `PreservesComp`),
  including identity functor `Functor.id C` and functor composition `F ⋙ G`.
-/
