module

public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (base change of morphisms)
public import Novikov.Descent.Basic -- shake: keep (Novikov descent)
public import Novikov.Descent.CoefficientMap
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Fibers of Novikov descent data over a product

The fibers are scalar extensions along the coefficient projections. The index type may be
infinite: we use the product of the fiber categories, not an identification of the Novikov
ring over the product with the product of the Novikov rings.
-/

@[expose] public section

open CategoryTheory Novikov.Descent.Abstract

namespace Novikov.Descent

universe s u v w

variable {S : Type s} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)

variable {I : Type u} (K : I → Type v) [∀ i, CommRing (K i)]

/-- The fiber at one factor of the coefficient ring. -/
noncomputable def fiberFunctor (i : I) :
    NovikovDescentDatum.{s, max u v, w} Γ (∀ i, K i) ⥤
      NovikovDescentDatum.{s, v, max v w} Γ (K i) :=
  baseChangeFunctor (coefficientCHom Γ (Pi.evalRingHom K i))

/-- Take all fibers at once. -/
noncomputable def piFiberFunctor :
    NovikovDescentDatum.{s, max u v, w} Γ (∀ i, K i) ⥤
      ∀ i, NovikovDescentDatum.{s, v, max v w} Γ (K i) :=
  Functor.pi' (fiberFunctor Γ K)

@[simp]
lemma piFiberFunctor_obj_apply (M : NovikovDescentDatum Γ (∀ i, K i)) (i : I) :
    (piFiberFunctor Γ K).obj M i = (fiberFunctor Γ K i).obj M := rfl

@[simp]
lemma piFiberFunctor_map_apply {M N : NovikovDescentDatum Γ (∀ i, K i)} (f : M ⟶ N) (i : I) :
    (piFiberFunctor Γ K).map f i = (fiberFunctor Γ K i).map f := rfl

end Novikov.Descent
