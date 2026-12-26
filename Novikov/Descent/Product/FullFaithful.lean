module

public import Novikov.Descent.Abstract.BaseChange.InternalHom
public import Novikov.Descent.Abstract.InternalHom -- shake: keep (Hom as fixed sections)
public import Novikov.Descent.Basic -- shake: keep (Novikov descent data)
public import Novikov.Descent.Product.Basic -- shake: keep (fiber functors)
public import Novikov.Descent.Product.FixedSections
public import Novikov.Descent.CoefficientMap -- shake: keep (coefficient projections)
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of the product fiber functor

Apply the fixed-section comparison to the internal Hom, which commutes with scalar extension.
In particular, a family of isomorphisms on the fibers lifts to a global isomorphism.
-/

@[expose] public section

open CategoryTheory Novikov.Descent.Abstract
open Novikov.Descent.Abstract.DescentDatum

namespace Novikov.Descent

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}

variable {I : Type*} (K : I → Type*) [∀ i, CommRing (K i)]
  (M N : NovikovDescentDatum Γ (∀ i, K i))

/-- Morphisms of product descent data are precisely families of morphisms on the fibers. -/
noncomputable def piFiberFunctor.homEquiv :
    (M ⟶ N) ≃ ∀ i, (fiberFunctor Γ K i).obj M ⟶ (fiberFunctor Γ K i).obj N :=
  (homAddEquivFixedSections M N).toEquiv.trans <|
    (fixedSectionsPiEquiv K (M.internalHom N)).toEquiv.trans <|
      Equiv.piCongrRight fun i =>
        let F := coefficientCHom Γ (Pi.evalRingHom K i)
        (F.fixedSectionsBaseChangeInternalHomEquiv M N).toEquiv

@[simp]
lemma piFiberFunctor.homEquiv_apply (f : M ⟶ N) :
    piFiberFunctor.homEquiv K M N f = (piFiberFunctor Γ K).map f := by
  funext i
  exact (coefficientCHom Γ (Pi.evalRingHom K i)).fixedSectionsBaseChangeInternalHomEquiv_apply M N f

variable (Γ)

/-- The fiber functor is fully faithful, even for infinitely many arbitrary commutative rings. -/
noncomputable def piFiberFunctor.fullyFaithful : (piFiberFunctor Γ K).FullyFaithful where
  preimage {M N} := (piFiberFunctor.homEquiv K M N).symm
  map_preimage {M N} f := by
    rw [← piFiberFunctor.homEquiv_apply]
    exact (piFiberFunctor.homEquiv K M N).apply_symm_apply f
  preimage_map {M N} f := by
    rw [← piFiberFunctor.homEquiv_apply]
    exact (piFiberFunctor.homEquiv K M N).symm_apply_apply f

instance : (piFiberFunctor Γ K).Full := (piFiberFunctor.fullyFaithful Γ K).full
instance : (piFiberFunctor Γ K).Faithful := (piFiberFunctor.fullyFaithful Γ K).faithful

/-- Equality of descent morphisms can be tested on each coefficient projection. -/
lemma hom_ext_of_forall_fiber {M N : NovikovDescentDatum Γ (∀ i, K i)} {f g : M ⟶ N}
    (h : ∀ i, (fiberFunctor Γ K i).map f = (fiberFunctor Γ K i).map g) : f = g :=
  (piFiberFunctor Γ K).map_injective (funext h)

end Novikov.Descent
