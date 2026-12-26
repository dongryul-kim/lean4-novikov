module

public import Novikov.Descent.Abstract.BaseChange.Constant -- shake: keep (constancy)
public import Novikov.Descent.Abstract.Category -- shake: keep (underlying equivalences)
public import Novikov.Descent.Basic -- shake: keep (constant functor)
public import Novikov.Descent.CoefficientMap -- shake: keep (constant comparison)
public import Novikov.Descent.Constancy
public import Novikov.Descent.Product.Basic -- shake: keep (fiber functors)
public import Novikov.Descent.Product.FullFaithful
public import Novikov.LinearAlgebra.ProdModule.Basic
import Novikov.Series.Basic -- shake: keep (nontrivial series rings)
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Detecting constancy on the factors of a product of fields

A finite generating set bounds the dimensions of all coefficient spaces. The product of
those spaces is therefore finite projective, and full faithfulness lifts the product of the
fiber trivializations. Only the application to arbitrary descent data needs algebraic closure.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

universe u

variable {S : Type} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]
  (M : NovikovDescentDatum.{0, u, u} Γ (∀ i, K i))
  (P : ∀ i, FiniteProjectiveModule.{u, u} (K i))

/-- One finite generating set for `M` bounds the dimensions of all fiber coefficient spaces. -/
theorem exists_fiber_finrank_bound
    (e : ∀ i, (vectToNovikovDescent Γ (K i)).obj (P i) ≅ (fiberFunctor Γ K i).obj M) :
    ∃ n : ℕ, ∀ i, Module.finrank (K i) (P i).M ≤ n := by
  let A := (novikovCosimplicialRing Γ (∀ i, K i)).R₁
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A M.M
  refine ⟨n, fun i => ?_⟩
  let R := (novikovCosimplicialRing Γ (K i)).R₁
  let : Nontrivial R := inferInstanceAs (Nontrivial (NovikovSeries Γ Unit (K i)))
  let : Algebra A R := (coefficientCHom Γ (Pi.evalRingHom K i)).f₁.toAlgebra
  let : Algebra (K i) R := (novikovExtendedCosimplicialRing Γ (K i)).π₀.toAlgebra
  have h := LinearMap.finrank_le_finrank_of_surjective (LinearMap.baseChange_surjective R hp)
  rw [← Module.finrank_baseChange (R := R) (S := K i)]
  refine le_trans (le_of_eq (DescentDatum.isoToLinearEquiv (e i)).finrank_eq) (h.trans ?_)
  rw [(TensorProduct.piScalarRight A R R (Fin n)).finrank_eq]
  simp

variable (n : ℕ) (hn : ∀ i, Module.finrank (K i) (P i).M ≤ n)

variable (Γ) in
/-- A constant datum on the product of the coefficient spaces restricts to the corresponding
constant datum on each factor. -/
noncomputable def fiberFunctorConstantIso (i : I) :
    (fiberFunctor Γ K i).obj ((vectToNovikovDescent Γ (∀ i, K i)).obj
      (FiniteProjectiveModule.piOfUniformFinrank K P n hn)) ≅
        (vectToNovikovDescent Γ (K i)).obj (P i) :=
  vectToNovikovDescentBaseChangeIso Γ (Pi.evalRingHom K i) _ ≪≫
    (vectToNovikovDescent Γ (K i)).mapIso
      (FiniteProjectiveModule.piOfUniformFinrankEvalIso K P n hn i)

/-- Assemble a uniformly bounded family of fiber trivializations into one isomorphism. -/
noncomputable def constantPiIso
    (e : ∀ i, (vectToNovikovDescent Γ (K i)).obj (P i) ≅ (fiberFunctor Γ K i).obj M) :
    (vectToNovikovDescent Γ (∀ i, K i)).obj
      (FiniteProjectiveModule.piOfUniformFinrank K P n hn) ≅ M :=
  (piFiberFunctor.fullyFaithful Γ K).preimageIso
    (CategoryTheory.Pi.isoMk fun i => fiberFunctorConstantIso Γ K P n hn i ≪≫ e i)

@[simp]
lemma fiberFunctor_map_constantPiIso_hom
    (e : ∀ i, (vectToNovikovDescent Γ (K i)).obj (P i) ≅ (fiberFunctor Γ K i).obj M) (i : I) :
    (fiberFunctor Γ K i).map (constantPiIso K M P n hn e).hom =
      (fiberFunctorConstantIso Γ K P n hn i).hom ≫ (e i).hom :=
  congrFun ((piFiberFunctor.fullyFaithful Γ K).map_preimage
    (X := (vectToNovikovDescent Γ (∀ i, K i)).obj
      (FiniteProjectiveModule.piOfUniformFinrank K P n hn)) (Y := M)
    (fun j => (fiberFunctorConstantIso Γ K P n hn j).hom ≫ (e j).hom)) i

/-- A datum over a product of fields is constant if every fiber is constant. Use the fixed
sections themselves as coefficient spaces, so the fiber maps are evaluation maps. -/
theorem isConstant_of_isConstant_fiber
    (h : ∀ i, NovikovDescentDatum.IsConstant Γ (K i) ((fiberFunctor Γ K i).obj M)) :
    NovikovDescentDatum.IsConstant Γ (∀ i, K i) M := by
  let Q := fun i => (h i).fixedSectionsModule
  let e := fun i => (h i).fixedSectionsIso
  obtain ⟨n, hn⟩ := exists_fiber_finrank_bound K M Q e
  exact ⟨FiniteProjectiveModule.piOfUniformFinrank K Q n hn, ⟨constantPiIso K M Q n hn e⟩⟩

/-- Constancy over a product of fields is detected on the factors. -/
theorem isConstant_iff_forall_fiber :
    NovikovDescentDatum.IsConstant Γ (∀ i, K i) M ↔
      ∀ i, NovikovDescentDatum.IsConstant Γ (K i) ((fiberFunctor Γ K i).obj M) :=
  ⟨fun h i => h.baseChange (coefficientExtendedCHom Γ (Pi.evalRingHom K i)),
    isConstant_of_isConstant_fiber K M⟩

end Novikov.Descent
