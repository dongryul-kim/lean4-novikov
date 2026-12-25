module

public import Novikov.Descent.Product.Inverse

/-!
# Product of algebraically closed fields

This file packages the product-field descent construction into the final
categorical equivalence: if `A = ∀ i, K i` is a product of algebraically closed
fields, then constant real Novikov descent over `A` is an equivalence.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

noncomputable section

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]

/-- For a product of algebraically closed fields, constant real Novikov descent
is an equivalence. -/
theorem vectToNovikovDescent_isEquivalence_prod_algClosed :
    (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).IsEquivalence := by
  let F := vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)
  have hFF : F.FullyFaithful := vectToNovikovDescentFullyFaithful (⊤ : AddSubgroup ℝ) (∀ i, K i)
  let : F.Faithful := hFF.faithful
  let : F.Full := hFF.full
  let : F.EssSurj := by
    constructor
    intro M
    refine ⟨productConstModule K M, ⟨?_⟩⟩
    exact (toConstantIso K M).symm
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The bundled equivalence for constant real Novikov descent over a product of
algebraically closed fields. -/
noncomputable def vectToNovikovDescentEquivalenceProdAlgClosed :
    FiniteProjectiveModule.{u, u} (∀ i, K i) ≌
      NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i) := by
  let F := vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)
  haveI : F.IsEquivalence := vectToNovikovDescent_isEquivalence_prod_algClosed K
  exact F.asEquivalence

end

end Novikov.Descent
