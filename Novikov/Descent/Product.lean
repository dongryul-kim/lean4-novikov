module

public import Novikov.Descent.AlgClosed
public import Novikov.Descent.Basic -- shake: keep (constant functor)
public import Novikov.Descent.Constancy -- shake: keep (equivalence criterion)
public import Novikov.Descent.Product.Field

/-!
# Real Novikov descent over products of algebraically closed fields

The field theorem gives constancy on every factor. The product criterion assembles the
canonical fiber trivializations; in particular the index type need not be finite.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent

universe u

local notation "Γ" => (⊤ : AddSubgroup ℝ)

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]

/-- Every datum over a product of algebraically closed fields is constant. -/
theorem isConstant_pi_of_isAlgClosed (M : NovikovDescentDatum.{0, u, u} Γ (∀ i, K i)) :
    NovikovDescentDatum.IsConstant Γ (∀ i, K i) M := by
  apply isConstant_of_isConstant_fiber K M
  intro i
  let := vectToNovikovDescent_isEquivalence_algClosed (K i)
  exact Functor.EssSurj.mem_essImage (vectToNovikovDescent.{0, u, u} Γ (K i)) _

/-- Constant real Novikov descent over a product of algebraically closed fields is an
equivalence. -/
theorem vectToNovikovDescent_isEquivalence_pi :
    (vectToNovikovDescent.{0, u, u} Γ (∀ i, K i)).IsEquivalence :=
  vectToNovikovDescent_isEquivalence_of_isConstant (isConstant_pi_of_isAlgClosed K)

/-- The bundled equivalence over a product of algebraically closed fields. -/
noncomputable def vectToNovikovDescentEquivalencePi :
    FiniteProjectiveModule.{u, u} (∀ i, K i) ≌ NovikovDescentDatum.{0, u, u} Γ (∀ i, K i) :=
  let := vectToNovikovDescent_isEquivalence_pi K
  (vectToNovikovDescent Γ (∀ i, K i)).asEquivalence

end Novikov.Descent
