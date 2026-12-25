module

public import Novikov.Descent.Exponent.Dual

/-!
# Novikov descent for arbitrary exponent monoids

The real-exponent descent theorem and exponent-restriction duality imply that
constant Novikov descent is an equivalence for every additive submonoid of
`ℝ`.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

noncomputable section

universe u v

variable {S : Type v} [SetLike S ℝ] [AddSubmonoidClass S ℝ]

/-- Constant Novikov descent for an arbitrary exponent monoid is essentially
surjective. -/
theorem vectToNovikovDescent_essSurj
    (Γ : S) (A : Type u) [CommRing A] :
    (vectToNovikovDescent.{v, u, u} Γ A).EssSurj := by
  let FReal := vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) A
  have : FReal.IsEquivalence := vectToNovikovDescent_isEquivalence_real A
  constructor
  intro M
  let MReal := M.baseChange (exponentInclusionCHom Γ A)
  let P : FiniteProjectiveModule.{u, u} A := FReal.objPreimage MReal
  let e : MReal ≅ FReal.obj P := (FReal.objObjPreimageIso MReal).symm
  exact ⟨P, ⟨(restrictRealTrivializationIso Γ M P e).symm⟩⟩

/-- Constant Novikov descent is an equivalence for every additive exponent
submonoid of `ℝ` and every commutative coefficient ring. -/
theorem vectToNovikovDescent_isEquivalence
    (Γ : S) (A : Type u) [CommRing A] :
    (vectToNovikovDescent.{v, u, u} Γ A).IsEquivalence := by
  let F := vectToNovikovDescent.{v, u, u} Γ A
  have hFF : F.FullyFaithful := vectToNovikovDescentFullyFaithful Γ A
  let : F.Faithful := hFF.faithful
  let : F.Full := hFF.full
  let : F.EssSurj := vectToNovikovDescent_essSurj Γ A
  change F.IsEquivalence
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The bundled equivalence between finite-projective modules and Novikov
descent data for an arbitrary additive exponent submonoid of `ℝ`. -/
noncomputable def vectToNovikovDescentEquivalence
    (Γ : S) (A : Type u) [CommRing A] :
    FiniteProjectiveModule.{u, u} A ≌
      NovikovDescentDatum.{v, u, u} Γ A := by
  let F := vectToNovikovDescent.{v, u, u} Γ A
  haveI : F.IsEquivalence := vectToNovikovDescent_isEquivalence Γ A
  exact F.asEquivalence

end

end Novikov.Descent
