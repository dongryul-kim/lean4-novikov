module

public import Novikov.Descent.Abstract.BaseChange.Constant
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (scalar extension)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.Descent.Basic -- shake: keep (Novikov cosimplicial rings)
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (identity comparison)
public import Novikov.Series.Exponent
public import Novikov.Series.Ring -- shake: keep (constant series)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (units of scalar extension)
import Novikov.Descent.Abstract.Category -- shake: keep (underlying composition)
import Novikov.Descent.Abstract.Constant -- shake: keep (constant morphisms)
import Mathlib.CategoryTheory.Whiskering
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Extending the exponent monoid

Every inclusion `Γ ⊆ Δ` induces a map of extended Novikov cosimplicial rings. It is the
identity on coefficients, so extension of exponents commutes with the constant functor.
-/

@[expose] public section

open CategoryTheory Novikov.Descent.Abstract Novikov.LinearAlgebra TensorProduct

namespace Novikov.Descent

variable {S T : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] [SetLike T ℝ] [AddSubmonoidClass T ℝ]
  {Γ : S} {Δ : T} (h : (Γ : Set ℝ) ⊆ Δ) (A : Type*) [CommRing A]

/-- Extension by zero on each level of the Novikov cosimplicial ring. -/
noncomputable def exponentInclusionCHom :
    (novikovCosimplicialRing Γ A).Hom (novikovCosimplicialRing Δ A) where
  f₁ := extendExponentsRingHom h
  f₂ := extendExponentsRingHom h
  f₃ := extendExponentsRingHom h
  comm_π₁ := RingHom.ext (extendExponents_substitute h _)
  comm_π₂ := RingHom.ext (extendExponents_substitute h _)
  comm_π₁₂ := RingHom.ext (extendExponents_substitute h _)
  comm_π₁₃ := RingHom.ext (extendExponents_substitute h _)
  comm_π₂₃ := RingHom.ext (extendExponents_substitute h _)

/-- Exponent inclusion leaves the coefficient ring unchanged. -/
noncomputable def exponentInclusionExtendedCHom :
    (novikovExtendedCosimplicialRing Γ A).Hom (novikovExtendedCosimplicialRing Δ A) where
  toCosimplicialRingHom := exponentInclusionCHom h A
  f₀ := RingHom.id A
  comm_π₀ := RingHom.ext (extendExponents_algebraMapNovikov h)

/-- Extend exponents of descent data from `Γ` to `Δ`. -/
noncomputable def exponentBaseChangeFunctor :
    NovikovDescentDatum Γ A ⥤ NovikovDescentDatum Δ A :=
  baseChangeFunctor (exponentInclusionCHom h A)

/-- Extending exponents commutes with constant descent, naturally in the coefficient module. -/
noncomputable def exponentConstantBaseChangeNatIso :
    vectToNovikovDescent Γ A ⋙ exponentBaseChangeFunctor h A ≅ vectToNovikovDescent Δ A :=
  DescentDatum.constantBaseChangeNatIso (exponentInclusionExtendedCHom h A) ≪≫
    Functor.isoWhiskerRight (FiniteProjectiveModule.baseChangeIdIso A) (vectToNovikovDescent Δ A)

/-- The comparison on a single constant object. -/
noncomputable def exponentConstantBaseChangeIso (P : FiniteProjectiveModule A) :
    ((vectToNovikovDescent Γ A).obj P).baseChange (exponentInclusionCHom h A) ≅
      (vectToNovikovDescent Δ A).obj P :=
  (exponentConstantBaseChangeNatIso h A).app P

variable (P : FiniteProjectiveModule A)

@[simp]
lemma exponentConstantBaseChangeIso_hom_unit (p : P.M) :
    (exponentConstantBaseChangeIso h A P).hom
      (baseChangeUnit (exponentInclusionCHom h A).f₁
        (baseChangeUnit (algebraMapNovikov (Γ := Γ) (ι := Unit)) p)) =
      baseChangeUnit (algebraMapNovikov (Γ := Δ) (ι := Unit)) p := by
  let F := exponentInclusionExtendedCHom h A
  let g := (vectToNovikovDescent Δ A).map ((FiniteProjectiveModule.baseChangeIdIso A).app P).hom
  have e := DescentDatum.constantBaseChangeIso_hom_tmul F P 1 1 p
  rw [map_one, one_mul] at e
  refine (congrArg g.toLinearMap e).trans ?_
  exact congrArg (baseChangeUnit (algebraMapNovikov (Γ := Δ) (ι := Unit)))
    (show (TensorProduct.lid A P.M) (1 ⊗ₜ[A] p) = p by simp)

@[simp]
lemma exponentConstantBaseChangeIso_inv_unit (p : P.M) :
    (exponentConstantBaseChangeIso h A P).inv
        (baseChangeUnit (algebraMapNovikov (Γ := Δ) (ι := Unit)) p) =
      baseChangeUnit (M := ((vectToNovikovDescent Γ A).obj P).M) (exponentInclusionCHom h A).f₁
        (baseChangeUnit (algebraMapNovikov (Γ := Γ) (ι := Unit)) p) :=
  (DescentDatum.isoToLinearEquiv (exponentConstantBaseChangeIso h A P)).symm_apply_eq.mpr
    (exponentConstantBaseChangeIso_hom_unit h A P p).symm

end Novikov.Descent
