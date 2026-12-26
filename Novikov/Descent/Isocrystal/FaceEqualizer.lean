module

public import Novikov.Descent.Basic
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face extensions)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.Effectiveness
import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Restrict

/-!
# The second-face equalizer for the real Novikov cosimplicial ring

This file identifies the ring and flat-module equalizers of the two level-three
face maps out of the second level-two face. It also provides the split
`m ↦ 1 ⊗ m` inclusion used to descend Frobenius.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

section FaceEqualizer

variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

/-- Ring-level equalizer for `π₂ : R₁ → R₂` and the two maps
`π₁₃, π₂₃ : R₂ → R₃`. -/
lemma novikovCosimplicialRing_equalizer_π₂ (x : (realC A).R₂)
    (h : (realC A).π₁₃ x = (realC A).π₂₃ x) :
    ∃ y : (realC A).R₁, x = (realC A).π₂ y := by
  refine ⟨Novikov.restrictSecondAxis x, ?_⟩
  apply NovikovSeries.ext
  intro d
  have coeff_eq : x.coeff d =
      if d 0 = 0 then
        x.coeff (fun i : Fin 2 => if i = 0 then 0 else d 1)
      else 0 := by
    let e : Fin 3 → ↥(⊤ : AddSubgroup ℝ) :=
      fun k => if k = 0 then d 0 else if k = 1 then 0 else d 1
    have heq := congrFun (congrArg NovikovSeries.coeff h) e
    rw [novikovCosimplicialRing_π₁₃_apply,
      novikovCosimplicialRing_π₂₃_apply] at heq
    have hleft : (fun i : Fin 2 => if i = 0 then d 0 else d 1) = d := by
      ext i
      fin_cases i <;> simp
    simpa [e, hleft] using heq
  refine coeff_eq.trans (Eq.trans ?_
    (novikovCosimplicialRing_π₂_apply (⊤ : AddSubgroup ℝ) (Novikov.restrictSecondAxis x) d).symm)
  exact if_congr Iff.rfl (Novikov.restrictSecondAxis_apply x (fun _ => d 1)).symm rfl

/-- The substitution `A((t,u)) → A((t))` merging both variables retracts `π₂`. -/
noncomputable def π₂Retract : (realC A).R₂ →+* (realC A).R₁ :=
  substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) (fun _ : Fin 2 => ())

@[simp]
lemma π₂Retract_comp_π₂ :
    (π₂Retract (A := A)).comp (realC A).π₂ = RingHom.id (realC A).R₁ := by
  apply RingHom.ext
  intro f
  change NovikovSeries (⊤ : AddSubgroup ℝ) Unit A at f
  change substitute (fun _ : Fin 2 => ())
      (substitute (fun _ : Unit => (1 : Fin 2)) f) = f
  rw [← substitute_comp]
  have hcomp : (fun _ : Fin 2 => ()) ∘ (fun _ : Unit => (1 : Fin 2)) = id := by
    funext i
    cases i
    rfl
  rw [hcomp, substitute_id]

/-- The second-face unit is injective because merging the variables retracts `π₂`. -/
theorem realEffectiveSecondFace : CosimplicialRing.EffectiveSecondFace (realC A) :=
  .of_retraction (π₂Retract_comp_π₂ A)

/-- Flat modules preserve the equalizer computed on Novikov series. -/
theorem realEffectiveSecondFaceEqualizer :
    CosimplicialRing.EffectiveSecondFaceEqualizer (realC A) (realEffectiveSecondFace A) :=
  .of_ringEqualizer _ (novikovCosimplicialRing_equalizer_π₂ A)

/-- The second-face unit for the real Novikov cosimplicial ring. -/
noncomputable abbrev oneTmulπ₂ (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :=
  (realC A).secondFaceUnit M

@[simp]
lemma oneTmulπ₂_apply (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] (m : M) :
    oneTmulπ₂ (A := A) M m =
      (letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
       (1 : (realC A).R₂) ⊗ₜ[(realC A).R₁] m) := rfl

lemma oneTmulπ₂_injective (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    Function.Injective (oneTmulπ₂ (A := A) M) :=
  (realEffectiveSecondFace A).oneTmul_injective M

/-- Module-level equalizer for `π₂` against `π₁₃` and `π₂₃`, after tensoring
with a flat (in particular projective) module: the equalizer is exactly the range
of `oneTmulπ₂`. This is the API used by the Frobenius descent construction. -/
theorem pi2_module_equalizer_oneTmul
    (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    [Module.Flat (realC A).R₁ M]
    (x : π₂s (realC A) M) (h : (realC A).π₁₃Star M x = (realC A).π₂₃Star M x) :
    ∃ m : M, x = oneTmulπ₂ (A := A) M m :=
  (realEffectiveSecondFaceEqualizer A).equalizer M x h

/-- The unit map `m ↦ 1 ⊗ m` is natural under base change along `π₂`, for
plain linear maps. -/
lemma baseChangeMap_π₂_oneTmulπ₂_linear {M N : Type*} [AddCommGroup M]
    [Module (realC A).R₁ M] [AddCommGroup N] [Module (realC A).R₁ N]
    (f : M →ₗ[(realC A).R₁] N) (m : M) :
    Novikov.LinearAlgebra.baseChangeMap (realC A).π₂ f (oneTmulπ₂ (A := A) M m) =
      oneTmulπ₂ (A := A) N (f m) :=
  (realC A).secondFaceUnit_baseChangeMap f m

end FaceEqualizer

section OneTmulSmul

variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂

lemma oneTmulπ₂_smul (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    (r : (realC A).R₁) (m : M) :
    oneTmulπ₂ (A := A) M (r • m) =
      (realC A).π₂ r • oneTmulπ₂ (A := A) M m :=
  map_smulₛₗ (baseChangeUnit (realC A).π₂) r m

end OneTmulSmul

end Novikov.Descent
