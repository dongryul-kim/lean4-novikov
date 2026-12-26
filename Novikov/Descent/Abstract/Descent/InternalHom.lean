module

public import Novikov.Descent.Abstract.Descent.Category
public import Novikov.Descent.Abstract.Descent.Pullback -- shake: keep (conjugation)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)
public import Novikov.LinearAlgebra.Projective.Hom
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Internal Hom and the fixed-point criterion for descent morphisms
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract.DescentDatum

variable {C : CosimplicialRing}

/-- The internal Hom of two descent data. Its descent isomorphism is conjugation by
`M.φ` and `N.φ` under the identification of base change of Hom with Hom of base changes. -/
noncomputable def internalHom (M N : DescentDatum C) : DescentDatum C where
  toFiniteProjectiveModule := M.toFiniteProjectiveModule.homModule N.toFiniteProjectiveModule
  φ := homConj C.π₁ C.π₂ M.M N.M M.φ N.φ
  cocycle := by
    dsimp +instances only [FiniteProjectiveModule.homModule]
    let H₃ := letI := C.ρ₃.toAlgebra
      homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₃
    refine LinearEquiv.ext fun x => H₃.injective ?_
    simp only [H₃, LinearEquiv.trans_apply, pullbackMap₂₃, pullbackMap₁₂, pullbackMap₁₃,
      homBaseChangeEquiv_pullbackMap_homConj]
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← pullbackMap₁₂.eq_def,
      ← pullbackMap₂₃.eq_def, ← pullbackMap₁₃.eq_def, M.cocycle_symm_apply, N.cocycle_apply]

/-- A linear map is compatible with descent precisely when it is fixed in the internal Hom. -/
lemma commute_φ_iff_internalHom_delta_eq {M N : DescentDatum C} (f : M.M →ₗ[C.R₁] N.M) :
    N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ f = baseChangeMap C.π₂ f ∘ₗ M.φ.toLinearMap ↔
      (internalHom M N).delta f = baseChangeUnit C.π₂ f := by
  let H₁ := letI := C.π₁.toAlgebra
    homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  let H₂ := letI := C.π₂.toAlgebra
    homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  change _ ↔ H₂.symm ((N.φ.toLinearMap ∘ₗ H₁ (baseChangeUnit C.π₁ f)) ∘ₗ
    M.φ.symm.toLinearMap) = baseChangeUnit C.π₂ f
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.comp_toLinearMap_symm_eq]
  simp only [H₁, H₂, baseChangeUnit_apply, homBaseChangeEquiv_tmul, one_smul, baseChangeMap]

/-- Morphisms of descent data are the fixed sections of their internal Hom. -/
noncomputable def homAddEquivFixedSections (M N : DescentDatum C) :
    (M ⟶ N) ≃+ (internalHom M N).fixedSections where
  toFun f := ⟨f.toLinearMap, (commute_φ_iff_internalHom_delta_eq _).mp f.commute_φ⟩
  invFun g := ⟨g.val, (commute_φ_iff_internalHom_delta_eq _).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma coe_homAddEquivFixedSections_apply {M N : DescentDatum C} (f : M ⟶ N) :
    (homAddEquivFixedSections M N f).val = f.toLinearMap := rfl

@[simp]
lemma homAddEquivFixedSections_symm_apply_toLinearMap {M N : DescentDatum C}
    (f : (internalHom M N).fixedSections) :
    ((homAddEquivFixedSections M N).symm f).toLinearMap = f.val := rfl

end Novikov.Descent.Abstract.DescentDatum
