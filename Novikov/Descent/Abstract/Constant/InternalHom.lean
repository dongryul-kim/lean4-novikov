module

public import Novikov.Descent.Abstract.Constant.Basic
public import Novikov.Descent.Abstract.Descent.InternalHom
public import Novikov.LinearAlgebra.Projective.HomBaseChange -- shake: keep (direct API dependency)

/-!
# Internal Hom of constant descent data
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

variable (E : ExtendedCosimplicialRing)

private lemma internalHom_φ_one_tmul_baseChange
    (E : ExtendedCosimplicialRing) (M N : Type*)
    [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N]
    (f : M →ₗ[E.R₀] N) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N)).φ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       (1 : E.R₂) ⊗ₜ[E.R₁] LinearMap.baseChange E.R₁ f) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (1 : E.R₂) ⊗ₜ[E.R₁] LinearMap.baseChange E.R₁ f) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  apply (DescentDatum.hom_iff_eq_φ (M := constantDescentDatum E M)
    (N := constantDescentDatum E N) (baseChangeMap E.π₀ f)).mp
  exact (DescentDatum.commute_φ_iff (M := constantDescentDatum E M)
    (N := constantDescentDatum E N) _).mpr (constantDescentDatum_delta_baseChange E M N f)

-- Fence: keep `homBaseChangeEquiv` opaque so the unifier in the proofs below
-- matches it by head symbol instead of unfolding its heavy body (~33% less
-- tactic-execution time). Restored to `semireducible` after the iso def.
attribute [local irreducible] homBaseChangeEquiv

private lemma constantDescentDatum_internalHom_hom_commute_φ
    {E : ExtendedCosimplicialRing}
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N] :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    (DescentDatum.internalHom (constantDescentDatum E M)
      (constantDescentDatum E N)).φ.toLinearMap ∘ₗ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       LinearMap.baseChange E.R₂
         (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     LinearMap.baseChange E.R₂
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap) ∘ₗ
      (constantDescentDatum E (M →ₗ[E.R₀] N)).φ.toLinearMap := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  let Hom := M →ₗ[E.R₀] N
  let α : (E.R₂ ⊗[E.R₀] Hom) ≃ₗ[E.R₂] baseChangeAlong E.π₁ (E.R₁ ⊗[E.R₀] Hom) :=
    (baseChangeAssocOfEq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) Hom).symm
  have hα_surj : Function.Surjective
      (α : E.R₂ ⊗[E.R₀] Hom → baseChangeAlong E.π₁ (E.R₁ ⊗[E.R₀] Hom)) :=
    α.surjective
  ext y
  obtain ⟨x, rfl⟩ := hα_surj y
  simp only [LinearMap.comp_apply]
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    have h_scale : α (r ⊗ₜ[E.R₀] f) = r • α ((1 : E.R₂) ⊗ₜ[E.R₀] f) := by
      simp [α, baseChangeAssocOfEq_symm_tmul, TensorProduct.smul_tmul']
    rw [h_scale]
    simp only [map_smul]
    erw [map_smul]
    congr 1
    have hα_one : α ((1 : E.R₂) ⊗ₜ[E.R₀] f) =
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] f)) := by
      simp [α, baseChangeAssocOfEq_symm_tmul]
    have hφ_step : (constantDescentDatum E Hom).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] f)) =
        (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] f)) := by
      simp only [constantDescentDatum_φ_tmul, map_one, one_mul]
      rfl
    have hbc_one : (↑(homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁) :
        E.R₁ ⊗[E.R₀] Hom →ₗ[E.R₁] _)
        (1 ⊗ₜ[E.R₀] f) = LinearMap.baseChange E.R₁ f := by
      let : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
      simp only [LinearEquiv.coe_toLinearMap]
      exact (homBaseChangeEquiv_tmul E.R₁ 1 f).trans (one_smul _ _)
    rw [hα_one]
    change ((DescentDatum.internalHom (constantDescentDatum E M)
        (constantDescentDatum E N)).φ.toLinearMap)
        ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
          LinearMap.baseChange E.R₂
            (homBaseChangeEquiv (R:=E.R₀) (M:=M) (N:=N) E.R₁).toLinearMap
            ((1:E.R₂) ⊗ₜ[E.R₁] ((1:E.R₁) ⊗ₜ[E.R₀] f)))) =
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       LinearMap.baseChange E.R₂
         (homBaseChangeEquiv (R:=E.R₀) (M:=M) (N:=N) E.R₁).toLinearMap)
        ((constantDescentDatum E Hom).φ
          (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
           (1:E.R₂) ⊗ₜ[E.R₁] ((1:E.R₁) ⊗ₜ[E.R₀] f)))
    rw [hφ_step]
    change ((DescentDatum.internalHom (constantDescentDatum E M)
        (constantDescentDatum E N)).φ.toLinearMap)
        ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
          LinearMap.baseChange E.R₂
            (homBaseChangeEquiv (R:=E.R₀) (M:=M) (N:=N) E.R₁).toLinearMap
            ((1:E.R₂) ⊗ₜ[E.R₁] ((1:E.R₁) ⊗ₜ[E.R₀] f)))) =
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (1:E.R₂) ⊗ₜ[E.R₁]
          ((homBaseChangeEquiv (R:=E.R₀) (M:=M) (N:=N) E.R₁).toLinearMap
            ((1:E.R₁) ⊗ₜ[E.R₀] f)))
    have hlhs : (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
        LinearMap.baseChange E.R₂
          (homBaseChangeEquiv (R:=E.R₀) (M:=M) (N:=N) E.R₁).toLinearMap
          ((1:E.R₂) ⊗ₜ[E.R₁] ((1:E.R₁) ⊗ₜ[E.R₀] f))) =
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         (1:E.R₂) ⊗ₜ[E.R₁] LinearMap.baseChange E.R₁ f) := by
      simp [LinearMap.baseChange_tmul, hbc_one]
    rw [hlhs, hbc_one]
    exact internalHom_φ_one_tmul_baseChange E M N f
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    erw [map_add]

lemma constantDescentDatum_internalHom_inv_commute_φ
    {E : ExtendedCosimplicialRing}
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N] :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    (constantDescentDatum E (M →ₗ[E.R₀] N)).φ.toLinearMap ∘ₗ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       LinearMap.baseChange E.R₂
         (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     LinearMap.baseChange E.R₂
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap) ∘ₗ
      (DescentDatum.internalHom (constantDescentDatum E M)
        (constantDescentDatum E N)).φ.toLinearMap := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let B := letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
    LinearEquiv.baseChange E.R₁ E.R₂ _ _ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁)
  let C := letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
    LinearEquiv.baseChange E.R₁ E.R₂ _ _ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁)
  exact Novikov.LinearAlgebra.linearMap_comp_symm_of_comp (B := B) (C := C)
    (constantDescentDatum_internalHom_hom_commute_φ (E := E) M N)

/-- The constant descent datum of `M →ₗ[E.R₀] N` is canonically isomorphic to the internal Hom
between the constant descent data of `M` and `N`. -/
noncomputable def constantDescentDatumInternalHom
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N] :
    constantDescentDatum E (M →ₗ[E.R₀] N) ≅
      DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N) :=
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  {
    hom := {
      toLinearMap := (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap
      commute_φ := by exact constantDescentDatum_internalHom_hom_commute_φ M N
    }
    inv := {
      toLinearMap := (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap
      commute_φ := constantDescentDatum_internalHom_inv_commute_φ M N
    }
    hom_inv_id := by
      apply Novikov.Descent.Abstract.DescentDatum.hom_ext
      ext x
      exact LinearEquiv.left_inv (homBaseChangeEquiv E.R₁) x
    inv_hom_id := by
      apply Novikov.Descent.Abstract.DescentDatum.hom_ext
      ext x
      exact LinearEquiv.right_inv (homBaseChangeEquiv E.R₁) x
  }

/-- The forward carrier map of the constant internal-Hom comparison is the
canonical Hom/base-change equivalence. -/
@[simp]
lemma constantDescentDatum_internalHom_hom_toLinearMap
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N]
    [Module.Finite E.R₀ N] [Module.Projective E.R₀ N] :
    (constantDescentDatumInternalHom E M N).hom.toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap) :=
  rfl

/-- The inverse carrier map of the constant internal-Hom comparison is the
inverse canonical Hom/base-change equivalence. -/
@[simp]
lemma constantDescentDatum_internalHom_inv_toLinearMap
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N]
    [Module.Finite E.R₀ N] [Module.Projective E.R₀ N] :
    (constantDescentDatumInternalHom E M N).inv.toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap) :=
  rfl

/-- The forward constant internal-Hom comparison sends a pure tensor to the
corresponding scalar multiple of a base-changed map. -/
lemma constantDescentDatum_internalHom_hom_tmul
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N]
    [Module.Finite E.R₀ N] [Module.Projective E.R₀ N]
    (r : E.R₁) (f : M →ₗ[E.R₀] N) :
    (constantDescentDatumInternalHom E M N).hom.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r • LinearMap.baseChange E.R₁ f) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact homBaseChangeEquiv_tmul E.R₁ r f

/-- The inverse constant internal-Hom comparison sends a scalar multiple of a
base-changed map back to the corresponding pure tensor. -/
lemma constantDescentDatum_internalHom_inv_smul_baseChange
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N]
    [Module.Finite E.R₀ N] [Module.Projective E.R₀ N]
    (r : E.R₁) (f : M →ₗ[E.R₀] N) :
    (constantDescentDatumInternalHom E M N).inv.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r • LinearMap.baseChange E.R₁ f) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r ⊗ₜ[E.R₀] f) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm_apply_eq.mpr
    (homBaseChangeEquiv_tmul E.R₁ r f).symm

end Novikov.Descent.Abstract
