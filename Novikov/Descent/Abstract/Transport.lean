module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (face comparisons)
public import Novikov.Descent.Abstract.Category -- shake: keep (descent isomorphisms)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
public import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (pullback naturality)
public import Mathlib.CategoryTheory.Iso
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Transport of descent data

This file transports a descent datum across a linear equivalence of its
underlying finite projective module.  The transported descent isomorphism is
obtained by conjugating with the two pullbacks of the equivalence.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra

namespace DescentDatum

variable {C : CosimplicialRing}
variable (M : DescentDatum C)
variable {N : Type*} [AddCommGroup N] [Module C.R₁ N]

/-- The descent isomorphism obtained by conjugating `M.φ` across `e`. -/
noncomputable def transportφ (e : M.M ≃ₗ[C.R₁] N) :
    π₁s C N ≃ₗ[C.R₂] π₂s C N :=
  (baseChangeLinearEquiv C.π₁ e).symm.trans (M.φ.trans (baseChangeLinearEquiv C.π₂ e))

lemma transportφ_comp (e : M.M ≃ₗ[C.R₁] N) :
    (M.transportφ e).toLinearMap ∘ₗ baseChangeMap C.π₁ e.toLinearMap =
      baseChangeMap C.π₂ e.toLinearMap ∘ₗ M.φ.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  exact congrArg (fun y => baseChangeLinearEquiv C.π₂ e (M.φ y))
    ((baseChangeLinearEquiv C.π₁ e).symm_apply_apply x)

/-- Transport a descent datum across an equivalence of its underlying module. -/
noncomputable def transport (e : M.M ≃ₗ[C.R₁] N) : DescentDatum C := by
  letI := Module.Finite.equiv e
  letI := Module.Projective.of_equiv e
  let φN := transportφ M e
  refine
    { M := N
      φ := φN
      cocycle := ?_ }
  have hφ := M.transportφ_comp e
  have h12 :
      (pullbackMap₁₂ C N φN).toLinearMap ∘ₗ
          baseChangeMap C.ρ₁ e.toLinearMap =
        baseChangeMap C.ρ₂ e.toLinearMap ∘ₗ
          (pullbackMap₁₂ C M.M M.φ).toLinearMap :=
    pullbackMap_naturality C.π₁ C.π₂ C.π₁₂
      C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
      M.M M.M N N M.φ φN e.toLinearMap e.toLinearMap hφ
  have h23 :
      (pullbackMap₂₃ C N φN).toLinearMap ∘ₗ
          baseChangeMap C.ρ₂ e.toLinearMap =
        baseChangeMap C.ρ₃ e.toLinearMap ∘ₗ
          (pullbackMap₂₃ C M.M M.φ).toLinearMap :=
    pullbackMap_naturality C.π₁ C.π₂ C.π₂₃ rfl rfl
      M.M M.M N N M.φ φN e.toLinearMap e.toLinearMap hφ
  have h13 :
      (pullbackMap₁₃ C N φN).toLinearMap ∘ₗ
          baseChangeMap C.ρ₁ e.toLinearMap =
        baseChangeMap C.ρ₃ e.toLinearMap ∘ₗ
          (pullbackMap₁₃ C M.M M.φ).toLinearMap :=
    pullbackMap_naturality C.π₁ C.π₂ C.π₁₃
      C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
      M.M M.M N N M.φ φN e.toLinearMap e.toLinearMap hφ
  have hsurj : Function.Surjective (baseChangeMap C.ρ₁ e.toLinearMap) :=
    (baseChangeLinearEquiv C.ρ₁ e).surjective
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.cancel_right hsurj).mp
  rw [LinearEquiv.coe_trans, LinearMap.comp_assoc, h12, ← LinearMap.comp_assoc, h23,
    LinearMap.comp_assoc, ← LinearEquiv.coe_trans, M.cocycle, h13]

@[simp]
lemma transport_M (e : M.M ≃ₗ[C.R₁] N) : (M.transport e).M = N := rfl

@[simp]
lemma transport_φ (e : M.M ≃ₗ[C.R₁] N) :
    (M.transport e).φ = transportφ M e := rfl

lemma transport_φ_apply (e : M.M ≃ₗ[C.R₁] N) (x : π₁s C N) :
    (M.transport e).φ x =
      baseChangeLinearEquiv C.π₂ e (M.φ ((baseChangeLinearEquiv C.π₁ e).symm x)) := rfl

/-- The canonical isomorphism from a descent datum to its transport. -/
noncomputable def transportIso (e : M.M ≃ₗ[C.R₁] N) :
    M ≅ M.transport e :=
  isoOfLinearEquiv e (M.transportφ_comp e)

@[simp]
lemma transportIso_hom_toLinearMap (e : M.M ≃ₗ[C.R₁] N) :
    (M.transportIso e).hom.toLinearMap = e.toLinearMap := rfl

@[simp]
lemma transportIso_inv_toLinearMap (e : M.M ≃ₗ[C.R₁] N) :
    (M.transportIso e).inv.toLinearMap = e.symm.toLinearMap := rfl

/-- If an isomorphism after base change has underlying equivalence equal to the
base change of `e`, then base change of the datum transported along `e` has the
same descent isomorphism as the target datum. -/
theorem baseChange_transport_φ
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    (M K : DescentDatum C) (e : M.M ≃ₗ[C.R₁] K.M)
    (i : M.baseChange F ≅ K.baseChange F)
    (hi : baseChangeLinearEquiv F.f₁ e = isoToLinearEquiv i) :
    ((M.transport e).baseChange F).φ = (K.baseChange F).φ := by
  have himap : baseChangeMap F.f₁ e.toLinearMap = i.hom.toLinearMap :=
    congrArg LinearEquiv.toLinearMap hi
  have h := F.baseChangeφ_naturality (M.transportIso e).hom
  erw [transportIso_hom_toLinearMap, himap] at h
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.cancel_right (g := baseChangeMap D.π₁ i.hom.toLinearMap)
    (baseChangeLinearEquiv D.π₁ (isoToLinearEquiv i)).surjective).mp
  exact h.trans i.hom.commute_φ.symm

/-- Under the hypotheses of `baseChange_transport_φ`, direct scalar extension
of the transported and target descent isomorphisms to level two agrees. -/
theorem baseChangeMap_transport_φ_eq
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    (M K : DescentDatum C) (e : M.M ≃ₗ[C.R₁] K.M)
    (i : M.baseChange F ≅ K.baseChange F)
    (hi : baseChangeLinearEquiv F.f₁ e = isoToLinearEquiv i) :
    baseChangeMap F.f₂ (M.transport e).φ.toLinearMap =
      baseChangeMap F.f₂ K.φ.toLinearMap := by
  have hbar := congrArg LinearEquiv.toLinearMap
    (baseChange_transport_φ F M K e i hi)
  let p₁ := F.pullbackBaseChangeπ₁ K.M
  let p₂ := F.pullbackBaseChangeπ₂ K.M
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hbar (p₁.symm x)
  change p₂.symm
      (baseChangeMap F.f₂ (M.transport e).φ.toLinearMap
        (p₁ (p₁.symm x))) =
    p₂.symm
      (baseChangeMap F.f₂ K.φ.toLinearMap (p₁ (p₁.symm x))) at hx
  erw [p₁.apply_symm_apply] at hx
  exact p₂.symm.injective hx

end DescentDatum

end Novikov.Descent.Abstract
