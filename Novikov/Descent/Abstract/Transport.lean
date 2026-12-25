module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.Descent.Category -- shake: keep (descent isomorphisms)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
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

/-- Pullback along `π₁` of an equivalence used to transport a descent datum. -/
noncomputable def transportπ₁Equiv (e : M.M ≃ₗ[C.R₁] N) :
    π₁s C M.M ≃ₗ[C.R₂] π₁s C N := by
  letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
  exact LinearEquiv.baseChange C.R₁ C.R₂ M.M N e

/-- Transport of a composition of equivalences is the composition of the
transports, when the first factor preserves the carrier. -/
lemma transportπ₁Equiv_trans (e₁ : M.M ≃ₗ[C.R₁] M.M)
    {N : Type*} [AddCommGroup N] [Module C.R₁ N]
    (e₂ : M.M ≃ₗ[C.R₁] N) :
    transportπ₁Equiv M (e₁.trans e₂) =
      (transportπ₁Equiv M e₁).trans (transportπ₁Equiv M e₂) := by
  let : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
  exact LinearEquiv.baseChange_trans C.R₁ C.R₂ M.M M.M e₁ e₂

/-- Transport of an inverse equivalence is the inverse of the transport. -/
lemma transportπ₁Equiv_symm (e : M.M ≃ₗ[C.R₁] M.M) :
    transportπ₁Equiv M e.symm = (transportπ₁Equiv M e).symm := by
  let : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
  exact LinearEquiv.baseChange_symm C.R₁ C.R₂ M.M M.M e

/-- Pullback along `π₂` of an equivalence used to transport a descent datum. -/
noncomputable def transportπ₂Equiv (e : M.M ≃ₗ[C.R₁] N) :
    π₂s C M.M ≃ₗ[C.R₂] π₂s C N := by
  letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
  exact LinearEquiv.baseChange C.R₁ C.R₂ M.M N e

/-- Transport of a composition of equivalences is the composition of the
transports, when the first factor preserves the carrier. -/
lemma transportπ₂Equiv_trans (e₁ : M.M ≃ₗ[C.R₁] M.M)
    {N : Type*} [AddCommGroup N] [Module C.R₁ N]
    (e₂ : M.M ≃ₗ[C.R₁] N) :
    transportπ₂Equiv M (e₁.trans e₂) =
      (transportπ₂Equiv M e₁).trans (transportπ₂Equiv M e₂) := by
  let : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
  exact LinearEquiv.baseChange_trans C.R₁ C.R₂ M.M M.M e₁ e₂

/-- Transport of an inverse equivalence is the inverse of the transport. -/
lemma transportπ₂Equiv_symm (e : M.M ≃ₗ[C.R₁] M.M) :
    transportπ₂Equiv M e.symm = (transportπ₂Equiv M e).symm := by
  let : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
  exact LinearEquiv.baseChange_symm C.R₁ C.R₂ M.M M.M e

/-- The descent isomorphism obtained by conjugating `M.φ` across `e`. -/
noncomputable def transportPhi (e : M.M ≃ₗ[C.R₁] N) :
    π₁s C N ≃ₗ[C.R₂] π₂s C N :=
  (transportπ₁Equiv M e).symm.trans (M.φ.trans (transportπ₂Equiv M e))

lemma transportPhi_comp (e : M.M ≃ₗ[C.R₁] N) :
    (M.transportPhi e).toLinearMap ∘ₗ baseChangeMap C.π₁ e.toLinearMap =
      baseChangeMap C.π₂ e.toLinearMap ∘ₗ M.φ.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  exact congrArg (fun y => transportπ₂Equiv M e (M.φ y))
    ((transportπ₁Equiv M e).symm_apply_apply x)

variable [Module.Finite C.R₁ N] [Module.Projective C.R₁ N]

/-- Transport a descent datum across an equivalence of its underlying module. -/
noncomputable def transport (e : M.M ≃ₗ[C.R₁] N) : DescentDatum C := by
  let φN := transportPhi M e
  refine
    { M := N
      φ := φN
      cocycle := ?_ }
  have hφ := M.transportPhi_comp e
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
  have hsurj : Function.Surjective (baseChangeMap C.ρ₁ e.toLinearMap) := by
    let := C.ρ₁.toAlgebra
    exact (LinearEquiv.baseChange C.R₁ C.R₃ M.M N e).surjective
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.cancel_right hsurj).mp
  rw [LinearEquiv.coe_trans, LinearMap.comp_assoc, h12, ← LinearMap.comp_assoc, h23,
    LinearMap.comp_assoc, ← LinearEquiv.coe_trans, M.cocycle, h13]

@[simp]
lemma transport_M (e : M.M ≃ₗ[C.R₁] N) : (M.transport e).M = N := rfl

@[simp]
lemma transport_φ (e : M.M ≃ₗ[C.R₁] N) :
    (M.transport e).φ = transportPhi M e := rfl

lemma transport_φ_apply (e : M.M ≃ₗ[C.R₁] N) (x : π₁s C N) :
    (M.transport e).φ x =
      transportπ₂Equiv M e (M.φ ((transportπ₁Equiv M e).symm x)) := rfl

/-- The canonical isomorphism from a descent datum to its transport. -/
noncomputable def transportIso (e : M.M ≃ₗ[C.R₁] N) :
    M ≅ M.transport e :=
  isoOfLinearEquivWithCommute e (M.transportPhi_comp e)

@[simp]
lemma transportIso_hom_toLinearMap (e : M.M ≃ₗ[C.R₁] N) :
    (M.transportIso e).hom.toLinearMap = e.toLinearMap := rfl

@[simp]
lemma transportIso_inv_toLinearMap (e : M.M ≃ₗ[C.R₁] N) :
    (M.transportIso e).inv.toLinearMap = e.symm.toLinearMap := rfl

private theorem baseChangeMap_iso_hom_surjective
    {C : CosimplicialRing} {M N : DescentDatum C}
    (i : M ≅ N) {S : Type*} [CommRing S] (q : C.R₁ →+* S) :
    Function.Surjective (baseChangeMap q i.hom.toLinearMap) := by
  let : Algebra C.R₁ S := q.toAlgebra
  let e := isoToLinearEquiv i
  change Function.Surjective (LinearMap.baseChange S e.toLinearMap)
  exact (LinearEquiv.baseChange C.R₁ S M.M N.M e).surjective

private theorem linearMap_eq_of_commute
    {R X Y X' Y' : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
    (φM : X →ₗ[R] Y) (φ₁ φ₂ : X' →ₗ[R] Y')
    (f₁ g₁ : X →ₗ[R] X') (f₂ g₂ : Y →ₗ[R] Y')
    (h₁ : φ₁.comp f₁ = f₂.comp φM)
    (h₂ : φ₂.comp g₁ = g₂.comp φM)
    (hfg₁ : f₁ = g₁) (hfg₂ : f₂ = g₂)
    (hg₁ : Function.Surjective g₁) : φ₁ = φ₂ := by
  rw [hfg₁, hfg₂] at h₁
  exact (LinearMap.cancel_right hg₁).mp (h₁.trans h₂.symm)

/-- If an isomorphism after base change has underlying equivalence equal to the
base change of `e`, then base change of the datum transported along `e` has the
same descent isomorphism as the target datum. -/
theorem baseChange_transport_φ
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M K : DescentDatum C) (e : M.M ≃ₗ[C.R₁] K.M)
    (i : M.baseChange F ≅ K.baseChange F)
    (hi :
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       LinearEquiv.baseChange C.R₁ D.R₁ M.M K.M e) =
        isoToLinearEquiv i) :
    ((M.transport e).baseChange F).φ = (K.baseChange F).φ := by
  have himap : baseChangeMap F.f₁ e.toLinearMap = i.hom.toLinearMap := by
    exact congrArg LinearEquiv.toLinearMap hi
  have hY := F.baseChangePhi_naturality (M.transportIso e).hom
  rw [transportIso_hom_toLinearMap] at hY
  have hi₁ := congrArg (fun f => baseChangeMap D.π₁ f) himap
  have hi₂ := congrArg (fun f => baseChangeMap D.π₂ f) himap
  have hK := i.hom.commute_φ
  have hsurj : Function.Surjective
      (baseChangeMap D.π₁ i.hom.toLinearMap) :=
    baseChangeMap_iso_hom_surjective i D.π₁
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun (linearMap_eq_of_commute
    (M.baseChange F).φ.toLinearMap
    ((M.transport e).baseChange F).φ.toLinearMap
    (K.baseChange F).φ.toLinearMap
    (baseChangeMap D.π₁ (baseChangeMap F.f₁ e.toLinearMap))
    (baseChangeMap D.π₁ i.hom.toLinearMap)
    (baseChangeMap D.π₂ (baseChangeMap F.f₁ e.toLinearMap))
    (baseChangeMap D.π₂ i.hom.toLinearMap)
    hY hK hi₁ hi₂ hsurj) x

/-- Under the hypotheses of `baseChange_transport_φ`, direct scalar extension
of the transported and target descent isomorphisms to level two agrees. -/
theorem baseChangeMap_transport_φ_eq
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M K : DescentDatum C) (e : M.M ≃ₗ[C.R₁] K.M)
    (i : M.baseChange F ≅ K.baseChange F)
    (hi :
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       LinearEquiv.baseChange C.R₁ D.R₁ M.M K.M e) =
        isoToLinearEquiv i) :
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
