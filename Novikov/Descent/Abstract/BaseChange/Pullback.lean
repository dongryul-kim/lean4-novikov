module

public import Novikov.Descent.Abstract.BaseChange.RingHom
public import Novikov.Descent.Abstract.Descent -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.PullbackBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (projectivity)

/-!
# Pullback compatibility and the cocycle for base change
-/

@[expose] public section

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra TensorProduct

/-! ### Pure-tensor formulas for the level-3 pullbacks

These restate `pullbackMap_tmul_apply` for the concrete `pullbackMap₁₂/13/23`,
presenting the source with the `ρ₁`/`ρ₂` algebra instance (rather than the raw
composite) so that `rw` can match against `ρ₁s`/`ρ₂s` elements.  Each is a
definitional consequence of `pullbackMap_tmul_apply`. -/

section PullbackMapLevel3Tmul

variable {E : CosimplicialRing}

/-- Pure-tensor formula for `pullbackMap₁₂`. -/
lemma pullbackMap_12_tmul (M : Type*) [AddCommGroup M] [Module E.R₁ M]
    (φ : π₁s E M ≃ₗ[E.R₂] π₂s E M) (r : E.R₃) (m : M) :
    pullbackMap₁₂ E M φ
      (letI : Algebra E.R₁ E.R₃ := E.ρ₁.toAlgebra; r ⊗ₜ[E.R₁] m) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     letI : Algebra E.R₂ E.R₃ := E.π₁₂.toAlgebra
     letI : Algebra E.R₁ E.R₃ := E.ρ₂.toAlgebra
     (baseChangeAssocOfEq E.π₂ E.π₁₂ E.ρ₂_eq_π₁₂_π₂.symm M)
      (r ⊗ₜ[E.R₂] (φ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m)))) :=
  pullbackMap_tmul_apply E.π₁ E.π₂ E.π₁₂ E.ρ₁_eq_π₁₂_π₁.symm E.ρ₂_eq_π₁₂_π₂.symm M M φ r m

/-- Pure-tensor formula for `pullbackMap₁₃`. -/
lemma pullbackMap_13_tmul (M : Type*) [AddCommGroup M] [Module E.R₁ M]
    (φ : π₁s E M ≃ₗ[E.R₂] π₂s E M) (r : E.R₃) (m : M) :
    pullbackMap₁₃ E M φ
      (letI : Algebra E.R₁ E.R₃ := E.ρ₁.toAlgebra; r ⊗ₜ[E.R₁] m) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     letI : Algebra E.R₂ E.R₃ := E.π₁₃.toAlgebra
     letI : Algebra E.R₁ E.R₃ := E.ρ₃.toAlgebra
     (baseChangeAssocOfEq E.π₂ E.π₁₃ E.ρ₃_eq_π₁₃_π₂.symm M)
      (r ⊗ₜ[E.R₂] (φ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m)))) :=
  pullbackMap_tmul_apply E.π₁ E.π₂ E.π₁₃ E.ρ₁_eq_π₁₃_π₁.symm E.ρ₃_eq_π₁₃_π₂.symm M M φ r m

/-- Pure-tensor formula for `pullbackMap₂₃`. -/
lemma pullbackMap_23_tmul (M : Type*) [AddCommGroup M] [Module E.R₁ M]
    (φ : π₁s E M ≃ₗ[E.R₂] π₂s E M) (r : E.R₃) (m : M) :
    pullbackMap₂₃ E M φ
      (letI : Algebra E.R₁ E.R₃ := E.ρ₂.toAlgebra; r ⊗ₜ[E.R₁] m) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     letI : Algebra E.R₂ E.R₃ := E.π₂₃.toAlgebra
     letI : Algebra E.R₁ E.R₃ := E.ρ₃.toAlgebra
     (baseChangeAssocOfEq E.π₂ E.π₂₃ E.ρ₃_eq_π₂₃_π₂.symm M)
      (r ⊗ₜ[E.R₂] (φ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m)))) :=
  pullbackMap_tmul_apply E.π₁ E.π₂ E.π₂₃ rfl rfl M M φ r m

end PullbackMapLevel3Tmul

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

lemma comm_ρ₁ : D.ρ₁.comp F.f₁ = F.f₃.comp C.ρ₁ := by
  ext x
  simp [CosimplicialRing.ρ₁, RingHom.comp_apply]

lemma comm_ρ₂ : D.ρ₂.comp F.f₁ = F.f₃.comp C.ρ₂ := by
  ext x
  simp [CosimplicialRing.ρ₂, RingHom.comp_apply]

lemma comm_ρ₃ : D.ρ₃.comp F.f₁ = F.f₃.comp C.ρ₃ := by
  ext x
  simp [CosimplicialRing.ρ₃, RingHom.comp_apply]

/-- Compare pulling back the base-changed module along `D.π₁` with first
pulling back along `C.π₁` and then extending scalars along `F.f₂`. -/
noncomputable def pullbackBaseChangeπ₁
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    baseChangeAlong D.π₁ (baseChangeAlong F.f₁ M) ≃ₗ[D.R₂]
      letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
      D.R₂ ⊗[C.R₂] (π₁s C M) :=
  baseChangeSquare F.f₁ C.π₁ D.π₁ F.f₂ F.comm_π₁.symm M

/-- Compare pulling back the base-changed module along `D.π₂` with first
pulling back along `C.π₂` and then extending scalars along `F.f₂`. -/
noncomputable def pullbackBaseChangeπ₂
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    baseChangeAlong D.π₂ (baseChangeAlong F.f₁ M) ≃ₗ[D.R₂]
      letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
      D.R₂ ⊗[C.R₂] (π₂s C M) :=
  baseChangeSquare F.f₁ C.π₂ D.π₂ F.f₂ F.comm_π₂.symm M

/-- Compare pulling back the base-changed module along `D.ρ₁` with first
pulling back along `C.ρ₁` and then extending scalars along `F.f₃`. -/
private noncomputable def pullbackBaseChangeρ₁
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    baseChangeAlong D.ρ₁ (baseChangeAlong F.f₁ M) ≃ₗ[D.R₃]
      letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
      D.R₃ ⊗[C.R₃] (ρ₁s C M) :=
  baseChangeSquare F.f₁ C.ρ₁ D.ρ₁ F.f₃ F.comm_ρ₁ M

/-- Compare pulling back the base-changed module along `D.ρ₂` with first
pulling back along `C.ρ₂` and then extending scalars along `F.f₃`. -/
private noncomputable def pullbackBaseChangeρ₂
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    baseChangeAlong D.ρ₂ (baseChangeAlong F.f₁ M) ≃ₗ[D.R₃]
      letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
      D.R₃ ⊗[C.R₃] (ρ₂s C M) :=
  baseChangeSquare F.f₁ C.ρ₂ D.ρ₂ F.f₃ F.comm_ρ₂ M

/-- Compare pulling back the base-changed module along `D.ρ₃` with first
pulling back along `C.ρ₃` and then extending scalars along `F.f₃`. -/
private noncomputable def pullbackBaseChangeρ₃
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    baseChangeAlong D.ρ₃ (baseChangeAlong F.f₁ M) ≃ₗ[D.R₃]
      letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
      D.R₃ ⊗[C.R₃] (ρ₃s C M) :=
  baseChangeSquare F.f₁ C.ρ₃ D.ρ₃ F.f₃ F.comm_ρ₃ M

/-- The descent isomorphism obtained by base-changing a descent datum along a
homomorphism of cosimplicial rings. -/
noncomputable def baseChangePhi (M : DescentDatum C) :
    π₁s D (baseChangeAlong F.f₁ M.M) ≃ₗ[D.R₂]
      π₂s D (baseChangeAlong F.f₁ M.M) := by
  letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
  exact (F.pullbackBaseChangeπ₁ M.M).trans
    ((LinearEquiv.baseChange C.R₂ D.R₂ (π₁s C M.M) (π₂s C M.M) M.φ).trans
      (F.pullbackBaseChangeπ₂ M.M).symm)

/-- The first face/base-change comparison is the standard commutative-square
scalar-extension equivalence. -/
lemma pullbackBaseChangeπ₁_eq_baseChangeSquare
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    F.pullbackBaseChangeπ₁ M =
      baseChangeSquare F.f₁ C.π₁ D.π₁ F.f₂ F.comm_π₁.symm M :=
  rfl

/-- The second face/base-change comparison is the standard commutative-square
scalar-extension equivalence. -/
lemma pullbackBaseChangeπ₂_eq_baseChangeSquare
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    F.pullbackBaseChangeπ₂ M =
      baseChangeSquare F.f₁ C.π₂ D.π₂ F.f₂ F.comm_π₂.symm M :=
  rfl

/-- The base-changed descent equivalence is the generic scalar extension of an
equivalence around the two face-map squares. -/
lemma baseChangePhi_eq_baseChangeEquivOfCommSquare (M : DescentDatum C) :
    F.baseChangePhi M =
      baseChangeEquivOfCommSquare F.f₁ C.π₁ C.π₂ D.π₁ D.π₂ F.f₂
        F.comm_π₁ F.comm_π₂ M.M M.M M.φ :=
  rfl

@[simp]
lemma pullbackBaseChangeπ₁_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (s : D.R₁) (m : M) :
    F.pullbackBaseChangeπ₁ M
      ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
       letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
       letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
       (s • r) ⊗ₜ[C.R₂] ((1 : C.R₂) ⊗ₜ[C.R₁] m)) := by
  simp [pullbackBaseChangeπ₁]

@[simp]
lemma pullbackBaseChangeπ₂_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (s : D.R₁) (m : M) :
    F.pullbackBaseChangeπ₂ M
      ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
       letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
       letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       (s • r) ⊗ₜ[C.R₂] ((1 : C.R₂) ⊗ₜ[C.R₁] m)) := by
  simp [pullbackBaseChangeπ₂]

/-- Pure-tensor formula for the base-changed descent isomorphism. -/
lemma baseChangePhi_tmul (M : DescentDatum C)
    (r : D.R₂) (s : D.R₁) (m : M.M) :
    F.baseChangePhi M
      ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (F.pullbackBaseChangeπ₂ M.M).symm
        ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
          letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
          (s • r) ⊗ₜ[C.R₂]
            (M.φ ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
              (1 : C.R₂) ⊗ₜ[C.R₁] m))))) := by
  simp only [baseChangePhi, LinearEquiv.trans_apply]
  rw [pullbackBaseChangeπ₁_tmul, LinearEquiv.baseChange_tmul]

/-- Pure-tensor formula for the inverse of the base-changed descent
isomorphism. -/
lemma baseChangePhi_symm_tmul (M : DescentDatum C)
    (r : D.R₂) (s : D.R₁) (m : M.M) :
    (F.baseChangePhi M).symm
      ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (F.pullbackBaseChangeπ₁ M.M).symm
        ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
          letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
          (s • r) ⊗ₜ[C.R₂]
            (M.φ.symm ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
              (1 : C.R₂) ⊗ₜ[C.R₁] m))))) := by
  dsimp [baseChangePhi]
  rw [pullbackBaseChangeπ₂_tmul]
  rw [LinearEquiv.baseChange_symm_tmul]

/-- Compare pulling back the base-changed module along `D.π₁` directly with
extension of scalars along the composite `D.π₁.comp F.f₁`. -/
noncomputable def pullbackBaseChangeπ₁Assoc
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    baseChangeAlong D.π₁ (baseChangeAlong F.f₁ M) ≃ₗ[D.R₂]
      baseChangeAlong (D.π₁.comp F.f₁) M :=
  (F.pullbackBaseChangeπ₁ M).trans
    (baseChangeAssocOfEq C.π₁ F.f₂ F.comm_π₁ M)

/-- Compare pulling back the base-changed module along `D.π₂` directly with
extension of scalars along the composite `D.π₂.comp F.f₁`. -/
noncomputable def pullbackBaseChangeπ₂Assoc
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    baseChangeAlong D.π₂ (baseChangeAlong F.f₁ M) ≃ₗ[D.R₂]
      baseChangeAlong (D.π₂.comp F.f₁) M :=
  (F.pullbackBaseChangeπ₂ M).trans
    (baseChangeAssocOfEq C.π₂ F.f₂ F.comm_π₂ M)

@[simp]
lemma pullbackBaseChangeπ₁Assoc_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (s : D.R₁) (m : M) :
    F.pullbackBaseChangeπ₁Assoc M
      ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (letI : Algebra C.R₁ D.R₂ := (D.π₁.comp F.f₁).toAlgebra
       (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra; s • r) ⊗ₜ[C.R₁] m) := by
  rw [pullbackBaseChangeπ₁Assoc]
  simp only [LinearEquiv.trans_apply]
  rw [pullbackBaseChangeπ₁_tmul]
  rw [baseChangeAssocOfEq_tmul C.π₁ F.f₂ F.comm_π₁ M
    ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra; s • r)) (1 : C.R₂) m]
  let : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
  rw [one_smul]

@[simp]
lemma pullbackBaseChangeπ₂Assoc_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (s : D.R₁) (m : M) :
    F.pullbackBaseChangeπ₂Assoc M
      ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (letI : Algebra C.R₁ D.R₂ := (D.π₂.comp F.f₁).toAlgebra
       (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra; s • r) ⊗ₜ[C.R₁] m) := by
  rw [pullbackBaseChangeπ₂Assoc]
  simp only [LinearEquiv.trans_apply]
  rw [pullbackBaseChangeπ₂_tmul]
  rw [baseChangeAssocOfEq_tmul C.π₂ F.f₂ F.comm_π₂ M
    ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra; s • r)) (1 : C.R₂) m]
  let : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
  rw [one_smul]

/-- The descent isomorphism on `M.baseChange F`, transported along the two
associativity identifications above, is the pullback of the descent isomorphism
of `M` along `F.f₂`. -/
lemma baseChangePhi_assoc (M : DescentDatum C) :
    (F.pullbackBaseChangeπ₂Assoc M.M).toLinearMap ∘ₗ
      (F.baseChangePhi M).toLinearMap =
    (pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M M.M M.φ).toLinearMap ∘ₗ
      (F.pullbackBaseChangeπ₁Assoc M.M).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add]
      simpa only [LinearMap.comp_apply] using congrArg₂ HAdd.hAdd hx hy
  | tmul r y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz =>
          let : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
          rw [TensorProduct.tmul_add]
          simp only [map_add]
          simpa only [LinearMap.comp_apply] using congrArg₂ HAdd.hAdd hy hz
      | tmul s m =>
          let : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [CosimplicialRingHom.baseChangePhi_tmul]
          rw [pullbackBaseChangeπ₁Assoc, pullbackBaseChangeπ₂Assoc]
          simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
          rw [pullbackBaseChangeπ₁_tmul]
          rw [baseChangeAssocOfEq_tmul C.π₁ F.f₂ F.comm_π₁ M.M (s • r) (1 : C.R₂) m]
          rw [pullbackMap_tmul_apply]
          simp [Algebra.smul_def]

/-- Inverse form of `baseChangePhi_assoc`: after the same associativity
identifications, the inverse of the base-changed descent isomorphism is the
inverse pullback of the original descent isomorphism. -/
lemma baseChangePhi_assoc_symm (M : DescentDatum C) :
    (F.pullbackBaseChangeπ₁Assoc M.M).toLinearMap ∘ₗ
      (F.baseChangePhi M).symm.toLinearMap =
    (pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M M.M M.φ).symm.toLinearMap ∘ₗ
      (F.pullbackBaseChangeπ₂Assoc M.M).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let A := F.pullbackBaseChangeπ₁Assoc M.M
  let B := F.pullbackBaseChangeπ₂Assoc M.M
  let P := pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M M.M M.φ
  have h := LinearMap.congr_fun (F.baseChangePhi_assoc M) ((F.baseChangePhi M).symm x)
  change B (F.baseChangePhi M ((F.baseChangePhi M).symm x)) =
    P (A ((F.baseChangePhi M).symm x)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  have h' := congrArg P.symm h
  simpa only [LinearEquiv.symm_apply_apply] using h'.symm

@[simp]
lemma pullbackBaseChangeπ₁_symm_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (m : M) :
    (F.pullbackBaseChangeπ₁ M).symm
      ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
        letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        r ⊗ₜ[C.R₂] ((1 : C.R₂) ⊗ₜ[C.R₁] m))) =
      (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
       letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       r ⊗ₜ[D.R₁] ((1 : D.R₁) ⊗ₜ[C.R₁] m)) := by
  rw [pullbackBaseChangeπ₁, baseChangeSquare_symm_tmul]
  let : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
  rw [one_smul]

@[simp]
lemma pullbackBaseChangeπ₂_symm_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (m : M) :
    (F.pullbackBaseChangeπ₂ M).symm
      ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
        letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        r ⊗ₜ[C.R₂] ((1 : C.R₂) ⊗ₜ[C.R₁] m))) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       r ⊗ₜ[D.R₁] ((1 : D.R₁) ⊗ₜ[C.R₁] m)) := by
  rw [pullbackBaseChangeπ₂, baseChangeSquare_symm_tmul]
  let : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
  rw [one_smul]

/-- Inverse-pullback formula for `pullbackBaseChangeπ₂` on a tensor whose inner
factor is `c ⊗ₜ m` (not necessarily `1 ⊗ₜ m`); used in the cocycle calculation. -/
lemma pullbackBaseChangeπ₂_symm_tmul'
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (c : C.R₂) (m : M) :
    (F.pullbackBaseChangeπ₂ M).symm
      ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
        letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        r ⊗ₜ[C.R₂] (c ⊗ₜ[C.R₁] m))) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
       (c • r) ⊗ₜ[D.R₁] ((1 : D.R₁) ⊗ₜ[C.R₁] m)) := by
  simp [pullbackBaseChangeπ₂]

/-- Coherence between the level-3 pullback `pullbackMap₁₂` of the base-changed
descent isomorphism and the base change of `pullbackMap₁₂` of the original one. -/
private lemma pullbackMap_12_baseChangePhi (M : DescentDatum C) :
    (F.pullbackBaseChangeρ₂ M.M).toLinearMap ∘ₗ
      (pullbackMap₁₂ D (baseChangeAlong F.f₁ M.M) (F.baseChangePhi M)).toLinearMap =
    (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
     LinearEquiv.baseChange C.R₃ D.R₃ (ρ₁s C M.M) (ρ₂s C M.M)
       (pullbackMap₁₂ C M.M M.φ)).toLinearMap ∘ₗ
      (F.pullbackBaseChangeρ₁ M.M).toLinearMap := by
  simpa only [pullbackMap₁₂, pullbackBaseChangeπ₁, pullbackBaseChangeπ₂,
      pullbackBaseChangeρ₁, pullbackBaseChangeρ₂, baseChangePhi,
      baseChangeEquivOfCommSquare] using
    pullbackMap_baseChangeEquivOfCommSquare
      F.f₁ F.f₂ F.f₃ C.π₁ C.π₂ D.π₁ D.π₂ C.π₁₂ D.π₁₂
      F.comm_π₁ F.comm_π₂ F.comm_π₁₂
      C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
      D.ρ₁_eq_π₁₂_π₁.symm D.ρ₂_eq_π₁₂_π₂.symm
      F.comm_ρ₁ F.comm_ρ₂ M.M M.M M.φ

/-- Coherence between the level-3 pullback `pullbackMap₂₃` of the base-changed
descent isomorphism and the base change of `pullbackMap₂₃` of the original one. -/
private lemma pullbackMap_23_baseChangePhi (M : DescentDatum C) :
    (F.pullbackBaseChangeρ₃ M.M).toLinearMap ∘ₗ
      (pullbackMap₂₃ D (baseChangeAlong F.f₁ M.M) (F.baseChangePhi M)).toLinearMap =
    (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
     LinearEquiv.baseChange C.R₃ D.R₃ (ρ₂s C M.M) (ρ₃s C M.M)
       (pullbackMap₂₃ C M.M M.φ)).toLinearMap ∘ₗ
      (F.pullbackBaseChangeρ₂ M.M).toLinearMap := by
  have h := pullbackMap_baseChangeEquivOfCommSquare
    F.f₁ F.f₂ F.f₃ C.π₁ C.π₂ D.π₁ D.π₂ C.π₂₃ D.π₂₃
    F.comm_π₁ F.comm_π₂ F.comm_π₂₃
    (h₁ := C.ρ₂) (h₂ := C.ρ₃) (h₁' := D.ρ₂) (h₂' := D.ρ₃)
    rfl rfl rfl rfl F.comm_ρ₂ F.comm_ρ₃ M.M M.M M.φ
  simp only [pullbackMap₂₃, pullbackBaseChangeρ₂, pullbackBaseChangeρ₃,
    baseChangePhi, baseChangeEquivOfCommSquare, ρ₂s, ρ₃s] at h ⊢
  convert h using 1 <;> apply LinearMap.ext <;> intro x <;> rfl

/-- Coherence between the level-3 pullback `pullbackMap₁₃` of the base-changed
descent isomorphism and the base change of `pullbackMap₁₃` of the original one. -/
private lemma pullbackMap_13_baseChangePhi (M : DescentDatum C) :
    (F.pullbackBaseChangeρ₃ M.M).toLinearMap ∘ₗ
      (pullbackMap₁₃ D (baseChangeAlong F.f₁ M.M) (F.baseChangePhi M)).toLinearMap =
    (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
     LinearEquiv.baseChange C.R₃ D.R₃ (ρ₁s C M.M) (ρ₃s C M.M)
       (pullbackMap₁₃ C M.M M.φ)).toLinearMap ∘ₗ
      (F.pullbackBaseChangeρ₁ M.M).toLinearMap := by
  simpa only [pullbackMap₁₃, pullbackBaseChangeπ₁, pullbackBaseChangeπ₂,
      pullbackBaseChangeρ₁, pullbackBaseChangeρ₃, baseChangePhi,
      baseChangeEquivOfCommSquare] using
    pullbackMap_baseChangeEquivOfCommSquare
      F.f₁ F.f₂ F.f₃ C.π₁ C.π₂ D.π₁ D.π₂ C.π₁₃ D.π₁₃
      F.comm_π₁ F.comm_π₂ F.comm_π₁₃
      C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
      D.ρ₁_eq_π₁₃_π₁.symm D.ρ₃_eq_π₁₃_π₂.symm
      F.comm_ρ₁ F.comm_ρ₃ M.M M.M M.φ

/-- Naturality of the base-changed descent isomorphism `baseChangePhi` with respect
to base change of a morphism of descent data.  This is `commute_φ` for the
base-changed morphism (the three squares: `pbπ₁`, `f.commute_φ` base-changed, `pbπ₂`). -/
lemma baseChangePhi_naturality {M N : DescentDatum C} (f : M ⟶ N) :
    (F.baseChangePhi N).toLinearMap ∘ₗ
        baseChangeMap D.π₁ (baseChangeMap F.f₁ f.toLinearMap) =
      baseChangeMap D.π₂ (baseChangeMap F.f₁ f.toLinearMap) ∘ₗ
        (F.baseChangePhi M).toLinearMap := by
  simpa only [baseChangePhi, baseChangeEquivOfCommSquare,
      pullbackBaseChangeπ₁, pullbackBaseChangeπ₂, π₁s, π₂s] using
    baseChangeEquivOfCommSquare_naturality F.f₁ C.π₁ C.π₂ D.π₁ D.π₂ F.f₂
      F.comm_π₁ F.comm_π₂ M.φ N.φ f.toLinearMap f.toLinearMap f.commute_φ

end CosimplicialRingHom

/-- Base change of a descent datum along a homomorphism of cosimplicial rings.
The underlying module is `D.R₁ ⊗[C.R₁] M.M` and the descent isomorphism is
`baseChangePhi`; the cocycle condition is transported from `M`'s via the three
`pullbackMap_*_baseChangePhi` coherences and `LinearEquiv.baseChange_trans`. -/
noncomputable def DescentDatum.baseChange
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) : DescentDatum D := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  haveI : Module.Finite D.R₁ (baseChangeAlong F.f₁ M.M) :=
    Module.Finite.base_change C.R₁ D.R₁ M.M
  haveI : Module.Projective D.R₁ (baseChangeAlong F.f₁ M.M) :=
    Novikov.LinearAlgebra.baseChange_projective M.M
  refine
    { M := baseChangeAlong F.f₁ M.M
      φ := F.baseChangePhi M
      cocycle := by
        let : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
        funext z
        simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap]
        apply (F.pullbackBaseChangeρ₃ M.M).injective
        have e23 := LinearMap.congr_fun (F.pullbackMap_23_baseChangePhi M)
          (pullbackMap₁₂ D (baseChangeAlong F.f₁ M.M) (F.baseChangePhi M) z)
        have e12 := LinearMap.congr_fun (F.pullbackMap_12_baseChangePhi M) z
        have e13 := LinearMap.congr_fun (F.pullbackMap_13_baseChangePhi M) z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at e23 e12 e13 ⊢
        rw [e23, e12, e13]
        have hc : (pullbackMap₁₂ C M.M M.φ).trans (pullbackMap₂₃ C M.M M.φ) =
            pullbackMap₁₃ C M.M M.φ :=
          LinearEquiv.ext fun v => congrFun M.cocycle v
        rw [← LinearEquiv.trans_apply, ← LinearEquiv.baseChange_trans, hc] }

end Novikov.Descent.Abstract
