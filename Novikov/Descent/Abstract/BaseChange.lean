module

public import Novikov.Descent.Abstract.Descent -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.PullbackBaseChange
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Group.Ext
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Ring

/-! # Homomorphisms of cosimplicial rings and base change of descent data

A `CosimplicialRingHom C D` is a level-by-level ring homomorphism commuting with
all face maps.  Such a homomorphism lets us base change a descent datum over `C`
to a descent datum over `D` (developed later in this file).

The two main applications are:
* the coefficientwise embedding `realC (∀ i, K i) → prodRealC K`, and
* the projections `prodRealC K → realC (K i)`,

used to reduce descent over a product of fields to descent over each field. -/

@[expose] public section

namespace Novikov.Descent.Abstract

/-- A homomorphism of face-only cosimplicial rings truncated to levels 1–3:
ring maps on each level commuting with all five retained face maps. -/
structure CosimplicialRingHom (C D : CosimplicialRing) where
  /-- Component on the level-one ring. -/
  f₁ : C.R₁ →+* D.R₁
  /-- Component on the level-two ring. -/
  f₂ : C.R₂ →+* D.R₂
  /-- Component on the level-three ring. -/
  f₃ : C.R₃ →+* D.R₃
  /-- Compatibility with the first level-one face map. -/
  comm_π₁ : f₂.comp C.π₁ = D.π₁.comp f₁
  /-- Compatibility with the second level-one face map. -/
  comm_π₂ : f₂.comp C.π₂ = D.π₂.comp f₁
  /-- Compatibility with the `π₁₂` level-two face map. -/
  comm_π₁₂ : f₃.comp C.π₁₂ = D.π₁₂.comp f₂
  /-- Compatibility with the `π₁₃` level-two face map. -/
  comm_π₁₃ : f₃.comp C.π₁₃ = D.π₁₃.comp f₂
  /-- Compatibility with the `π₂₃` level-two face map. -/
  comm_π₂₃ : f₃.comp C.π₂₃ = D.π₂₃.comp f₂

namespace CosimplicialRingHom

variable {C D E : CosimplicialRing}

/-- Two cosimplicial-ring homomorphisms are equal when their three level maps
are equal. -/
@[ext]
lemma ext {F G : CosimplicialRingHom C D}
    (h₁ : F.f₁ = G.f₁) (h₂ : F.f₂ = G.f₂) (h₃ : F.f₃ = G.f₃) : F = G := by
  cases F
  cases G
  cases h₁
  cases h₂
  cases h₃
  rfl

@[simp] lemma map_π₁_apply (F : CosimplicialRingHom C D) (x : C.R₁) :
    F.f₂ (C.π₁ x) = D.π₁ (F.f₁ x) := RingHom.congr_fun F.comm_π₁ x

@[simp] lemma map_π₂_apply (F : CosimplicialRingHom C D) (x : C.R₁) :
    F.f₂ (C.π₂ x) = D.π₂ (F.f₁ x) := RingHom.congr_fun F.comm_π₂ x

@[simp] lemma map_π₁₂_apply (F : CosimplicialRingHom C D) (x : C.R₂) :
    F.f₃ (C.π₁₂ x) = D.π₁₂ (F.f₂ x) := RingHom.congr_fun F.comm_π₁₂ x

@[simp] lemma map_π₁₃_apply (F : CosimplicialRingHom C D) (x : C.R₂) :
    F.f₃ (C.π₁₃ x) = D.π₁₃ (F.f₂ x) := RingHom.congr_fun F.comm_π₁₃ x

@[simp] lemma map_π₂₃_apply (F : CosimplicialRingHom C D) (x : C.R₂) :
    F.f₃ (C.π₂₃ x) = D.π₂₃ (F.f₂ x) := RingHom.congr_fun F.comm_π₂₃ x

/-- The identity cosimplicial ring homomorphism. -/
def id (C : CosimplicialRing) : CosimplicialRingHom C C where
  f₁ := RingHom.id _
  f₂ := RingHom.id _
  f₃ := RingHom.id _
  comm_π₁ := by ext x; rfl
  comm_π₂ := by ext x; rfl
  comm_π₁₂ := by ext x; rfl
  comm_π₁₃ := by ext x; rfl
  comm_π₂₃ := by ext x; rfl

/-- Composition of cosimplicial ring homomorphisms. -/
def comp (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    CosimplicialRingHom C E where
  f₁ := G.f₁.comp F.f₁
  f₂ := G.f₂.comp F.f₂
  f₃ := G.f₃.comp F.f₃
  comm_π₁ := by ext x; simp [RingHom.comp_apply]
  comm_π₂ := by ext x; simp [RingHom.comp_apply]
  comm_π₁₂ := by ext x; simp [RingHom.comp_apply]
  comm_π₁₃ := by ext x; simp [RingHom.comp_apply]
  comm_π₂₃ := by ext x; simp [RingHom.comp_apply]

@[simp] lemma id_f₁ (C : CosimplicialRing) : (id C).f₁ = RingHom.id _ := rfl
@[simp] lemma id_f₂ (C : CosimplicialRing) : (id C).f₂ = RingHom.id _ := rfl
@[simp] lemma id_f₃ (C : CosimplicialRing) : (id C).f₃ = RingHom.id _ := rfl
@[simp] lemma comp_f₁ (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    (G.comp F).f₁ = G.f₁.comp F.f₁ := rfl
@[simp] lemma comp_f₂ (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    (G.comp F).f₂ = G.f₂.comp F.f₂ := rfl
@[simp] lemma comp_f₃ (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    (G.comp F).f₃ = G.f₃.comp F.f₃ := rfl

@[simp]
lemma comp_id (F : CosimplicialRingHom C D) : F.comp (id C) = F := by
  ext <;> rfl

@[simp]
lemma id_comp (F : CosimplicialRingHom C D) : (id D).comp F = F := by
  ext <;> rfl

@[simp]
lemma comp_assoc {H : CosimplicialRing} (F : CosimplicialRingHom C D)
    (G : CosimplicialRingHom D E) (K : CosimplicialRingHom E H) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  ext <;> rfl

end CosimplicialRingHom

open Novikov.Miscellany TensorProduct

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

/-- The first composite-face comparison is the standard commutative-square
scalar-extension equivalence. -/
private lemma pullbackBaseChangeρ₁_eq_baseChangeSquare
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    F.pullbackBaseChangeρ₁ M =
      baseChangeSquare F.f₁ C.ρ₁ D.ρ₁ F.f₃ F.comm_ρ₁ M :=
  rfl

/-- The second composite-face comparison is the standard commutative-square
scalar-extension equivalence. -/
private lemma pullbackBaseChangeρ₂_eq_baseChangeSquare
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    F.pullbackBaseChangeρ₂ M =
      baseChangeSquare F.f₁ C.ρ₂ D.ρ₂ F.f₃ F.comm_ρ₂ M :=
  rfl

/-- The third composite-face comparison is the standard commutative-square
scalar-extension equivalence. -/
private lemma pullbackBaseChangeρ₃_eq_baseChangeSquare
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    F.pullbackBaseChangeρ₃ M =
      baseChangeSquare F.f₁ C.ρ₃ D.ρ₃ F.f₃ F.comm_ρ₃ M :=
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
  rw [baseChange_assoc_eq_tmul C.π₁ F.f₂ F.comm_π₁ M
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
  rw [baseChange_assoc_eq_tmul C.π₂ F.f₂ F.comm_π₂ M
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
          rw [baseChange_assoc_eq_tmul C.π₁ F.f₂ F.comm_π₁ M.M (s • r) (1 : C.R₂) m]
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

private lemma pullbackBaseChangeπ₁Assoc_symm_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (m : M) :
    (F.pullbackBaseChangeπ₁Assoc M).symm
      ((letI : Algebra C.R₁ D.R₂ := (D.π₁.comp F.f₁).toAlgebra
        r ⊗ₜ[C.R₁] m)) =
      (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
       letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       r ⊗ₜ[D.R₁] ((1 : D.R₁) ⊗ₜ[C.R₁] m)) := by
  rw [pullbackBaseChangeπ₁Assoc]
  simp only [LinearEquiv.symm_trans_apply]
  rw [baseChange_assoc_eq_symm_tmul C.π₁ F.f₂ F.comm_π₁ M r m]
  rw [pullbackBaseChangeπ₁_symm_tmul]

private lemma pullbackBaseChangeπ₂Assoc_symm_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₂) (m : M) :
    (F.pullbackBaseChangeπ₂Assoc M).symm
      ((letI : Algebra C.R₁ D.R₂ := (D.π₂.comp F.f₁).toAlgebra
        r ⊗ₜ[C.R₁] m)) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       r ⊗ₜ[D.R₁] ((1 : D.R₁) ⊗ₜ[C.R₁] m)) := by
  rw [pullbackBaseChangeπ₂Assoc]
  simp only [LinearEquiv.symm_trans_apply]
  rw [baseChange_assoc_eq_symm_tmul C.π₂ F.f₂ F.comm_π₂ M r m]
  rw [pullbackBaseChangeπ₂_symm_tmul]

private lemma pullbackBaseChangeρ₁_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₃) (s : D.R₁) (m : M) :
    F.pullbackBaseChangeρ₁ M
      ((letI : Algebra D.R₁ D.R₃ := D.ρ₁.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
       letI : Algebra C.R₁ C.R₃ := C.ρ₁.toAlgebra
       letI : Algebra D.R₁ D.R₃ := D.ρ₁.toAlgebra
       (s • r) ⊗ₜ[C.R₃] ((1 : C.R₃) ⊗ₜ[C.R₁] m)) := by
  simp [pullbackBaseChangeρ₁]

private lemma pullbackBaseChangeρ₂_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₃) (s : D.R₁) (m : M) :
    F.pullbackBaseChangeρ₂ M
      ((letI : Algebra D.R₁ D.R₃ := D.ρ₂.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
       letI : Algebra C.R₁ C.R₃ := C.ρ₂.toAlgebra
       letI : Algebra D.R₁ D.R₃ := D.ρ₂.toAlgebra
       (s • r) ⊗ₜ[C.R₃] ((1 : C.R₃) ⊗ₜ[C.R₁] m)) := by
  simp [pullbackBaseChangeρ₂]

private lemma pullbackBaseChangeρ₃_tmul
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : D.R₃) (s : D.R₁) (m : M) :
    F.pullbackBaseChangeρ₃ M
      ((letI : Algebra D.R₁ D.R₃ := D.ρ₃.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
       letI : Algebra C.R₁ C.R₃ := C.ρ₃.toAlgebra
       letI : Algebra D.R₁ D.R₃ := D.ρ₃.toAlgebra
       (s • r) ⊗ₜ[C.R₃] ((1 : C.R₃) ⊗ₜ[C.R₁] m)) := by
  simp [pullbackBaseChangeρ₃]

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

/-- Naturality of the comparison equivalence `pullbackBaseChangeπ₁` with respect to
base change of a morphism of descent data. -/
private lemma pbπ₁_naturality {M N : DescentDatum C} (f : M ⟶ N) :
    (F.pullbackBaseChangeπ₁ N.M).toLinearMap ∘ₗ
        baseChangeMap D.π₁ (baseChangeMap F.f₁ f.toLinearMap) =
      baseChangeMap F.f₂ (baseChangeMap C.π₁ f.toLinearMap) ∘ₗ
        (F.pullbackBaseChangeπ₁ M.M).toLinearMap :=
  baseChangeSquare_naturality F.f₁ C.π₁ D.π₁ F.f₂ F.comm_π₁.symm f.toLinearMap

/-- Naturality of the comparison equivalence `pullbackBaseChangeπ₂` with respect to
base change of a morphism of descent data. -/
private lemma pbπ₂_naturality {M N : DescentDatum C} (f : M ⟶ N) :
    (F.pullbackBaseChangeπ₂ N.M).toLinearMap ∘ₗ
        baseChangeMap D.π₂ (baseChangeMap F.f₁ f.toLinearMap) =
      baseChangeMap F.f₂ (baseChangeMap C.π₂ f.toLinearMap) ∘ₗ
        (F.pullbackBaseChangeπ₂ M.M).toLinearMap :=
  baseChangeSquare_naturality F.f₁ C.π₂ D.π₂ F.f₂ F.comm_π₂.symm f.toLinearMap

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
    Novikov.Miscellany.baseChange_projective M.M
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

/-- The carrier equivalence from the stored base-change datum to the canonical
scalar-extension tensor product.  This only transports the module-instance
presentation; its underlying function is the identity. -/
noncomputable def DescentDatum.baseChangeCarrierEquiv
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) :
    (M.baseChange F).M ≃ₗ[D.R₁] baseChangeAlong F.f₁ M.M := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let rawAdd : AddCommGroup (baseChangeAlong F.f₁ M.M) := inferInstance
  let rawMod : Module D.R₁ (baseChangeAlong F.f₁ M.M) := inferInstance
  let N := M.baseChange F
  letI : AddCommGroup N.M := N.instAddCommGroup
  letI : Module D.R₁ N.M := N.instModule
  have hadd : N.instAddCommGroup = rawAdd := by
    apply AddCommGroup.ext
    rfl
  have hmod : N.instModule = rawMod := by
    apply Module.ext
    rfl
  exact
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intro x y; cases hadd.symm; cases hmod.symm; rfl
      map_smul' := by intro r x; cases hadd.symm; cases hmod.symm; rfl }

/-- The base-change carrier equivalence is the identity on elements. -/
@[simp]
lemma DescentDatum.baseChangeCarrierEquiv_apply
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) (x : (M.baseChange F).M) :
    M.baseChangeCarrierEquiv F x = x :=
  rfl

/-- The inverse base-change carrier equivalence is the identity on elements. -/
@[simp]
lemma DescentDatum.baseChangeCarrierEquiv_symm_apply
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) (x : baseChangeAlong F.f₁ M.M) :
    (M.baseChangeCarrierEquiv F).symm x = x :=
  rfl

/-- The carrier of descent base change is the standard tensor product. -/
lemma DescentDatum.baseChange_M
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) :
    (M.baseChange F).M =
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       D.R₁ ⊗[C.R₁] M.M) :=
  rfl

/-- The descent isomorphism of a base-changed datum is the canonical
pullback/base-change comparison. -/
@[simp]
lemma DescentDatum.baseChange_φ
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) :
    (M.baseChange F).φ = F.baseChangePhi M :=
  rfl

/-- Base change of a morphism of descent data along a homomorphism of cosimplicial
rings.  The underlying linear map is `LinearMap.baseChange D.R₁ f.toLinearMap`; the
`commute_φ` condition is `baseChangePhi_naturality`. -/
noncomputable def DescentDatum.Hom.baseChange
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f : M ⟶ N) :
    M.baseChange F ⟶ N.baseChange F := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  refine { toLinearMap := LinearMap.baseChange D.R₁ f.toLinearMap, commute_φ := ?_ }
  exact F.baseChangePhi_naturality f

/-- The underlying linear map of descent base change is standard scalar
extension of the original descent morphism. -/
@[simp]
lemma DescentDatum.Hom.baseChange_toLinearMap
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f : M ⟶ N) :
    (f.baseChange F).toLinearMap =
      Novikov.Miscellany.baseChangeMap F.f₁ f.toLinearMap :=
  rfl

/-- Descent base change of a morphism on a pure tensor. -/
@[simp]
lemma DescentDatum.Hom.baseChange_tmul
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f : M ⟶ N) (d : D.R₁) (m : M.M) :
    f.baseChange F
        (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
         d ⊗ₜ[C.R₁] m) =
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       d ⊗ₜ[C.R₁] f m) :=
  Novikov.Miscellany.baseChangeMap_tmul F.f₁ f.toLinearMap d m

/-- Descent base change preserves the zero morphism. -/
lemma DescentDatum.Hom.baseChange_zero
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M N : DescentDatum C) :
    (0 : M ⟶ N).baseChange F = 0 := by
  apply DescentDatum.hom_ext
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact LinearMap.baseChange_zero

/-- Descent base change preserves addition of morphisms. -/
lemma DescentDatum.Hom.baseChange_add
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f g : M ⟶ N) :
    (f + g).baseChange F = f.baseChange F + g.baseChange F := by
  apply DescentDatum.hom_ext
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact LinearMap.baseChange_add f.toLinearMap g.toLinearMap

open CategoryTheory in
/-- Base change of descent data along a homomorphism of cosimplicial rings, as a
functor `DescentDatum C ⥤ DescentDatum D`. -/
noncomputable def baseChangeFunctor {C D : CosimplicialRing} (F : CosimplicialRingHom C D) :
    DescentDatum C ⥤ DescentDatum D where
  obj M := M.baseChange F
  map f := DescentDatum.Hom.baseChange F f
  map_id M := by
    apply DescentDatum.hom_ext
    let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    change LinearMap.baseChange D.R₁ (LinearMap.id) = LinearMap.id
    exact LinearMap.baseChange_id
  map_comp f g := by
    apply DescentDatum.hom_ext
    let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    change LinearMap.baseChange D.R₁ (g.toLinearMap ∘ₗ f.toLinearMap) =
      LinearMap.baseChange D.R₁ g.toLinearMap ∘ₗ LinearMap.baseChange D.R₁ f.toLinearMap
    exact LinearMap.baseChange_comp _ _

@[simp]
lemma baseChangeFunctor_obj {C D : CosimplicialRing}
    (F : CosimplicialRingHom C D) (M : DescentDatum C) :
    (baseChangeFunctor F).obj M = M.baseChange F :=
  rfl

@[simp]
lemma baseChangeFunctor_map {C D : CosimplicialRing}
    (F : CosimplicialRingHom C D) {M N : DescentDatum C} (f : M ⟶ N) :
    (baseChangeFunctor F).map f = f.baseChange F :=
  rfl

/-- Base change is additive on descent morphisms. -/
noncomputable instance baseChangeFunctorAdditive
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D) :
    (baseChangeFunctor F).Additive where
  map_add := by
    intro M N f g
    exact DescentDatum.Hom.baseChange_add F f g

/-! ### Composition of base change -/

section BaseChangeComp

open CategoryTheory

universe u

variable {C D E : CosimplicialRing.{u, u, u}}

private lemma pullbackBaseChangeπ₂_comp
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C)
    (r : E.R₂) (s : E.R₁) (t : D.R₁) (y : π₂s C M.M) :
    let H := G.comp F
    let e := baseChangeAssoc F.f₁ G.f₁ M.M
    let aD : D.R₂ := D.π₁ t
    let aE : E.R₂ := E.π₁ s * r
    let rH : E.R₂ := E.π₁ (G.f₁ t * s) * r
    H.pullbackBaseChangeπ₂ M.M |>.symm
        (letI : Algebra C.R₂ E.R₂ := H.f₂.toAlgebra
         rH ⊗ₜ[C.R₂] y) =
      (baseChangeMap E.π₂ e.toLinearMap)
        (G.pullbackBaseChangeπ₂ (M.baseChange F).M |>.symm
          (letI : Algebra D.R₂ E.R₂ := G.f₂.toAlgebra
           aE ⊗ₜ[D.R₂]
            (F.pullbackBaseChangeπ₂ M.M |>.symm
              (letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
               aD ⊗ₜ[C.R₂] y)))) := by
  dsimp only
  let H := G.comp F
  let e := baseChangeAssoc F.f₁ G.f₁ M.M
  let aD : D.R₂ := D.π₁ t
  let aE : E.R₂ := E.π₁ s * r
  let rH : E.R₂ := E.π₁ (G.f₁ t * s) * r
  let mkH :=
    letI : Algebra C.R₂ E.R₂ := H.f₂.toAlgebra
    TensorProduct.mk C.R₂ E.R₂ (π₂s C M.M) rH
  let lhs : π₂s C M.M →+ π₂s E (M.baseChange H).M :=
    (H.pullbackBaseChangeπ₂ M.M).symm.toLinearMap.toAddMonoidHom.comp
      mkH.toAddMonoidHom
  let mkF :=
    letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
    TensorProduct.mk C.R₂ D.R₂ (π₂s C M.M) aD
  let fMap : π₂s C M.M →+ π₂s D (M.baseChange F).M :=
    (F.pullbackBaseChangeπ₂ M.M).symm.toLinearMap.toAddMonoidHom.comp
      mkF.toAddMonoidHom
  let mkG :=
    letI : Algebra D.R₂ E.R₂ := G.f₂.toAlgebra
    TensorProduct.mk D.R₂ E.R₂ (π₂s D (M.baseChange F).M) aE
  let gMap : π₂s D (M.baseChange F).M →+
      π₂s E ((M.baseChange F).baseChange G).M :=
    (G.pullbackBaseChangeπ₂ (M.baseChange F).M).symm.toLinearMap.toAddMonoidHom.comp
      mkG.toAddMonoidHom
  let bcMap := (baseChangeMap E.π₂ e.toLinearMap).toAddMonoidHom
  let rhs : π₂s C M.M →+ π₂s E (M.baseChange H).M :=
    bcMap.comp (gMap.comp fMap)
  change lhs y = rhs y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c m =>
      simp only [lhs, rhs, bcMap, gMap, mkG, fMap, mkF, mkH]
      change (H.pullbackBaseChangeπ₂ M.M).symm
          (letI : Algebra C.R₂ E.R₂ := H.f₂.toAlgebra
           rH ⊗ₜ[C.R₂]
            (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
             c ⊗ₜ[C.R₁] m)) =
        (baseChangeMap E.π₂ e.toLinearMap)
          ((G.pullbackBaseChangeπ₂ (M.baseChange F).M).symm
            (letI : Algebra D.R₂ E.R₂ := G.f₂.toAlgebra
             aE ⊗ₜ[D.R₂]
              ((F.pullbackBaseChangeπ₂ M.M).symm
                (letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
                 aD ⊗ₜ[C.R₂]
                  (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
                   c ⊗ₜ[C.R₁] m)))))
      have hF := F.pullbackBaseChangeπ₂_symm_tmul' M.M (D.π₁ t) c m
      with_reducible erw [hF]
      let mD : (M.baseChange F).M :=
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        (1 : D.R₁) ⊗ₜ[C.R₁] m
      let cD : D.R₂ := F.f₂ c * D.π₁ t
      have hG := G.pullbackBaseChangeπ₂_symm_tmul'
        (M.baseChange F).M (E.π₁ s * r) cD mD
      dsimp only [cD, mD] at hG
      with_reducible erw [hG]
      let H := G.comp F
      have hH := H.pullbackBaseChangeπ₂_symm_tmul' M.M
        (E.π₁ (G.f₁ t * s) * r) c m
      dsimp only [H] at hH
      with_reducible erw [hH]
      erw [baseChangeMap_tmul]
      have ha := baseChange_assoc_tmul F.f₁ G.f₁
        (1 : E.R₁) (1 : D.R₁) m
      with_reducible erw [ha]
      with_reducible
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
          map_one, one_mul]
      congr 1
      change G.f₂ (F.f₂ c) * (E.π₁ (G.f₁ t * s) * r) =
        G.f₂ (F.f₂ c * D.π₁ t) * (E.π₁ s * r)
      rw [map_mul, map_mul, G.map_π₁_apply]
      ring

/-- Iterated base change of a descent datum agrees with base change along the
composite cosimplicial ring homomorphism. -/
noncomputable def DescentDatum.baseChangeCompIso
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (M.baseChange F).baseChange G ≅ M.baseChange (G.comp F) := by
  let e := baseChangeAssoc F.f₁ G.f₁ M.M
  let f : (M.baseChange F).baseChange G ⟶ M.baseChange (G.comp F) :=
    { toLinearMap := e.toLinearMap
      commute_φ := by
        let L := (M.baseChange (G.comp F)).φ.toLinearMap ∘ₗ
          baseChangeMap E.π₁ e.toLinearMap
        let R := baseChangeMap E.π₂ e.toLinearMap ∘ₗ
          ((M.baseChange F).baseChange G).φ.toLinearMap
        change L = R
        apply LinearMap.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | add x y hx hy =>
            simp only [L.map_add, hx, hy]
            exact (R.map_add x y).symm
        | tmul r y =>
            induction y using TensorProduct.inductionOn with
            | add y z hy hz =>
                simp only [TensorProduct.tmul_add, L.map_add, hy, hz]
                exact (R.map_add _ _).symm
            | tmul s z =>
                induction z using TensorProduct.inductionOn with
                | add z w hz hw =>
                    simp only [TensorProduct.tmul_add, L.map_add, hz, hw]
                    exact (R.map_add _ _).symm
                | tmul t m =>
                    change (G.comp F).baseChangePhi M
                        (baseChangeMap E.π₁ e.toLinearMap _) =
                      baseChangeMap E.π₂ e.toLinearMap
                        (G.baseChangePhi (M.baseChange F) _)
                    erw [baseChangeMap_tmul E.π₁ e.toLinearMap]
                    have he := baseChange_assoc_tmul F.f₁ G.f₁ s t m
                    with_reducible erw [he]
                    change (G.comp F).baseChangePhi M _ =
                      baseChangeMap E.π₂
                        (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap
                        (G.baseChangePhi (M.baseChange F) _)
                    have hH := (G.comp F).baseChangePhi_tmul M r
                      (G.f₁ t * s) m
                    with_reducible erw [hH]
                    have hG := G.baseChangePhi_tmul (M.baseChange F) r s
                      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
                       t ⊗ₜ[C.R₁] m)
                    with_reducible erw [hG]
                    have hF := F.baseChangePhi_tmul M (1 : D.R₂) t m
                    with_reducible erw [hF]
                    let y : π₂s C M.M := M.φ
                      (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                       (1 : C.R₂) ⊗ₜ[C.R₁] m)
                    have hcomp := pullbackBaseChangeπ₂_comp F G M r s t y
                    dsimp only at hcomp
                    with_reducible
                      simpa only [y, Algebra.smul_def,
                        RingHom.algebraMap_toAlgebra, mul_one] using hcomp }
  exact DescentDatum.isoOfLinearEquiv f e rfl

/-- The forward underlying map of the composite-base-change comparison is the
standard scalar-extension associativity map. -/
@[simp]
lemma DescentDatum.baseChangeCompIso_hom_toLinearMap
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (M.baseChangeCompIso F G).hom.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap :=
  rfl

/-- The inverse underlying map of the composite-base-change comparison is the
inverse scalar-extension associativity map. -/
@[simp]
lemma DescentDatum.baseChangeCompIso_inv_toLinearMap
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (M.baseChangeCompIso F G).inv.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).symm.toLinearMap :=
  rfl

end BaseChangeComp

end Novikov.Descent.Abstract
