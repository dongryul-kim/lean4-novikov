module

public import Novikov.Descent.Abstract.Basic -- shake: keep (descent generators)
public import Novikov.Descent.Abstract.Category
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face identities)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
public import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (commutative squares)
public import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (pullback coherence)
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (bundled base change)
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Novikov.LinearAlgebra.LinearMap -- shake: keep (inverting a square)

/-!
# Pullback compatibility and the cocycle for base change
-/

@[expose] public section

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra TensorProduct

namespace CosimplicialRing.Hom

variable {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)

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
noncomputable def baseChangeφ (M : DescentDatum C) :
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
lemma baseChangeφ_eq_baseChangeEquivOfCommSquare (M : DescentDatum C) :
    F.baseChangeφ M =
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
lemma baseChangeφ_tmul (M : DescentDatum C)
    (r : D.R₂) (s : D.R₁) (m : M.M) :
    F.baseChangeφ M
      ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (F.pullbackBaseChangeπ₂ M.M).symm
        ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
          letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
          (s • r) ⊗ₜ[C.R₂]
            (M.φ ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
              (1 : C.R₂) ⊗ₜ[C.R₁] m))))) := by
  simp only [baseChangeφ, LinearEquiv.trans_apply]
  rw [pullbackBaseChangeπ₁_tmul, LinearEquiv.baseChange_tmul]

/-- Pure-tensor formula for the inverse of the base-changed descent
isomorphism. -/
lemma baseChangeφ_symm_tmul (M : DescentDatum C)
    (r : D.R₂) (s : D.R₁) (m : M.M) :
    (F.baseChangeφ M).symm
      ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] m))) =
      (F.pullbackBaseChangeπ₁ M.M).symm
        ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
          letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
          (s • r) ⊗ₜ[C.R₂]
            (M.φ.symm ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
              (1 : C.R₂) ⊗ₜ[C.R₁] m))))) := by
  dsimp [baseChangeφ]
  rw [pullbackBaseChangeπ₂_tmul]
  rw [LinearEquiv.baseChange_symm_tmul]

/-- The descent isomorphism on `M.baseChange F`, transported along the two
scalar-extension associativity identifications, is the pullback of the descent isomorphism
of `M` along `F.f₂`. -/
lemma baseChangeφ_assoc (M : DescentDatum C) :
    (baseChangeAssoc F.f₁ D.π₂ M.M).toLinearMap ∘ₗ
      (F.baseChangeφ M).toLinearMap =
    (pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M M.M M.φ).toLinearMap ∘ₗ
      (baseChangeAssoc F.f₁ D.π₁ M.M).toLinearMap := by
  unfold baseChangeφ pullbackBaseChangeπ₁ pullbackBaseChangeπ₂
  rw [← baseChangeSquare_symm _ _ _ _ F.comm_π₁, ← baseChangeSquare_symm _ _ _ _ F.comm_π₂]
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeSquare, pullbackMap,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm]

/-- Inverse form of `baseChangeφ_assoc`: after the same associativity
identifications, the inverse of the base-changed descent isomorphism is the
inverse pullback of the original descent isomorphism. -/
lemma baseChangeφ_assoc_symm (M : DescentDatum C) :
    (baseChangeAssoc F.f₁ D.π₁ M.M).toLinearMap ∘ₗ
      (F.baseChangeφ M).symm.toLinearMap =
    (pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M M.M M.φ).symm.toLinearMap ∘ₗ
      (baseChangeAssoc F.f₁ D.π₂ M.M).toLinearMap := by
  exact linearMap_comp_symm_of_comp (B := F.baseChangeφ M)
    (C := pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M M.M M.φ)
    (F.baseChangeφ_assoc M)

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
private lemma pullbackMap₁₂_baseChangeφ (M : DescentDatum C) :
    (F.pullbackBaseChangeρ₂ M.M).toLinearMap ∘ₗ
      (pullbackMap₁₂ D (baseChangeAlong F.f₁ M.M) (F.baseChangeφ M)).toLinearMap =
    (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
     LinearEquiv.baseChange C.R₃ D.R₃ (ρ₁s C M.M) (ρ₂s C M.M)
       (pullbackMap₁₂ C M.M M.φ)).toLinearMap ∘ₗ
      (F.pullbackBaseChangeρ₁ M.M).toLinearMap := by
  simpa only [pullbackMap₁₂, pullbackBaseChangeπ₁, pullbackBaseChangeπ₂,
      pullbackBaseChangeρ₁, pullbackBaseChangeρ₂, baseChangeφ,
      baseChangeEquivOfCommSquare] using
    pullbackMap_baseChangeEquivOfCommSquare
      F.f₁ F.f₂ F.f₃ C.π₁ C.π₂ D.π₁ D.π₂ C.π₁₂ D.π₁₂
      F.comm_π₁ F.comm_π₂ F.comm_π₁₂
      C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
      D.ρ₁_eq_π₁₂_π₁.symm D.ρ₂_eq_π₁₂_π₂.symm
      F.comm_ρ₁ F.comm_ρ₂ M.M M.M M.φ

/-- Coherence between the level-3 pullback `pullbackMap₂₃` of the base-changed
descent isomorphism and the base change of `pullbackMap₂₃` of the original one. -/
private lemma pullbackMap₂₃_baseChangeφ (M : DescentDatum C) :
    (F.pullbackBaseChangeρ₃ M.M).toLinearMap ∘ₗ
      (pullbackMap₂₃ D (baseChangeAlong F.f₁ M.M) (F.baseChangeφ M)).toLinearMap =
    (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
     LinearEquiv.baseChange C.R₃ D.R₃ (ρ₂s C M.M) (ρ₃s C M.M)
       (pullbackMap₂₃ C M.M M.φ)).toLinearMap ∘ₗ
      (F.pullbackBaseChangeρ₂ M.M).toLinearMap := by
  simpa only [pullbackMap₂₃, pullbackBaseChangeπ₁, pullbackBaseChangeπ₂,
      pullbackBaseChangeρ₂, pullbackBaseChangeρ₃, baseChangeφ,
      baseChangeEquivOfCommSquare] using
    pullbackMap_baseChangeEquivOfCommSquare
      F.f₁ F.f₂ F.f₃ C.π₁ C.π₂ D.π₁ D.π₂ C.π₂₃ D.π₂₃
      F.comm_π₁ F.comm_π₂ F.comm_π₂₃
      C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm
      D.ρ₂_eq_π₂₃_π₁.symm D.ρ₃_eq_π₂₃_π₂.symm
      F.comm_ρ₂ F.comm_ρ₃ M.M M.M M.φ

/-- Coherence between the level-3 pullback `pullbackMap₁₃` of the base-changed
descent isomorphism and the base change of `pullbackMap₁₃` of the original one. -/
private lemma pullbackMap₁₃_baseChangeφ (M : DescentDatum C) :
    (F.pullbackBaseChangeρ₃ M.M).toLinearMap ∘ₗ
      (pullbackMap₁₃ D (baseChangeAlong F.f₁ M.M) (F.baseChangeφ M)).toLinearMap =
    (letI : Algebra C.R₃ D.R₃ := F.f₃.toAlgebra
     LinearEquiv.baseChange C.R₃ D.R₃ (ρ₁s C M.M) (ρ₃s C M.M)
       (pullbackMap₁₃ C M.M M.φ)).toLinearMap ∘ₗ
      (F.pullbackBaseChangeρ₁ M.M).toLinearMap := by
  simpa only [pullbackMap₁₃, pullbackBaseChangeπ₁, pullbackBaseChangeπ₂,
      pullbackBaseChangeρ₁, pullbackBaseChangeρ₃, baseChangeφ,
      baseChangeEquivOfCommSquare] using
    pullbackMap_baseChangeEquivOfCommSquare
      F.f₁ F.f₂ F.f₃ C.π₁ C.π₂ D.π₁ D.π₂ C.π₁₃ D.π₁₃
      F.comm_π₁ F.comm_π₂ F.comm_π₁₃
      C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
      D.ρ₁_eq_π₁₃_π₁.symm D.ρ₃_eq_π₁₃_π₂.symm
      F.comm_ρ₁ F.comm_ρ₃ M.M M.M M.φ

/-- Naturality of the base-changed descent isomorphism `baseChangeφ` with respect
to base change of a morphism of descent data.  This is `commute_φ` for the
base-changed morphism (the three squares: `pbπ₁`, `f.commute_φ` base-changed, `pbπ₂`). -/
lemma baseChangeφ_naturality {M N : DescentDatum C} (f : M ⟶ N) :
    (F.baseChangeφ N).toLinearMap ∘ₗ
        baseChangeMap D.π₁ (baseChangeMap F.f₁ f.toLinearMap) =
      baseChangeMap D.π₂ (baseChangeMap F.f₁ f.toLinearMap) ∘ₗ
        (F.baseChangeφ M).toLinearMap := by
  simpa only [baseChangeφ, baseChangeEquivOfCommSquare,
      pullbackBaseChangeπ₁, pullbackBaseChangeπ₂, π₁s, π₂s] using
    baseChangeEquivOfCommSquare_naturality F.f₁ C.π₁ C.π₂ D.π₁ D.π₂ F.f₂
      F.comm_π₁ F.comm_π₂ M.φ N.φ f.toLinearMap f.toLinearMap f.commute_φ

end CosimplicialRing.Hom

/-- Base change of a descent datum along a homomorphism of cosimplicial rings.
The underlying module is `D.R₁ ⊗[C.R₁] M.M` and the descent isomorphism is
`baseChangeφ`; the cocycle condition is transported from `M`'s via the three
face comparison identities and `LinearEquiv.baseChange_trans`. -/
noncomputable def DescentDatum.baseChange
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    (M : DescentDatum C) : DescentDatum D where
  toFiniteProjectiveModule := M.toFiniteProjectiveModule.baseChange F.f₁
  φ := F.baseChangeφ M
  cocycle := by
    dsimp +instances only [FiniteProjectiveModule.baseChange]
    let := F.f₃.toAlgebra
    refine LinearEquiv.ext fun z => ?_
    rw [LinearEquiv.trans_apply]
    apply (F.pullbackBaseChangeρ₃ M.M).injective
    have e23 := LinearMap.congr_fun (F.pullbackMap₂₃_baseChangeφ M)
      (pullbackMap₁₂ D (baseChangeAlong F.f₁ M.M) (F.baseChangeφ M) z)
    have e12 := LinearMap.congr_fun (F.pullbackMap₁₂_baseChangeφ M) z
    have e13 := LinearMap.congr_fun (F.pullbackMap₁₃_baseChangeφ M) z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at e23 e12 e13
    rw [e23, e12, e13, ← LinearEquiv.trans_apply, ← LinearEquiv.baseChange_trans, M.cocycle]

end Novikov.Descent.Abstract
