module

public import Novikov.Descent.Abstract.Descent.Basic
public import Novikov.Descent.Abstract.Descent.Pullback -- shake: keep (pullback naturality)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (coefficient maps)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (compatible automorphisms)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear action)
public import Novikov.LinearAlgebra.Semilinear.Coherence

/-!
# Semilinear actions and descent pullbacks

An automorphism fixing a face map commutes with pullback along that face. The cocycle
then makes the induced action at the third vertex independent of the path to that vertex.
It also gives the left square `DescentDatum.π₁₃Star_delta` of the recovery diagram.
-/

@[expose] public section

open Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

/-- Pullback along `g` commutes with an automorphism fixing the image of `g`. -/
lemma pullbackMap_baseChangeSemilinearSelfEquiv
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (σ : R₃ ≃+* R₃) (hσg : RingEquivFixes σ g)
    (hσ1 : RingEquivFixes σ h₁) (hσ2 : RingEquivFixes σ h₂)
    {M N : Type*} [AddCommGroup M] [Module R₁ M] [AddCommGroup N] [Module R₁ N]
    (φ : baseChangeAlong f₁ M ≃ₗ[R₂] baseChangeAlong f₂ N) (x : baseChangeAlong h₁ M) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M N φ (baseChangeSemilinearSelfEquiv h₁ σ hσ1 M x) =
      baseChangeSemilinearSelfEquiv h₂ σ hσ2 N (pullbackMap f₁ f₂ g hh₁ hh₂ M N φ x) := by
  subst h₁ h₂
  let := g.toAlgebra
  obtain ⟨y, rfl⟩ := (baseChangeAssoc f₁ g M).surjective x
  rw [baseChangeSemilinearSelfEquiv_baseChange_assoc f₁ g σ hσg]
  simp only [pullbackMap, baseChangeAssocOfEq_rfl, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rw [baseChangeSemilinearSelfEquiv_baseChange_comm g σ hσg φ,
    baseChangeSemilinearSelfEquiv_baseChange_assoc f₂ g σ hσg]

namespace DescentDatum

variable {C : CosimplicialRing} (M : DescentDatum C)

/-- Conjugating the coefficient action through the `13` or `23` pullback gives the same
map at the third vertex. -/
lemma pullbackMap₁₃_conj_eq_pullbackMap₂₃_conj (σ : C.R₃ ≃+* C.R₃)
    (hπ : RingEquivFixes σ C.π₁₂) (h₁ : RingEquivFixes σ C.ρ₁)
    (h₂ : RingEquivFixes σ C.ρ₂) (y : ρ₃s C M.M) :
    pullbackMap₁₃ C M.M M.φ
        (baseChangeSemilinearSelfEquiv C.ρ₁ σ h₁ M.M ((pullbackMap₁₃ C M.M M.φ).symm y)) =
      pullbackMap₂₃ C M.M M.φ
        (baseChangeSemilinearSelfEquiv C.ρ₂ σ h₂ M.M ((pullbackMap₂₃ C M.M M.φ).symm y)) := by
  rw [← M.cocycle_symm_apply y, ← M.cocycle_apply]
  unfold pullbackMap₁₂
  rw [pullbackMap_baseChangeSemilinearSelfEquiv _ _ _ _ _ σ hπ h₁ h₂,
    LinearEquiv.apply_symm_apply]

/-- A face intertwining the coefficient automorphisms also intertwines the conjugated
semilinear actions. This applies to both the `13` and `23` faces. -/
lemma baseChangeAlongHom_conj (g : C.R₂ →+* C.R₃)
    {ρ : C.R₁ →+* C.R₃} (h₁ : g.comp C.π₁ = ρ) (h₂ : g.comp C.π₂ = C.ρ₃)
    (τ : C.R₂ ≃+* C.R₂) (σ : C.R₃ ≃+* C.R₃)
    (hτ : RingEquivFixes τ C.π₁) (hσ : RingEquivFixes σ ρ)
    (hg : RingEquivIntertwines τ σ g) (x : π₂s C M.M) :
    baseChangeAlongHom C.π₂ g h₂ M.M
        (M.φ (baseChangeSemilinearSelfEquiv C.π₁ τ hτ M.M (M.φ.symm x))) =
      pullbackMap C.π₁ C.π₂ g h₁ h₂ M.M M.M M.φ
        (baseChangeSemilinearSelfEquiv ρ σ hσ M.M
          ((pullbackMap C.π₁ C.π₂ g h₁ h₂ M.M M.M M.φ).symm
            (baseChangeAlongHom C.π₂ g h₂ M.M x))) := by
  obtain ⟨w, rfl⟩ := M.φ.surjective x
  rw [LinearEquiv.symm_apply_apply, ← pullbackMap_baseChangeAlongHom C.π₁ C.π₂ g h₁ h₂,
    ← pullbackMap_baseChangeAlongHom C.π₁ C.π₂ g h₁ h₂, LinearEquiv.symm_apply_apply,
    baseChangeAlongHom_baseChangeSemilinearSelfEquiv _ _ _ _ _ hτ hσ hg]

/-- The bottom inclusion `π₂^* M → ρ₃^* M` is `π₂₃^* φ ∘ π₁₂^*`. -/
noncomputable def recoverBottomMap : π₂s C M.M →ₛₗ[C.π₁₂] ρ₃s C M.M :=
  (pullbackMap₂₃ C M.M M.φ).toLinearMap.comp (C.π₁₂Star M.M)

lemma recoverBottomMap_apply (x : π₂s C M.M) :
    M.recoverBottomMap x = pullbackMap₂₃ C M.M M.φ (C.π₁₂Star M.M x) := rfl

/-- Pullback sends a generator at the first vertex to the extension of `delta`. -/
lemma pullbackMap_unit (g : C.R₂ →+* C.R₃) {ρ ρ' : C.R₁ →+* C.R₃}
    (h₁ : g.comp C.π₁ = ρ) (h₂ : g.comp C.π₂ = ρ') (m : M.M) :
    pullbackMap C.π₁ C.π₂ g h₁ h₂ M.M M.M M.φ (baseChangeUnit ρ m) =
      baseChangeAlongHom C.π₂ g h₂ M.M (M.delta m) := by
  rw [← baseChangeAlongHom_unit C.π₁ g h₁, pullbackMap_baseChangeAlongHom]
  rfl

@[simp]
lemma recoverBottomMap_unit (m : M.M) :
    M.recoverBottomMap (baseChangeUnit C.π₂ m) = C.π₂₃Star M.M (M.delta m) := by
  rw [recoverBottomMap_apply, C.π₁₂Star_unit]
  exact M.pullbackMap_unit C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm m

/-- The left square of the recovery diagram commutes over any cosimplicial ring. -/
lemma π₁₃Star_delta (m : M.M) :
    C.π₁₃Star M.M (M.delta m) = M.recoverBottomMap (M.delta m) := by
  have h₁₂ : pullbackMap₁₂ C M.M M.φ (baseChangeUnit C.ρ₁ m) = C.π₁₂Star M.M (M.delta m) :=
    M.pullbackMap_unit C.π₁₂ C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm m
  have h₁₃ : pullbackMap₁₃ C M.M M.φ (baseChangeUnit C.ρ₁ m) = C.π₁₃Star M.M (M.delta m) :=
    M.pullbackMap_unit C.π₁₃ C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm m
  rw [recoverBottomMap_apply, ← h₁₂, M.cocycle_apply, h₁₃]

/-- An automorphism fixing the `12` face acts trivially on the image of the bottom map. -/
lemma conj_recoverBottomMap (σ : C.R₃ ≃+* C.R₃) (hπ : RingEquivFixes σ C.π₁₂)
    (hρ : RingEquivFixes σ C.ρ₂) (x : π₂s C M.M) :
    pullbackMap₂₃ C M.M M.φ
        (baseChangeSemilinearSelfEquiv C.ρ₂ σ hρ M.M
          ((pullbackMap₂₃ C M.M M.φ).symm (M.recoverBottomMap x))) =
      M.recoverBottomMap x := by
  rw [recoverBottomMap_apply, LinearEquiv.symm_apply_apply]
  apply congrArg (pullbackMap₂₃ C M.M M.φ)
  let := C.π₂.toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    rw [CosimplicialRing.π₁₂Star, baseChangeAlongHom_tmul, baseChangeSemilinearSelfEquiv_tmul,
      hπ.apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end DescentDatum

end Novikov.Descent.Abstract
