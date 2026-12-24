import Novikov.Miscellany.BaseChange -- shake: keep (direct API dependency)
import Novikov.Miscellany.Semilinear -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Descent
import Novikov.Miscellany.Projective -- shake: keep (direct API dependency)
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

open TensorProduct CategoryTheory

/-!
# Constant descent data

An *extended cosimplicial ring* is a cosimplicial ring together with an extra ring
`R₀` and a map `π₀ : R₀ → R₁` such that `π₁ ∘ π₀ = π₂ ∘ π₀`.

Given an extended cosimplicial ring and a finite projective `R₀`-module `M`,
tensoring up along `π₀` yields a descent datum (a "constant" descent datum).
-/

namespace Novikov.Descent.Abstract

open Novikov.Miscellany

-- The four ring universes appear together in the structure type but separately in its fields.
set_option linter.checkUnivs false in
/-- An extended face-only cosimplicial ring adds a level-zero ring `R₀` and
an augmentation `R₀ → R₁` such that the two extensions `R₀ → R₁ → R₂`
agree. It retains no degeneracy maps. -/
structure ExtendedCosimplicialRing extends CosimplicialRing where
  /-- The level-zero ring from which constant descent data are induced. -/
  R₀ : Type*
  [instR₀ : CommRing R₀]
  /-- The augmentation from level zero to level one. -/
  π₀ : R₀ →+* R₁
  /-- The two level-two composites of the augmentation agree. -/
  π₁_π₀_eq_π₂_π₀ : π₁.comp π₀ = π₂.comp π₀

attribute [instance] ExtendedCosimplicialRing.instR₀

variable (E : ExtendedCosimplicialRing)

/-- For an extended cosimplicial ring, the composite `ρ₂ ∘ π₀` agrees with
`ρ₁ ∘ π₀`: both reduce to `π₁₂ ∘ π₁ ∘ π₀` using `π₁ ∘ π₀ = π₂ ∘ π₀`. -/
lemma ExtendedCosimplicialRing.ρ₂_comp_π₀_eq :
    E.toCosimplicialRing.ρ₂.comp E.π₀ = E.toCosimplicialRing.ρ₁.comp E.π₀ := by
  dsimp [CosimplicialRing.ρ₁, CosimplicialRing.ρ₂]
  calc
    (E.toCosimplicialRing.π₂₃.comp E.toCosimplicialRing.π₁).comp E.π₀
        = (E.toCosimplicialRing.π₁₂.comp E.toCosimplicialRing.π₂).comp E.π₀ := by
      rw [E.toCosimplicialRing.π₁₂_π₂_eq_π₂₃_π₁.symm]
    _ = E.toCosimplicialRing.π₁₂.comp (E.toCosimplicialRing.π₂.comp E.π₀) := by
      rw [RingHom.comp_assoc]
    _ = E.toCosimplicialRing.π₁₂.comp (E.toCosimplicialRing.π₁.comp E.π₀) := by
      rw [E.π₁_π₀_eq_π₂_π₀]
    _ = (E.toCosimplicialRing.π₁₂.comp E.toCosimplicialRing.π₁).comp E.π₀ := by
      rw [RingHom.comp_assoc]

/-- For an extended cosimplicial ring, the composite `ρ₃ ∘ π₀` agrees with
`ρ₁ ∘ π₀`: both reduce to `π₁₂ ∘ π₁ ∘ π₀` using `π₁ ∘ π₀ = π₂ ∘ π₀` and the
cosimplicial identities. -/
lemma ExtendedCosimplicialRing.ρ₃_comp_π₀_eq :
    E.toCosimplicialRing.ρ₃.comp E.π₀ = E.toCosimplicialRing.ρ₁.comp E.π₀ := by
  dsimp [CosimplicialRing.ρ₁, CosimplicialRing.ρ₃]
  calc
    (E.toCosimplicialRing.π₂₃.comp E.toCosimplicialRing.π₂).comp E.π₀
        = (E.toCosimplicialRing.π₁₃.comp E.toCosimplicialRing.π₂).comp E.π₀ := by
      rw [E.toCosimplicialRing.π₁₃_π₂_eq_π₂₃_π₂.symm]
    _ = E.toCosimplicialRing.π₁₃.comp (E.toCosimplicialRing.π₂.comp E.π₀) := by
      rw [RingHom.comp_assoc]
    _ = E.toCosimplicialRing.π₁₃.comp (E.toCosimplicialRing.π₁.comp E.π₀) := by
      rw [E.π₁_π₀_eq_π₂_π₀]
    _ = (E.toCosimplicialRing.π₁₃.comp E.toCosimplicialRing.π₁).comp E.π₀ := by
      rw [RingHom.comp_assoc]
    _ = (E.toCosimplicialRing.π₁₂.comp E.toCosimplicialRing.π₁).comp E.π₀ := by
      rw [E.toCosimplicialRing.π₁₃_π₁_eq_π₁₂_π₁]

/-- Key naturality fact: for `π₁ ∘ π₀ = π₂ ∘ π₀`, conjugating the base change
of `LinearMap.baseChange R₁ f` by the associativity equivalences yields the
same result regardless of which face map (`π₁` or `π₂`) is used.

Uses `baseChangeMap` to avoid `letI` binders for `Algebra R₁ R₂` in the
conclusion. -/
lemma baseChangeMap_conj_baseChange_assoc
    {R₀ R₁ R₂ : Type*} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    (π₀ : R₀ →+* R₁) (π₁ π₂ : R₁ →+* R₂)
    (h : π₁.comp π₀ = π₂.comp π₀)
    (M N : Type*) [AddCommGroup M] [Module R₀ M]
    [AddCommGroup N] [Module R₀ N]
    (f : M →ₗ[R₀] N) :
    letI : Algebra R₀ R₁ := π₀.toAlgebra
    letI : Algebra R₀ R₂ := (π₁.comp π₀).toAlgebra
    let e₁M : baseChange_along π₁ (R₁ ⊗[R₀] M) ≃ₗ[R₂] (R₂ ⊗[R₀] M) :=
      baseChange_assoc_eq π₀ π₁ (rfl : π₁.comp π₀ = _) M
    let e₂M : baseChange_along π₂ (R₁ ⊗[R₀] M) ≃ₗ[R₂] (R₂ ⊗[R₀] M) :=
      baseChange_assoc_eq π₀ π₂ h.symm M
    let φM : baseChange_along π₁ (R₁ ⊗[R₀] M) ≃ₗ[R₂] baseChange_along π₂ (R₁ ⊗[R₀] M) :=
      e₁M.trans e₂M.symm
    let e₁N : baseChange_along π₁ (R₁ ⊗[R₀] N) ≃ₗ[R₂] (R₂ ⊗[R₀] N) :=
      baseChange_assoc_eq π₀ π₁ (rfl : π₁.comp π₀ = _) N
    let e₂N : baseChange_along π₂ (R₁ ⊗[R₀] N) ≃ₗ[R₂] (R₂ ⊗[R₀] N) :=
      baseChange_assoc_eq π₀ π₂ h.symm N
    let φN : baseChange_along π₁ (R₁ ⊗[R₀] N) ≃ₗ[R₂] baseChange_along π₂ (R₁ ⊗[R₀] N) :=
      e₁N.trans e₂N.symm
    φN ∘ₗ baseChangeMap π₁ (LinearMap.baseChange R₁ f) ∘ₗ φM.symm =
      baseChangeMap π₂ (LinearMap.baseChange R₁ f) := by
  letI : Algebra R₀ R₁ := π₀.toAlgebra
  letI : Algebra R₀ R₂ := (π₁.comp π₀).toAlgebra
  intro e₁M e₂M φM e₁N e₂N φN
  let L₁ : baseChange_along π₁ (R₁ ⊗[R₀] M) →ₗ[R₂] baseChange_along π₁ (R₁ ⊗[R₀] N) := by
    letI : Algebra R₁ R₂ := π₁.toAlgebra
    exact baseChangeMap π₁ (LinearMap.baseChange R₁ f)
  let L₂ : baseChange_along π₂ (R₁ ⊗[R₀] M) →ₗ[R₂] baseChange_along π₂ (R₁ ⊗[R₀] N) := by
    letI : Algebra R₁ R₂ := π₂.toAlgebra
    exact baseChangeMap π₂ (LinearMap.baseChange R₁ f)
  have h₁ : (LinearMap.baseChange R₂ f) ∘ₗ e₁M.toLinearMap = e₁N.toLinearMap ∘ₗ L₁ := by
    letI : Algebra R₁ R₂ := π₁.toAlgebra
    exact baseChange_assoc_naturality π₀ π₁ f
  have h₂ : (LinearMap.baseChange R₂ f) ∘ₗ e₂M.toLinearMap = e₂N.toLinearMap ∘ₗ L₂ := by
    letI : Algebra R₁ R₂ := π₂.toAlgebra
    have aux {ρ : R₀ →+* R₂} (hρ : π₂.comp π₀ = ρ) :
        letI : Algebra R₀ R₁ := π₀.toAlgebra
        letI : Algebra R₁ R₂ := π₂.toAlgebra
        letI : Algebra R₀ R₂ := ρ.toAlgebra
        (LinearMap.baseChange R₂ f) ∘ₗ (baseChange_assoc_eq π₀ π₂ hρ M).toLinearMap =
          (baseChange_assoc_eq π₀ π₂ hρ N).toLinearMap ∘ₗ
            (LinearMap.baseChange R₂ (LinearMap.baseChange R₁ f)) := by
      subst hρ
      exact baseChange_assoc_naturality π₀ π₂ f
    exact aux h.symm
  have hkey : e₁N.toLinearMap ∘ₗ L₁ ∘ₗ e₁M.symm.toLinearMap = LinearMap.baseChange R₂ f := by
    calc
      e₁N.toLinearMap ∘ₗ L₁ ∘ₗ e₁M.symm.toLinearMap
          = (e₁N.toLinearMap ∘ₗ L₁) ∘ₗ e₁M.symm.toLinearMap := by
            rw [← LinearMap.comp_assoc]
      _ = ((LinearMap.baseChange R₂ f) ∘ₗ e₁M.toLinearMap) ∘ₗ e₁M.symm.toLinearMap := by
            rw [← h₁]
      _ = (LinearMap.baseChange R₂ f) ∘ₗ (e₁M.toLinearMap ∘ₗ e₁M.symm.toLinearMap) := rfl
      _ = (LinearMap.baseChange R₂ f) ∘ₗ LinearMap.id := by simp
      _ = LinearMap.baseChange R₂ f := by simp
  have hφN : (φN : baseChange_along π₁ (R₁ ⊗[R₀] N) →ₗ[R₂] baseChange_along π₂ (R₁ ⊗[R₀] N)) =
      (e₂N.symm : R₂ ⊗[R₀] N →ₗ[R₂] baseChange_along π₂ (R₁ ⊗[R₀] N)) ∘ₗ
      (e₁N : baseChange_along π₁ (R₁ ⊗[R₀] N) →ₗ[R₂] R₂ ⊗[R₀] N) := by
    ext x; simp [φN]
  have hφMsymm : (φM.symm : baseChange_along π₂ (R₁ ⊗[R₀] M) →ₗ[R₂] baseChange_along π₁ (R₁ ⊗[R₀] M)) =
      (e₁M.symm : R₂ ⊗[R₀] M →ₗ[R₂] baseChange_along π₁ (R₁ ⊗[R₀] M)) ∘ₗ
      (e₂M : baseChange_along π₂ (R₁ ⊗[R₀] M) →ₗ[R₂] R₂ ⊗[R₀] M) := by
    ext x; simp [φM]
  have hcalc : e₂N.symm.toLinearMap ∘ₗ e₁N.toLinearMap ∘ₗ L₁ ∘ₗ e₁M.symm.toLinearMap ∘ₗ e₂M.toLinearMap = L₂ := by
    calc
      e₂N.symm.toLinearMap ∘ₗ e₁N.toLinearMap ∘ₗ L₁ ∘ₗ e₁M.symm.toLinearMap ∘ₗ e₂M.toLinearMap
          = e₂N.symm.toLinearMap ∘ₗ (e₁N.toLinearMap ∘ₗ L₁ ∘ₗ e₁M.symm.toLinearMap) ∘ₗ
            e₂M.toLinearMap := by
        simp only [LinearMap.comp_assoc]
      _ = e₂N.symm.toLinearMap ∘ₗ (LinearMap.baseChange R₂ f) ∘ₗ e₂M.toLinearMap := by rw [hkey]
      _ = e₂N.symm.toLinearMap ∘ₗ (e₂N.toLinearMap ∘ₗ L₂) := by rw [h₂]
      _ = (e₂N.symm.toLinearMap ∘ₗ e₂N.toLinearMap) ∘ₗ L₂ := by
        simp only [LinearMap.comp_assoc]
      _ = LinearMap.id ∘ₗ L₂ := by simp
      _ = L₂ := by simp
  change φN.toLinearMap ∘ₗ L₁ ∘ₗ φM.symm.toLinearMap = L₂
  rw [hφN, hφMsymm]
  exact hcalc

private lemma constantDescentDatum_pullback_tmul
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    (g : E.R₂ →+* E.R₃)
    (ρ_left ρ_right : E.R₁ →+* E.R₃)
    (hh_left : g.comp E.π₁ = ρ_left)
    (hh_right : g.comp E.π₂ = ρ_right)
    (σ : E.R₀ →+* E.R₃)
    (hσ_right : ρ_right.comp E.π₀ = σ)
    (r : E.R₃) (s : E.R₁) (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    letI : Algebra E.R₀ E.R₃ := σ.toAlgebra
    pullbackMap E.π₁ E.π₂ g hh_left hh_right
      (E.R₁ ⊗[E.R₀] M) (E.R₁ ⊗[E.R₀] M)
      ((baseChange_assoc_eq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
       (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm)
      (letI : Algebra E.R₁ E.R₃ := ρ_left.toAlgebra; r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) =
    (baseChange_assoc_eq E.π₀ ρ_right hσ_right M).symm
      ((g (E.π₁ s) * r) ⊗ₜ[E.R₀] m) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  letI : Algebra E.R₀ E.R₃ := σ.toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  rw [baseChange_assoc_eq_symm_tmul E.π₀ ρ_right hσ_right M _ _]
  apply pullbackMap_tmul_eq_tmul
  simp only [pullbackMap]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rw [Novikov.Miscellany.baseChange_assoc_symm_tmul E.π₁ g r (s ⊗ₜ[E.R₀] m)]
  rw [LinearEquiv.baseChange_tmul]
  dsimp only [LinearEquiv.trans_apply]
  rw [baseChange_assoc_eq_tmul E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M (1 : E.R₂) s m]
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  rw [baseChange_assoc_eq_symm_tmul E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M (s • (1 : E.R₂)) m]
  rw [Novikov.Miscellany.baseChange_assoc_tmul E.π₂ g r (s • (1 : E.R₂)) ((1 : E.R₁) ⊗ₜ[E.R₀] m)]
  congr 1
  change g (E.π₁ s * 1) * r = g (E.π₁ s) * r
  simp only [mul_one]

/-- Pullback of the canonical `φ'` factors through the associativity equivalences.

`φ'` is the composition of `baseChange_assoc π₀ π₁` and `(baseChange_assoc π₀ π₂)⁻¹`.
After base change along `g : R₂ → R₃`, tetrahedron coherence shows this equals the
composition of `baseChange_assoc π₀ ρ_a` and `(baseChange_assoc π₀ ρ_b)⁻¹` where
`ρ_a = g ∘ π₁`, `ρ_b = g ∘ π₂`. -/
private lemma constantDescentDatum_pullback_factor
    (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    (g : E.R₂ →+* E.R₃)
    {ρ_a ρ_b : E.R₁ →+* E.R₃}
    (ha : g.comp E.π₁ = ρ_a) (hb : g.comp E.π₂ = ρ_b)
    {σ : E.R₀ →+* E.R₃}
    (hσa : ρ_a.comp E.π₀ = σ) (hσb : ρ_b.comp E.π₀ = σ) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    pullbackMap E.π₁ E.π₂ g ha hb (E.R₁ ⊗[E.R₀] M) (E.R₁ ⊗[E.R₀] M)
      ((baseChange_assoc_eq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
        (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm) =
    (baseChange_assoc_eq E.π₀ ρ_a hσa M).trans
      (baseChange_assoc_eq E.π₀ ρ_b hσb M).symm := by
  subst ha
  subst hb
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  letI : Algebra E.R₀ E.R₃ := σ.toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  letI A13 : Algebra E.R₁ E.R₃ := (g.comp E.π₁).toAlgebra
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      have htmul := constantDescentDatum_pullback_tmul E M g _ _ rfl rfl σ hσb r s m
      simp only [LinearEquiv.trans_apply]
      rw [htmul]
      rw [baseChange_assoc_eq_tmul E.π₀ (g.comp E.π₁) hσa M r s m]
      rfl
    | add a b ha' hb' =>
      simp only [TensorProduct.tmul_add, map_add] at ha' hb' ⊢
      rw [ha', hb']
  | add a b ha' hb' =>
    simp only [map_add] at ha' hb' ⊢
    rw [ha', hb']

/-- The cocycle identity for the canonical constant-descent equivalence. -/
private lemma constantDescentDatum_cocycle
    (M : Type*) [AddCommGroup M] [Module E.R₀ M] :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    let φ' :
        π₁s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) ≃ₗ[E.R₂]
          π₂s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) :=
      (baseChange_assoc_eq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
        (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm
    (pullbackMap_23 E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) φ').toLinearMap ∘
        (pullbackMap_12 E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) φ').toLinearMap =
      (pullbackMap_13 E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) φ').toLinearMap := by
  dsimp only
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  let φ' :
      π₁s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) ≃ₗ[E.R₂]
        π₂s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) :=
    (baseChange_assoc_eq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
      (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm
  change (pullbackMap_23 E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) φ').toLinearMap ∘
      (pullbackMap_12 E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) φ').toLinearMap =
    (pullbackMap_13 E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) φ').toLinearMap
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  letI : Algebra E.R₂ E.R₃ := E.π₁₂.toAlgebra
  set σ : E.R₀ →+* E.R₃ := E.toCosimplicialRing.ρ₁.comp E.π₀ with hσ
  have hρ₁_σ : E.toCosimplicialRing.ρ₁.comp E.π₀ = σ := rfl
  have hρ₂_σ : E.toCosimplicialRing.ρ₂.comp E.π₀ = σ := E.ρ₂_comp_π₀_eq
  have hρ₃_σ : E.toCosimplicialRing.ρ₃.comp E.π₀ = σ := E.ρ₃_comp_π₀_eq
  letI A03 : Algebra E.R₀ E.R₃ := σ.toAlgebra
  have h12 := constantDescentDatum_pullback_factor (E := E) (M := M)
    E.toCosimplicialRing.π₁₂
    E.toCosimplicialRing.ρ₁_eq_π₁₂_π₁.symm
    E.toCosimplicialRing.ρ₂_eq_π₁₂_π₂.symm
    hρ₁_σ hρ₂_σ
  have h23 := constantDescentDatum_pullback_factor (E := E) (M := M)
    E.toCosimplicialRing.π₂₃ rfl rfl hρ₂_σ hρ₃_σ
  have h13 := constantDescentDatum_pullback_factor (E := E) (M := M)
    E.toCosimplicialRing.π₁₃
    E.toCosimplicialRing.ρ₁_eq_π₁₃_π₁.symm
    E.toCosimplicialRing.ρ₃_eq_π₁₃_π₂.symm
    hρ₁_σ hρ₃_σ
  have hφ : φ' = (baseChange_assoc_eq E.π₀ E.π₁
      (rfl : E.π₁.comp E.π₀ = _) M).trans
        (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm := rfl
  unfold pullbackMap_12 pullbackMap_23 pullbackMap_13
  simp only [hφ, h12, h23, h13]
  ext x
  change (baseChange_assoc_eq E.π₀ E.ρ₃ hρ₃_σ M).symm
      ((baseChange_assoc_eq E.π₀ E.ρ₂ hρ₂_σ M)
        ((baseChange_assoc_eq E.π₀ E.ρ₂ hρ₂_σ M).symm
          ((baseChange_assoc_eq E.π₀ E.ρ₁ hρ₁_σ M) x))) =
    (baseChange_assoc_eq E.π₀ E.ρ₃ hρ₃_σ M).symm
      ((baseChange_assoc_eq E.π₀ E.ρ₁ hρ₁_σ M) x)
  rw [LinearEquiv.apply_symm_apply]

/-- The constant descent datum associated to a finite projective `R₀`-module `M`.

The underlying `R₁`-module is `R₁ ⊗[R₀] M`, and the cocycle isomorphism `φ` is
obtained by composing the associativity equivalences with the identification
`π₁ ∘ π₀ = π₂ ∘ π₀`. -/
noncomputable def constantDescentDatum (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    DescentDatum E.toCosimplicialRing := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  let φ' :
      π₁s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) ≃ₗ[E.R₂]
        π₂s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) :=
    (baseChange_assoc_eq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
      (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm
  exact
    { M := E.R₁ ⊗[E.R₀] M
      instAddCommGroup := inferInstance
      instModule := inferInstance
      instFinite := Module.Finite.base_change E.R₀ E.R₁ M
      instProjective := Novikov.Miscellany.baseChange_projective M
      φ := φ'
      cocycle := constantDescentDatum_cocycle E M }

@[simp]
lemma constantDescentDatum_φ_tmul (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (r : E.R₂) (s : E.R₁) (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (constantDescentDatum E M).φ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (E.π₁ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  change ((baseChange_assoc_eq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
      (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm)
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) = _
  rw [LinearEquiv.trans_apply]
  rw [baseChange_assoc_eq_tmul]
  change (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm
      ((E.π₁ s * r) ⊗ₜ[E.R₀] m) = _
  rw [baseChange_assoc_eq_symm_tmul]

/-- Associating the target of the constant descent isomorphism recovers the
association of its source.  This is the arbitrary-source form of the defining
formula for the constant descent isomorphism. -/
lemma constantDescentDatum_baseChange_assoc_φ_apply
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (x : letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra;
      π₁s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M)) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M)
      ((constantDescentDatum E M).φ x) =
    (baseChange_assoc_eq E.π₀ E.π₁ rfl M) x := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  change (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M)
      (((baseChange_assoc_eq E.π₀ E.π₁ rfl M).trans
        (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm) x) =
    (baseChange_assoc_eq E.π₀ E.π₁ rfl M) x
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

@[simp]
lemma constantDescentDatum_φ_symm_tmul (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (r : E.R₂) (s : E.R₁) (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (constantDescentDatum E M).φ.symm
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) =
    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
     (E.π₂ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  apply (constantDescentDatum E M).φ.injective
  rw [LinearEquiv.apply_symm_apply]
  change (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
      r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) =
    (constantDescentDatum E M).φ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
       (E.π₂ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))
  rw [constantDescentDatum_φ_tmul E M (E.π₂ s * r) (1 : E.R₁) m]
  rw [map_one, one_mul]
  letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  change r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m) =
    (E.π₂ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)
  rw [show s ⊗ₜ[E.R₀] m = s • ((1 : E.R₁) ⊗ₜ[E.R₀] m) by
    rw [TensorProduct.smul_tmul']
    simp]
  rw [TensorProduct.tmul_smul]
  rfl

/-- Applying the constant descent isomorphism to a `π₁`-pullback and then
associating the `π₂` base change gives the same tensor as directly associating
the original `π₁`-pullback. -/
private lemma constantDescentDatum_baseChange_assoc_φ_tmul (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (r : E.R₂) (s : E.R₁) (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M)
      ((constantDescentDatum E M).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         ((r : E.R₂) ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)))) =
    (baseChange_assoc_eq E.π₀ E.π₁ rfl M)
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       ((r : E.R₂) ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m))) := by
  classical
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  rw [constantDescentDatum_φ_tmul]
  simp only [baseChange_assoc_eq_tmul]
  have h1 : (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
      (1 : E.R₁) • (E.π₁ s * r)) = E.π₁ s * r := by
    letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
    exact one_smul E.R₁ (E.π₁ s * r)
  have hs : (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
      s • r) = E.π₁ s * r := rfl
  exact (congrArg (fun x => x ⊗ₜ[E.R₀] m) h1).trans
    (congrArg (fun x => x ⊗ₜ[E.R₀] m) hs).symm

/-- Arbitrary-element version of `constantDescentDatum_baseChange_assoc_φ_tmul`:
applying the constant descent isomorphism to a `π₁` pullback and associating the
`π₂` base change agrees with directly associating the original `π₁` pullback. -/
private lemma constantDescentDatum_baseChange_assoc_φ_one_tmul (M : Type*) [AddCommGroup M]
    [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (y : letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; E.R₁ ⊗[E.R₀] M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M)
      ((constantDescentDatum E M).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         ((1 : E.R₂) ⊗ₜ[E.R₁] y))) =
    (baseChange_assoc_eq E.π₀ E.π₁ rfl M)
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       ((1 : E.R₂) ⊗ₜ[E.R₁] y)) := by
  classical
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  change E.R₁ ⊗[E.R₀] M at y
  induction y using TensorProduct.induction_on with
  | zero =>
      let assoc₂ := baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M
      let assoc₁ := baseChange_assoc_eq E.π₀ E.π₁ rfl M
      have hzero : ((1 : E.R₂) ⊗ₜ[E.R₁] (0 : E.R₁ ⊗[E.R₀] M)) = 0 := by
        rw [TensorProduct.tmul_zero]
      have hφzero : (constantDescentDatum E M).φ
          ((1 : E.R₂) ⊗ₜ[E.R₁] (0 : E.R₁ ⊗[E.R₀] M)) = 0 := by
        exact (congrArg (fun q => (constantDescentDatum E M).φ q) hzero).trans
          (map_zero (constantDescentDatum E M).φ)
      calc
        assoc₂ ((constantDescentDatum E M).φ
            ((1 : E.R₂) ⊗ₜ[E.R₁] (0 : E.R₁ ⊗[E.R₀] M))) = assoc₂ 0 := by
              rw [hφzero]
              rfl
        _ = 0 := map_zero assoc₂
        _ = assoc₁ 0 := (map_zero assoc₁).symm
        _ = assoc₁ ((1 : E.R₂) ⊗ₜ[E.R₁] (0 : E.R₁ ⊗[E.R₀] M)) := by
              rw [hzero]
  | add y z hy hz =>
      let assoc₂ := baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M
      let assoc₁ := baseChange_assoc_eq E.π₀ E.π₁ rfl M
      have hadd : ((1 : E.R₂) ⊗ₜ[E.R₁] (y + z)) =
          ((1 : E.R₂) ⊗ₜ[E.R₁] y) + ((1 : E.R₂) ⊗ₜ[E.R₁] z) := by
        rw [TensorProduct.tmul_add]
      have hφadd : (constantDescentDatum E M).φ
          ((1 : E.R₂) ⊗ₜ[E.R₁] (y + z)) =
          (constantDescentDatum E M).φ ((1 : E.R₂) ⊗ₜ[E.R₁] y) +
          (constantDescentDatum E M).φ ((1 : E.R₂) ⊗ₜ[E.R₁] z) := by
        exact (congrArg (fun q => (constantDescentDatum E M).φ q) hadd).trans
          (map_add (constantDescentDatum E M).φ _ _)
      have hright : assoc₁ ((1 : E.R₂) ⊗ₜ[E.R₁] (y + z)) =
          assoc₁ ((1 : E.R₂) ⊗ₜ[E.R₁] y) +
          assoc₁ ((1 : E.R₂) ⊗ₜ[E.R₁] z) := by
        exact (congrArg (fun q => assoc₁ q) hadd).trans (map_add assoc₁ _ _)
      calc
        assoc₂ ((constantDescentDatum E M).φ ((1 : E.R₂) ⊗ₜ[E.R₁] (y + z))) =
            assoc₂ ((constantDescentDatum E M).φ ((1 : E.R₂) ⊗ₜ[E.R₁] y) +
              (constantDescentDatum E M).φ ((1 : E.R₂) ⊗ₜ[E.R₁] z)) := by
              rw [hφadd]
        _ = assoc₂ ((constantDescentDatum E M).φ ((1 : E.R₂) ⊗ₜ[E.R₁] y)) +
              assoc₂ ((constantDescentDatum E M).φ ((1 : E.R₂) ⊗ₜ[E.R₁] z)) :=
              map_add assoc₂ _ _
        _ = assoc₁ ((1 : E.R₂) ⊗ₜ[E.R₁] y) + assoc₁ ((1 : E.R₂) ⊗ₜ[E.R₁] z) := by
              rw [hy, hz]
        _ = assoc₁ ((1 : E.R₂) ⊗ₜ[E.R₁] (y + z)) := hright.symm
  | tmul s m =>
      exact constantDescentDatum_baseChange_assoc_φ_tmul E M 1 s m

/-- Applying any linear map after the arbitrary-element association identity for
constant descent.  This keeps later coordinate-comparison proofs from building
large `congrArg` terms inline. -/
private lemma constantDescentDatum_baseChange_assoc_φ_one_tmul_linear_apply
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (Q : Type*) [AddCommGroup Q] [Module E.R₂ Q]
    (L : (letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra;
        E.R₂ ⊗[E.R₀] M) →ₗ[E.R₂] Q)
    (y : letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; E.R₁ ⊗[E.R₀] M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    L ((baseChange_assoc_eq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M)
      ((constantDescentDatum E M).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         ((1 : E.R₂) ⊗ₜ[E.R₁] y)))) =
    L ((baseChange_assoc_eq E.π₀ E.π₁ rfl M)
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       ((1 : E.R₂) ⊗ₜ[E.R₁] y))) := by
  exact congrArg L (constantDescentDatum_baseChange_assoc_φ_one_tmul E M y)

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
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  let g := LinearMap.baseChange E.R₁ f
  let C := E.toCosimplicialRing
  let M_dd : DescentDatum C := constantDescentDatum E M
  let N_dd : DescentDatum C := constantDescentDatum E N
  have hkey : N_dd.φ.toLinearMap ∘ₗ baseChangeMap E.π₁ g ∘ₗ M_dd.φ.symm.toLinearMap =
      baseChangeMap E.π₂ g :=
    baseChangeMap_conj_baseChange_assoc E.π₀ E.π₁ E.π₂ E.π₁_π₀_eq_π₂_π₀ M N f
  have h_iff := DescentDatum.hom_iff_eq_φ (C := C) (M := M_dd) (N := N_dd) (f := g)
  apply h_iff.mp
  have h := (LinearEquiv.eq_comp_toLinearMap_symm
    (baseChangeMap E.π₂ g)
    (N_dd.φ.toLinearMap ∘ₗ baseChangeMap E.π₁ g)).mp hkey.symm
  exact h.symm

-- Fence: keep `homBaseChangeEquiv` opaque so the unifier in the proofs below
-- matches it by head symbol instead of unfolding its heavy body (~33% less
-- tactic-execution time). Restored to `semireducible` after the iso def.
attribute [local irreducible] homBaseChangeEquiv

private lemma constantDescentDatum_internalHom_hom_commute_φ
    {E : ExtendedCosimplicialRing}
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N] :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    (DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N)).φ.toLinearMap ∘ₗ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       LinearMap.baseChange E.R₂ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     LinearMap.baseChange E.R₂ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap) ∘ₗ
      (constantDescentDatum E (M →ₗ[E.R₀] N)).φ.toLinearMap := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  let Hom := M →ₗ[E.R₀] N
  let α : (E.R₂ ⊗[E.R₀] Hom) ≃ₗ[E.R₂] baseChange_along E.π₁ (E.R₁ ⊗[E.R₀] Hom) :=
    (baseChange_assoc_eq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) Hom).symm
  have hα_surj : Function.Surjective
      (α : E.R₂ ⊗[E.R₀] Hom → baseChange_along E.π₁ (E.R₁ ⊗[E.R₀] Hom)) :=
    α.surjective
  ext y
  obtain ⟨x, rfl⟩ := hα_surj y
  simp only [LinearMap.comp_apply]
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    have h_scale : α (r ⊗ₜ[E.R₀] f) = r • α ((1 : E.R₂) ⊗ₜ[E.R₀] f) := by
      simp [α, baseChange_assoc_eq_symm_tmul, TensorProduct.smul_tmul']
    rw [h_scale]
    simp only [map_smul]
    erw [map_smul]
    congr 1
    have hα_one : α ((1 : E.R₂) ⊗ₜ[E.R₀] f) =
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] f)) := by
      simp [α, baseChange_assoc_eq_symm_tmul]
    have hφ_step : (constantDescentDatum E Hom).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] f)) =
        (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] f)) := by
      simp only [constantDescentDatum_φ_tmul, map_one, one_mul] <;> rfl
    have hbc_one : (↑(homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁) :
        E.R₁ ⊗[E.R₀] Hom →ₗ[E.R₁] _)
        (1 ⊗ₜ[E.R₀] f) = LinearMap.baseChange E.R₁ f := by
      letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
      simp only [LinearEquiv.coe_toLinearMap]
      exact (homBaseChangeEquiv_tmul E.R₁ 1 f).trans (one_smul _ _)
    rw [hα_one]
    change ((DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N)).φ.toLinearMap)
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
    change ((DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N)).φ.toLinearMap)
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
       LinearMap.baseChange E.R₂ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     LinearMap.baseChange E.R₂ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap) ∘ₗ
      (DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N)).φ.toLinearMap := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let B := letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
    LinearEquiv.baseChange E.R₁ E.R₂ _ _ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁)
  let C := letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
    LinearEquiv.baseChange E.R₁ E.R₂ _ _ (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁)
  exact Novikov.Miscellany.linearMap_comp_symm_of_comp (B := B) (C := C)
    (constantDescentDatum_internalHom_hom_commute_φ (E := E) M N)

noncomputable def constantDescentDatum_internalHom
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N] :
    constantDescentDatum E (M →ₗ[E.R₀] N) ≅ 
    DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N) :=
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  {
    hom := {
      toLinearMap := (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap
      commute_φ := constantDescentDatum_internalHom_hom_commute_φ M N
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
    (constantDescentDatum_internalHom E M N).hom.toLinearMap =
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
    (constantDescentDatum_internalHom E M N).inv.toLinearMap =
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
    (constantDescentDatum_internalHom E M N).hom.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r • LinearMap.baseChange E.R₁ f) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact homBaseChangeEquiv_tmul E.R₁ r f

/-- The inverse constant internal-Hom comparison sends a scalar multiple of a
base-changed map back to the corresponding pure tensor. -/
lemma constantDescentDatum_internalHom_inv_smul_baseChange
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N]
    [Module.Finite E.R₀ N] [Module.Projective E.R₀ N]
    (r : E.R₁) (f : M →ₗ[E.R₀] N) :
    (constantDescentDatum_internalHom E M N).inv.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r • LinearMap.baseChange E.R₁ f) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       r ⊗ₜ[E.R₀] f) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm_apply_eq.mpr
    (homBaseChangeEquiv_tmul E.R₁ r f).symm

/-- Base-changing a map of `R₀`-modules gives a morphism of the corresponding
constant descent data. -/
noncomputable def constantDescentDatumMap (M N : FiniteProjectiveModule E.R₀)
    (f : M ⟶ N) : constantDescentDatum E M.M ⟶ constantDescentDatum E N.M := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact
  { toLinearMap := LinearMap.baseChange E.R₁ f
    commute_φ := by
      let g := LinearMap.baseChange E.R₁ f
      let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M.M
      let Ndd : DescentDatum E.toCosimplicialRing := constantDescentDatum E N.M
      exact (DescentDatum.hom_iff_eq_φ (C := E.toCosimplicialRing) (M := Mdd) (N := Ndd)
        (f := g)).mpr (internalHom_φ_one_tmul_baseChange E M.M N.M f) }

@[simp]
lemma constantDescentDatumMap_toLinearMap (M N : FiniteProjectiveModule E.R₀) (f : M ⟶ N) :
    (constantDescentDatumMap E M N f).toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; LinearMap.baseChange E.R₁ f) :=
  rfl

/-- The constant descent datum construction as a functor from finite projective
`R₀`-modules to descent data. -/
noncomputable def constantDescentDatumFunctor :
    FiniteProjectiveModule E.R₀ ⥤ DescentDatum E.toCosimplicialRing where
  obj M := constantDescentDatum E M.M
  map {M N} f := constantDescentDatumMap E M N f
  map_id M := by
    apply DescentDatum.hom_ext
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    change LinearMap.baseChange E.R₁ (LinearMap.id : M.M →ₗ[E.R₀] M.M) = LinearMap.id
    exact LinearMap.baseChange_id (A := E.R₁) (M := M.M)
  map_comp {X Y Z} f g := by
    apply DescentDatum.hom_ext
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    change LinearMap.baseChange E.R₁ (g.comp f) =
      (LinearMap.baseChange E.R₁ g).comp (LinearMap.baseChange E.R₁ f)
    exact LinearMap.baseChange_comp (A := E.R₁) f g

/-- Formation of constant descent data is additive on morphisms. -/
noncomputable instance constantDescentDatumFunctorAdditive :
    (constantDescentDatumFunctor E).Additive where
  map_add := by
    intro M N f g
    apply DescentDatum.hom_ext
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    exact LinearMap.baseChange_add f g

/-! ### Descent constancy -/

/-- A descent datum for an extended cosimplicial ring is constant when it is
isomorphic to the constant descent datum of a finite projective module over the
level-zero ring. -/
def DescentDatum.IsConstant (E : ExtendedCosimplicialRing)
    (M : DescentDatum E.toCosimplicialRing) : Prop :=
  ∃ P : Novikov.Miscellany.FiniteProjectiveModule E.R₀,
    Nonempty (M ≅ constantDescentDatum E P.M)

/-- Every constant descent datum is constant. -/
lemma DescentDatum.constantDescentDatum_isConstant
    (E : ExtendedCosimplicialRing)
    (P : Novikov.Miscellany.FiniteProjectiveModule E.R₀) :
    DescentDatum.IsConstant E (constantDescentDatum E P.M) :=
  ⟨P, ⟨Iso.refl _⟩⟩

/-- Constantness is preserved by an isomorphism out of the constant datum. -/
lemma DescentDatum.IsConstant.of_iso {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing}
    (hM : DescentDatum.IsConstant E M) (e : M ≅ N) :
    DescentDatum.IsConstant E N := by
  rcases hM with ⟨P, ⟨eP⟩⟩
  exact ⟨P, ⟨e.symm.trans eP⟩⟩

/-- Constantness is preserved by an isomorphism into the constant datum. -/
lemma DescentDatum.IsConstant.of_iso' {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing}
    (hM : DescentDatum.IsConstant E M) (e : N ≅ M) :
    DescentDatum.IsConstant E N :=
  hM.of_iso e.symm

/-- Isomorphic descent data are constant together. -/
lemma DescentDatum.isConstant_iff_of_iso {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing} (e : M ≅ N) :
    DescentDatum.IsConstant E M ↔ DescentDatum.IsConstant E N :=
  ⟨fun hM => hM.of_iso e, fun hN => hN.of_iso e.symm⟩

/-- Transport along equality of descent data, derived from `of_iso`. -/
lemma DescentDatum.IsConstant.of_eq {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing}
    (hM : DescentDatum.IsConstant E M) (h : M = N) :
    DescentDatum.IsConstant E N := by
  subst h
  exact hM

/-- The existential-spelling bridge: constantness is exactly the existence of a
finite projective module with a nonempty isomorphism to the constant datum. -/
lemma DescentDatum.isConstant_iff_exists {E : ExtendedCosimplicialRing}
    (M : DescentDatum E.toCosimplicialRing) :
    DescentDatum.IsConstant E M ↔
      ∃ P : Novikov.Miscellany.FiniteProjectiveModule E.R₀,
        Nonempty (M ≅ constantDescentDatum E P.M) :=
  Iff.rfl

/-- Bundled generic computation: for a constant descent datum, the conjugated
Frobenius on `π₂^* (R₁ ⊗[R₀] M)` fixes the generator `1 ⊗ (1 ⊗ m)` whenever the
ring equivalence fixes the `π₁`-base. -/
lemma constantDescent_FM2_genericEquiv
    (E : ExtendedCosimplicialRing)
    (σ : E.R₂ ≃+* E.R₂) (hσπ₁ : RingEquivFixes σ E.π₁)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M
    (((Mdd.φ.symm.trans
      (baseChangeSemilinearSelfEquiv E.π₁ σ hσπ₁ Mdd.M)).trans Mdd.φ)
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  intro Mdd
  let m0 : Mdd.M := (1 : E.R₁) ⊗ₜ[E.R₀] m
  let x₂ : (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra; E.R₂ ⊗[E.R₁] Mdd.M) :=
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m0)
  let x₁ : (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; E.R₂ ⊗[E.R₁] Mdd.M) :=
    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m0)
  let T := baseChangeSemilinearSelfEquiv E.π₁ σ hσπ₁ Mdd.M
  change Mdd.φ (T (Mdd.φ.symm x₂)) = x₂
  have hφ : Mdd.φ x₁ = x₂ := by
    subst Mdd
    dsimp [x₁, x₂, m0]
    have h := constantDescentDatum_φ_tmul
      (E := E) (M := M) (r := (1 : E.R₂)) (s := (1 : E.R₁)) (m := m)
    exact h.trans (by rw [map_one, one_mul]; rfl)
  have hφsymm : Mdd.φ.symm x₂ = x₁ := (LinearEquiv.symm_apply_eq _).mpr hφ.symm
  have hT : T x₁ = x₁ := by
    dsimp [T, x₁]
    have ht := baseChangeSemilinearSelfEquiv_tmul E.π₁ σ hσπ₁ Mdd.M
      (1 : E.R₂) m0
    simpa using ht
  rw [hφsymm, hT, hφ]

/-- Compatibility form of `constantDescent_FM2_genericEquiv` for separate
forward and inverse ring homomorphisms. -/
lemma constantDescent_FM2_generic
    (E : ExtendedCosimplicialRing)
    (σ σinv : E.R₂ →+* E.R₂) [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hσπ₁ : σ.comp E.π₁ = E.π₁) (hσinvπ₁ : σinv.comp E.π₁ = E.π₁)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M
    (((Mdd.φ.symm.trans
      (baseChangeSemilinearSelf E.π₁ σ σinv hσπ₁ hσinvπ₁ Mdd.M)).trans Mdd.φ)
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  let e := RingHomInvPair.toRingEquiv σ σinv
  change letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M
    (((Mdd.φ.symm.trans
      (baseChangeSemilinearSelfEquiv E.π₁ e ⟨hσπ₁⟩ Mdd.M)).trans Mdd.φ)
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))
  exact constantDescent_FM2_genericEquiv E e ⟨hσπ₁⟩ M m

end Novikov.Descent.Abstract
