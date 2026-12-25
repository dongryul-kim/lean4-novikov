module

public import Novikov.Descent.Abstract.Descent.Category
public import Novikov.Miscellany.Projective.HomBaseChange -- shake: keep (direct API dependency)

/-!
# Internal Hom and the fixed-point criterion for descent morphisms
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.Miscellany
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

variable {C : CosimplicialRing}

namespace DescentDatum

/-- The internal Hom of two descent data.
As an underlying module it is the `R₁`-linear maps, and `φ` is conjugation
by `M.φ` and `N.φ` after identifying base change of Hom with Hom of base changes. -/
noncomputable def internalHom (M N : DescentDatum C) : DescentDatum C :=
  letI : AddCommGroup M.M := M.instAddCommGroup
  letI : Module C.R₁ M.M := M.instModule
  letI : Module.Finite C.R₁ M.M := M.instFinite
  letI : Module.Projective C.R₁ M.M := M.instProjective
  letI : AddCommGroup N.M := N.instAddCommGroup
  letI : Module C.R₁ N.M := N.instModule
  letI : Module.Finite C.R₁ N.M := N.instFinite
  letI : Module.Projective C.R₁ N.M := N.instProjective
  { M := M.M →ₗ[C.R₁] N.M
    instFinite := inferInstance
    instProjective := inferInstance
    φ := Novikov.Descent.Abstract.homConj C.π₁ C.π₂ M.M N.M M.φ N.φ
    cocycle := by
      -- Setup: φ' for the internal Hom, and H₂/H₃ using ρ₂/ρ₃ algebras
      let φ' := Novikov.Descent.Abstract.homConj C.π₁ C.π₂ M.M N.M M.φ N.φ
      let H₂ :=
        letI : Algebra C.R₁ C.R₃ := C.ρ₂.toAlgebra
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁)
          (M := M.M) (N := N.M) C.R₃
      let H₃ :=
        letI : Algebra C.R₁ C.R₃ := C.ρ₃.toAlgebra
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁)
          (M := M.M) (N := N.M) C.R₃
      -- Key conjugation lemma for the 23 case. Direct instance of the
      -- abstract `Novikov.Descent.Abstract.conj_lemma` at `(π₁, π₂, π₂₃)`: the
      -- output types `ρ₂s/ρ₃s` are defeq to `baseChangeAlong (π₂₃∘π₁)/(π₂₃∘π₂)`
      -- since `ρ₂ = π₂₃.comp π₁` and `ρ₃ = π₂₃.comp π₂` by definition.
      have conj_lemma (x : ρ₂s C (M.M →ₗ[C.R₁] N.M)) :
          H₃ (pullbackMap₂₃ C (M.M →ₗ[C.R₁] N.M) φ' x) =
          (pullbackMap₂₃ C N.M N.φ).toLinearMap ∘ₗ H₂ x ∘ₗ
            (pullbackMap₂₃ C M.M M.φ).symm.toLinearMap :=
        Novikov.Descent.Abstract.conj_lemma C.π₁ C.π₂ C.π₂₃ rfl rfl M.M N.M M.φ N.φ x
      -- Conjugation lemma for π₁₂.  Direct instance of `conj_lemma` at
      -- `(π₁, π₂, π₁₂)` with codomain compositions `h₁ = ρ₁`, `h₂ = ρ₂`
      -- and propositional witnesses from the cosimplicial structure.
      -- Since `pullbackMap₁₂ = pullbackMap` by definition, this matches.
      have conj_lemma_12 (x : ρ₁s C (M.M →ₗ[C.R₁] N.M)) :
          H₂ (pullbackMap₁₂ C (M.M →ₗ[C.R₁] N.M) φ' x) =
          (pullbackMap₁₂ C N.M N.φ).toLinearMap ∘ₗ
            (letI : Algebra C.R₁ C.R₃ := C.ρ₁.toAlgebra
             Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁)
               (M := M.M) (N := N.M) C.R₃) x ∘ₗ
            (pullbackMap₁₂ C M.M M.φ).symm.toLinearMap :=
        Novikov.Descent.Abstract.conj_lemma C.π₁ C.π₂ C.π₁₂
          C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm M.M N.M M.φ N.φ x
      -- Conjugation lemma for π₁₃.  Direct instance of `conj_lemma` at
      -- `(π₁, π₂, π₁₃)` with codomain compositions `h₁ = ρ₁`, `h₂ = ρ₃`.
      have conj_lemma_13 (x : ρ₁s C (M.M →ₗ[C.R₁] N.M)) :
          H₃ (pullbackMap₁₃ C (M.M →ₗ[C.R₁] N.M) φ' x) =
          (pullbackMap₁₃ C N.M N.φ).toLinearMap ∘ₗ
            (letI : Algebra C.R₁ C.R₃ := C.ρ₁.toAlgebra
             Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁)
               (M := M.M) (N := N.M) C.R₃) x ∘ₗ
            (pullbackMap₁₃ C M.M M.φ).symm.toLinearMap :=
        Novikov.Descent.Abstract.conj_lemma C.π₁ C.π₂ C.π₁₃
          C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm M.M N.M M.φ N.φ x
      -- N's cocycle (M's is folded into `cocycle_symm`).
      have hN := N.cocycle
      -- The chase: cancel H₃ (injective), apply the three conj_lemmas and the
      -- M/N cocycles.
      funext x
      apply H₃.injective
      simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [conj_lemma ((pullbackMap₁₂ C (M.M →ₗ[C.R₁] N.M) φ') x), conj_lemma_12 x,
          conj_lemma_13 x]
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply]
      have hN_y := congrFun hN
      simp only [Function.comp_apply] at hN_y
      rw [hN_y]
      simp only [LinearEquiv.coe_toLinearMap]
      rw [cocycle_symm M y]
  }

lemma hom_iff_eq_φ {M N : DescentDatum C} (f : M.M →ₗ[C.R₁] N.M) :
    N.φ.toLinearMap ∘ₗ
        (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
         LinearMap.baseChange C.R₂ f) =
      (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
       LinearMap.baseChange C.R₂ f) ∘ₗ M.φ.toLinearMap ↔
    (DescentDatum.internalHom M N).φ
      (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f) =
      (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f) := by
  let F1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ f
  let F2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; LinearMap.baseChange C.R₂ f
  let H1 :=
    letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  let H2 :=
    letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  let conj :
      (baseChangeAlong C.π₁ M.M →ₗ[C.R₂] baseChangeAlong C.π₁ N.M) ≃ₗ[C.R₂]
      (baseChangeAlong C.π₂ M.M →ₗ[C.R₂] baseChangeAlong C.π₂ N.M) :=
    { toFun := fun u => N.φ.toLinearMap ∘ₗ u ∘ₗ M.φ.symm.toLinearMap
      invFun := fun u => N.φ.symm.toLinearMap ∘ₗ u ∘ₗ M.φ.toLinearMap
      left_inv := by intro u; ext x; simp
      right_inv := by intro u; ext x; simp
      map_add' := by intro u v; ext x; simp [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := by intro r u; ext x; simp [LinearMap.smul_apply, LinearMap.comp_apply] }
  have h_internal_phi : (DescentDatum.internalHom M N).φ =
      H1.trans (conj.trans H2.symm) := rfl
  have h_H1 : H1 ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f)) = F1 := by
    dsimp [H1, F1]; rw [Novikov.Miscellany.homBaseChangeEquiv_tmul]; simp only [one_smul]
  have h_H2 : H2 ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f)) = F2 := by
    dsimp [H2, F2]; rw [Novikov.Miscellany.homBaseChangeEquiv_tmul]; simp only [one_smul]
  change N.φ.toLinearMap ∘ₗ F1 = F2 ∘ₗ M.φ.toLinearMap ↔
    (DescentDatum.internalHom M N).φ
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f)) =
      ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f))
  constructor
  · intro h
    rw [h_internal_phi]
    change H2.symm (conj (H1 (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f))) =
      (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f)
    rw [h_H1, LinearEquiv.symm_apply_eq, h_H2]
    apply LinearMap.ext
    intro x
    have h_eval := LinearMap.congr_fun h (M.φ.symm x)
    change N.φ.toLinearMap (F1 (M.φ.symm x)) = F2 (M.φ.toLinearMap (M.φ.symm x)) at h_eval
    have h_M : M.φ.toLinearMap (M.φ.symm x) = x := M.φ.apply_symm_apply x
    rw [h_M] at h_eval
    exact h_eval
  · intro h
    rw [h_internal_phi] at h
    change H2.symm (conj (H1 (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f))) =
      (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] f) at h
    rw [h_H1, LinearEquiv.symm_apply_eq, h_H2] at h
    apply LinearMap.ext
    intro x
    have h_eval := LinearMap.congr_fun h (M.φ x)
    change N.φ.toLinearMap (F1 (M.φ.symm.toLinearMap (M.φ x))) = F2 (M.φ.toLinearMap x) at h_eval
    have h_M : M.φ.symm.toLinearMap (M.φ x) = x := M.φ.symm_apply_apply x
    rw [h_M] at h_eval
    exact h_eval

end DescentDatum

end Novikov.Descent.Abstract
