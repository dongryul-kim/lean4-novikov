module

public import Novikov.LinearAlgebra.BaseChange.Pullback
public import Novikov.LinearAlgebra.BaseChange.Hom
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (association)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit maps)
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Conjugation of internal Hom under scalar extension and pullback
-/

@[expose] public section

namespace Novikov.LinearAlgebra

open TensorProduct

variable {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]

/-- Conjugation of base-change equivs on the internal Hom: given
`φ_M : R₂ ⊗[R₁,f₁] M ≃ R₂ ⊗[R₁,f₂] M` and `φ_N : R₂ ⊗[R₁,f₁] N ≃ R₂ ⊗[R₁,f₂] N`,
the map `u ↦ φ_N ∘ u ∘ φ_M⁻¹` transported through `homBaseChangeEquiv`. -/
noncomputable def homConj (f₁ f₂ : R₁ →+* R₂)
    (M N : Type*) [AddCommGroup M] [Module R₁ M]
    [Module.Finite R₁ M] [Module.Projective R₁ M]
    [AddCommGroup N] [Module R₁ N]
    (φM : baseChangeAlong f₁ M ≃ₗ[R₂] baseChangeAlong f₂ M)
    (φN : baseChangeAlong f₁ N ≃ₗ[R₂] baseChangeAlong f₂ N) :
    baseChangeAlong f₁ (M →ₗ[R₁] N) ≃ₗ[R₂] baseChangeAlong f₂ (M →ₗ[R₁] N) :=
  let H1 : baseChangeAlong f₁ (M →ₗ[R₁] N) ≃ₗ[R₂]
           (baseChangeAlong f₁ M →ₗ[R₂] baseChangeAlong f₁ N) :=
    letI : Algebra R₁ R₂ := f₁.toAlgebra
    homBaseChangeEquiv (R := R₁) R₂
  let H2 : baseChangeAlong f₂ (M →ₗ[R₁] N) ≃ₗ[R₂]
           (baseChangeAlong f₂ M →ₗ[R₂] baseChangeAlong f₂ N) :=
    letI : Algebra R₁ R₂ := f₂.toAlgebra
    homBaseChangeEquiv (R := R₁) R₂
  H1.trans ((φM.arrowCongr φN).trans H2.symm)

/-- Applying `homBaseChangeEquiv` after `homConj` is conjugation by the two
base-change equivalences. -/
lemma homBaseChangeEquiv_homConj
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f₁ f₂ : R₁ →+* R₂)
    (M N : Type*) [AddCommGroup M] [Module R₁ M]
    [Module.Finite R₁ M] [Module.Projective R₁ M]
    [AddCommGroup N] [Module R₁ N]
    (φM : baseChangeAlong f₁ M ≃ₗ[R₂] baseChangeAlong f₂ M)
    (φN : baseChangeAlong f₁ N ≃ₗ[R₂] baseChangeAlong f₂ N)
    (x : baseChangeAlong f₁ (M →ₗ[R₁] N)) :
    (letI : Algebra R₁ R₂ := f₂.toAlgebra
     homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂)
        (homConj f₁ f₂ M N φM φN x) =
      φN.toLinearMap ∘ₗ
        ((letI : Algebra R₁ R₂ := f₁.toAlgebra
          homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂) x) ∘ₗ
        φM.symm.toLinearMap := by
  ext y
  simp [homConj, LinearEquiv.arrowCongr_apply]

/-- The Hom comparison for two successive base changes agrees with that for the
composite after identifying the source and target by `baseChangeAssoc`. -/
lemma homBaseChangeEquiv_baseChangeAssoc
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T)
    (M N : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] :
    letI : Algebra R S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra R T := (g.comp f).toAlgebra
    LinearMap.llcomp T (T ⊗[S] (S ⊗[R] M)) _ _ (baseChangeAssoc f g N).toLinearMap ∘ₗ
        (homBaseChangeEquiv (R := S) (M := S ⊗[R] M) (N := S ⊗[R] N) T).toLinearMap ∘ₗ
        LinearMap.baseChange T (homBaseChangeEquiv (R := R) (M := M) (N := N) S).toLinearMap =
      LinearMap.lcomp T (T ⊗[R] N) (baseChangeAssoc f g M).toLinearMap ∘ₗ
        (homBaseChangeEquiv (R := R) (M := M) (N := N) T).toLinearMap ∘ₗ
        (baseChangeAssoc f g (M →ₗ[R] N)).toLinearMap := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  refine baseChange_ext₂ f g (M := M →ₗ[R] N) fun η => ?_
  refine baseChange_ext₂ f g (M := M) fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul, homBaseChangeEquiv_tmul,
    baseChangeAssoc_tmul, one_smul]

/-- Naturality helper: `homBaseChangeEquiv` at the composed algebra
`(g ∘ f)`, applied to a `baseChangeAssoc`-image of `r ⊗ v`, agrees with
`r • s ⊗ (H_f v)(1 ⊗ m)` after applying to a tensor `(s, m)`. -/
private lemma homBaseChangeEquiv_baseChange_assoc_apply_tmul
    (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    (M N : Type*) [AddCommGroup M] [Module R₁ M]
    [Module.Finite R₁ M] [Module.Projective R₁ M]
    [AddCommGroup N] [Module R₁ N]
    (r s : R₃) (m : M)
    (v : letI : Algebra R₁ R₂ := f.toAlgebra
         R₂ ⊗[R₁] (M →ₗ[R₁] N)) :
    letI : Algebra R₁ R₂ := f.toAlgebra
    letI : Algebra R₂ R₃ := g.toAlgebra
    letI : Algebra R₁ R₃ := (g.comp f).toAlgebra
    ((homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₃)
      ((baseChangeAssoc f g (M →ₗ[R₁] N))
        (r ⊗ₜ[R₂] v))) (s ⊗ₜ[R₁] m) =
    r • ((baseChangeAssoc f g N)
      (s ⊗ₜ[R₂] ((homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂) v
        (1 ⊗ₜ[R₁] m)))) := by
  let : Algebra R₁ R₂ := f.toAlgebra
  let : Algebra R₂ R₃ := g.toAlgebra
  let : Algebra R₁ R₃ := (g.comp f).toAlgebra
  have h := LinearMap.congr_fun₂ (homBaseChangeEquiv_baseChangeAssoc f g M N)
    (r ⊗ₜ[R₂] v) (s ⊗ₜ[R₂] ((1 : R₂) ⊗ₜ[R₁] m))
  simpa only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul, homBaseChangeEquiv_tmul,
    LinearMap.smul_apply, map_smul, baseChangeAssoc_tmul, one_smul] using h.symm

/-- The conjugation lemma: pulling back `homConj φ_M φ_N` along `g` and
applying `homBaseChangeEquiv` at the `h₂`-algebra equals the conjugation
of the level-3 base-change of `x` by the pullbacks of `φ_M` and `φ_N`.
Here `h₁` and `h₂` are ring homs propositionally equal to `g.comp f₁` and `g.comp f₂`. -/
lemma homBaseChangeEquiv_pullbackMap_homConj (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (M N : Type*) [AddCommGroup M] [Module R₁ M]
    [Module.Finite R₁ M] [Module.Projective R₁ M]
    [AddCommGroup N] [Module R₁ N]
    (φM : baseChangeAlong f₁ M ≃ₗ[R₂] baseChangeAlong f₂ M)
    (φN : baseChangeAlong f₁ N ≃ₗ[R₂] baseChangeAlong f₂ N)
    (x : baseChangeAlong h₁ (M →ₗ[R₁] N)) :
    (letI : Algebra R₁ R₃ := h₂.toAlgebra
     homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₃)
        (pullbackMap f₁ f₂ g hh₁ hh₂ (M →ₗ[R₁] N) (M →ₗ[R₁] N)
          (homConj f₁ f₂ M N φM φN) x) =
      (pullbackMap f₁ f₂ g hh₁ hh₂ N N φN).toLinearMap ∘ₗ
        ((letI : Algebra R₁ R₃ := h₁.toAlgebra
          homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₃) x) ∘ₗ
        (pullbackMap f₁ f₂ g hh₁ hh₂ M M φM).symm.toLinearMap := by
  subst hh₁; subst hh₂
  let : Algebra R₁ R₃ := (g.comp f₁).toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    let A2 : Algebra R₁ R₃ := (g.comp f₂).toAlgebra
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      -- Reduce both sides to a common form using the naturality helper and
      -- `baseChangeAssoc_naturality`.
      simp only [pullbackMap, baseChangeAssocOfEq_rfl, homConj, LinearEquiv.trans_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
        baseChangeAssoc_symm_tmul, LinearEquiv.baseChange_tmul, homBaseChangeEquiv_tmul]
      -- LHS: apply naturality helper.
      rw [homBaseChangeEquiv_baseChange_assoc_apply_tmul,
          LinearEquiv.apply_symm_apply]
      -- LHS = r • baseChangeAssoc f₂ g N (s ⊗ L(1 ⊗ m)) where L is the conj
      -- RHS: simplify via baseChangeAssoc_naturality.
      have hnat := baseChangeAssoc_naturality
        (M := M) (N := N) f₁ g f
      have hnat_apply := congrFun (congrArg DFunLike.coe hnat)
        ((letI : Algebra R₁ R₂ := f₁.toAlgebra
          letI : Algebra R₂ R₃ := g.toAlgebra
          s ⊗ₜ[R₂] φM.symm (letI : Algebra R₁ R₂ := f₂.toAlgebra; 1 ⊗ₜ[R₁] m)))
      simp only [LinearMap.coe_comp, Function.comp_apply,
                LinearEquiv.coe_toLinearMap] at hnat_apply
      dsimp
      simp only [baseChangeAssoc_symm_tmul, ← LinearEquiv.baseChange_symm,
        LinearEquiv.baseChange_tmul]
      rw [hnat_apply]
      simp
    | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
    rw [hx, hy]

end Novikov.LinearAlgebra
