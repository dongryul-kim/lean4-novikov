module

public import Novikov.LinearAlgebra.BaseChange.AlongHom
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
public import Novikov.LinearAlgebra.BaseChange.Coherence
public import Novikov.LinearAlgebra.LinearMap -- shake: keep (inverting a square)
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Pullback and scalar-extension coherence

This file gives generic computation and naturality laws for `pullbackMap`, then
compares pulling back a scalar-extended linear equivalence with scalar-extending
its pullback.  The comparison is expressed entirely through the standard
associativity and commutative-square scalar-extension equivalences from
`Novikov.LinearAlgebra.BaseChange.Coherence`.

## Main declarations

* `pullbackMap_tmul_apply`: pure-tensor computation for a pulled-back equivalence.
* `pullbackMap_naturality`: naturality under a commuting pair of module maps.
* `baseChangeEquivOfCommSquare`: scalar extension of an equivalence around two
  commutative ring squares.
* `pullbackMap_baseChangeEquivOfCommSquare`: generic coherence between
  pullback and scalar extension.
-/

@[expose] public section

namespace Novikov.LinearAlgebra

open TensorProduct

section AbstractPullback

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

variable {R₃ : Type*} [CommRing R₃]

/-- Abstract pullback of a base-change equivalence along `g`. Given
`φ : R₂ ⊗[R₁,f₁] M₁ ≃ R₂ ⊗[R₁,f₂] M₂`, produces
`R₃ ⊗[R₁,h₁] M₁ ≃ R₃ ⊗[R₁,h₂] M₂` where `h₁ = g.comp f₁` and `h₂ = g.comp f₂`
(or propositionally equal ring homs via `hh₁`, `hh₂`). -/
noncomputable def pullbackMap (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (M₁ : Type*) [AddCommGroup M₁] [Module R₁ M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂) :
    baseChangeAlong h₁ M₁ ≃ₗ[R₃] baseChangeAlong h₂ M₂ :=
  letI := g.toAlgebra
  (baseChangeAssocOfEq f₁ g hh₁ M₁).symm.trans
    ((LinearEquiv.baseChange R₂ R₃ (baseChangeAlong f₁ M₁) (baseChangeAlong f₂ M₂) φ).trans
      (baseChangeAssocOfEq f₂ g hh₂ M₂))

/-- Pulling back an equivalence intertwines extension of scalars on both sides. -/
lemma pullbackMap_baseChangeAlongHom (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    {M N : Type*} [AddCommGroup M] [Module R₁ M] [AddCommGroup N] [Module R₁ N]
    (φ : baseChangeAlong f₁ M ≃ₗ[R₂] baseChangeAlong f₂ N) (x : baseChangeAlong f₁ M) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M N φ (baseChangeAlongHom f₁ g hh₁ M x) =
      baseChangeAlongHom f₂ g hh₂ N (φ x) := by
  subst h₁ h₂
  rw [baseChangeAlongHom_eq_assoc, baseChangeAlongHom_eq_assoc]
  simp only [pullbackMap, baseChangeAssocOfEq_rfl, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, baseChangeUnit_apply, LinearEquiv.baseChange_tmul]

end AbstractPullback

section PullbackMap

variable {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]

/-- A pulled-back linear equivalence evaluates on a pure tensor through the
standard scalar-extension associativity equivalence. -/
lemma pullbackMap_tmul_apply (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (M₁ : Type*) [AddCommGroup M₁] [Module R₁ M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂)
    (r : R₃) (m : M₁) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M₁ M₂ φ
      (letI : Algebra R₁ R₃ := h₁.toAlgebra; r ⊗ₜ[R₁] m) =
      (letI : Algebra R₁ R₂ := f₂.toAlgebra
       letI : Algebra R₂ R₃ := g.toAlgebra
       letI : Algebra R₁ R₃ := h₂.toAlgebra
       (baseChangeAssocOfEq f₂ g hh₂ M₂)
        (r ⊗ₜ[R₂] (φ ((letI : Algebra R₁ R₂ := f₁.toAlgebra
          (1 : R₂) ⊗ₜ[R₁] m))))) := by
  simp only [pullbackMap, LinearEquiv.trans_apply, baseChangeAssocOfEq_symm_tmul,
    LinearEquiv.baseChange_tmul]

/-- Pullback of a linear equivalence is natural under module maps that commute
with the original equivalences. -/
lemma pullbackMap_naturality
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (M₁ M₂ N₁ N₂ : Type*)
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₁ M₂]
    [AddCommGroup N₁] [Module R₁ N₁] [AddCommGroup N₂] [Module R₁ N₂]
    (φM : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂)
    (φN : baseChangeAlong f₁ N₁ ≃ₗ[R₂] baseChangeAlong f₂ N₂)
    (u₁ : M₁ →ₗ[R₁] N₁) (u₂ : M₂ →ₗ[R₁] N₂)
    (hφ : φN.toLinearMap ∘ₗ baseChangeMap f₁ u₁ =
      baseChangeMap f₂ u₂ ∘ₗ φM.toLinearMap) :
    (pullbackMap f₁ f₂ g hh₁ hh₂ N₁ N₂ φN).toLinearMap ∘ₗ
        baseChangeMap h₁ u₁ =
      baseChangeMap h₂ u₂ ∘ₗ
        (pullbackMap f₁ f₂ g hh₁ hh₂ M₁ M₂ φM).toLinearMap := by
  subst h₁
  subst h₂
  have h₁nat := baseChangeAssoc_baseChangeMap_naturality f₁ g u₁
  have h₁nat' := linearMap_comp_symm_of_comp h₁nat.symm
  have h₂nat := baseChangeAssoc_baseChangeMap_naturality f₂ g u₂
  let : Algebra R₂ R₃ := g.toAlgebra
  have hφg := congrArg (LinearMap.baseChange R₃) hφ
  simp only [LinearMap.baseChange_comp] at hφg
  change baseChangeMap g φN.toLinearMap ∘ₗ
      baseChangeMap g (baseChangeMap f₁ u₁) =
    baseChangeMap g (baseChangeMap f₂ u₂) ∘ₗ
      baseChangeMap g φM.toLinearMap at hφg
  apply LinearMap.ext
  intro x
  have e₁ := LinearMap.congr_fun h₁nat' x
  have eφ := LinearMap.congr_fun hφg ((baseChangeAssoc f₁ g M₁).symm x)
  have e₂ := LinearMap.congr_fun h₂nat
    (baseChangeMap g φM.toLinearMap ((baseChangeAssoc f₁ g M₁).symm x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at e₁ eφ e₂
  simp only [pullbackMap, baseChangeAssocOfEq_rfl, LinearEquiv.trans_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← e₁]
  change (baseChangeAssoc f₂ g N₂)
      (baseChangeMap g φN.toLinearMap
        (baseChangeMap g (baseChangeMap f₁ u₁)
          ((baseChangeAssoc f₁ g M₁).symm x))) =
    baseChangeMap (g.comp f₂) u₂
      ((baseChangeAssoc f₂ g M₂)
        (baseChangeMap g φM.toLinearMap ((baseChangeAssoc f₁ g M₁).symm x)))
  rw [eφ, e₂]

end PullbackMap

section BaseChangeEquiv

variable {R₁ R₂ S₁ S₂ : Type*}
  [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]

/-- Scalar extension of a linear equivalence around two compatible
commutative squares of ring homomorphisms. -/
noncomputable def baseChangeEquivOfCommSquare
    (q₁ : R₁ →+* S₁) (f₁ f₂ : R₁ →+* R₂)
    (f₁' f₂' : S₁ →+* S₂) (q₂ : R₂ →+* S₂)
    (hf₁ : q₂.comp f₁ = f₁'.comp q₁) (hf₂ : q₂.comp f₂ = f₂'.comp q₁)
    (M₁ : Type*) [AddCommGroup M₁] [Module R₁ M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂) :
    baseChangeAlong f₁' (baseChangeAlong q₁ M₁) ≃ₗ[S₂]
      baseChangeAlong f₂' (baseChangeAlong q₁ M₂) := by
  letI : Algebra R₂ S₂ := q₂.toAlgebra
  exact (baseChangeSquare q₁ f₁ f₁' q₂ hf₁.symm M₁).trans
    ((LinearEquiv.baseChange R₂ S₂ _ _ φ).trans
      (baseChangeSquare q₁ f₂ f₂' q₂ hf₂.symm M₂).symm)

/-- Pure-tensor computation for scalar extension of an equivalence around two
commutative squares. -/
lemma baseChangeEquivOfCommSquare_tmul
    (q₁ : R₁ →+* S₁) (f₁ f₂ : R₁ →+* R₂)
    (f₁' f₂' : S₁ →+* S₂) (q₂ : R₂ →+* S₂)
    (hf₁ : q₂.comp f₁ = f₁'.comp q₁) (hf₂ : q₂.comp f₂ = f₂'.comp q₁)
    (M₁ : Type*) [AddCommGroup M₁] [Module R₁ M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂)
    (r : S₂) (s : S₁) (m : M₁) :
    baseChangeEquivOfCommSquare q₁ f₁ f₂ f₁' f₂' q₂ hf₁ hf₂ M₁ M₂ φ
      ((letI : Algebra S₁ S₂ := f₁'.toAlgebra
        letI : Algebra R₁ S₁ := q₁.toAlgebra
        r ⊗ₜ[S₁] (s ⊗ₜ[R₁] m))) =
      (baseChangeSquare q₁ f₂ f₂' q₂ hf₂.symm M₂).symm
        ((letI : Algebra R₂ S₂ := q₂.toAlgebra
          letI : Algebra S₁ S₂ := f₁'.toAlgebra
          (s • r) ⊗ₜ[R₂]
            (φ ((letI : Algebra R₁ R₂ := f₁.toAlgebra
              (1 : R₂) ⊗ₜ[R₁] m))))) := by
  simp only [baseChangeEquivOfCommSquare, LinearEquiv.trans_apply]
  rw [baseChangeSquare_tmul, LinearEquiv.baseChange_tmul]

/-- Scalar extension around two commutative squares is natural under a
commuting pair of module maps. -/
lemma baseChangeEquivOfCommSquare_naturality
    (q₁ : R₁ →+* S₁) (f₁ f₂ : R₁ →+* R₂)
    (f₁' f₂' : S₁ →+* S₂) (q₂ : R₂ →+* S₂)
    (hf₁ : q₂.comp f₁ = f₁'.comp q₁) (hf₂ : q₂.comp f₂ = f₂'.comp q₁)
    {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₁ M₂]
    [AddCommGroup N₁] [Module R₁ N₁] [AddCommGroup N₂] [Module R₁ N₂]
    (φM : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂)
    (φN : baseChangeAlong f₁ N₁ ≃ₗ[R₂] baseChangeAlong f₂ N₂)
    (u₁ : M₁ →ₗ[R₁] N₁) (u₂ : M₂ →ₗ[R₁] N₂)
    (hφ : φN.toLinearMap ∘ₗ baseChangeMap f₁ u₁ =
      baseChangeMap f₂ u₂ ∘ₗ φM.toLinearMap) :
    (baseChangeEquivOfCommSquare q₁ f₁ f₂ f₁' f₂' q₂ hf₁ hf₂
        N₁ N₂ φN).toLinearMap ∘ₗ
        baseChangeMap f₁' (baseChangeMap q₁ u₁) =
      baseChangeMap f₂' (baseChangeMap q₁ u₂) ∘ₗ
        (baseChangeEquivOfCommSquare q₁ f₁ f₂ f₁' f₂' q₂ hf₁ hf₂
          M₁ M₂ φM).toLinearMap := by
  have hsq₁ := baseChangeSquare_naturality q₁ f₁ f₁' q₂ hf₁.symm u₁
  have hsq₂ := baseChangeSquare_naturality q₁ f₂ f₂' q₂ hf₂.symm u₂
  have hsq₂inv := (linearMap_comp_symm_of_comp hsq₂.symm).symm
  let : Algebra R₂ S₂ := q₂.toAlgebra
  have hφq := congrArg (LinearMap.baseChange S₂) hφ
  simp only [LinearMap.baseChange_comp] at hφq
  change baseChangeMap q₂ φN.toLinearMap ∘ₗ
      baseChangeMap q₂ (baseChangeMap f₁ u₁) =
    baseChangeMap q₂ (baseChangeMap f₂ u₂) ∘ₗ
      baseChangeMap q₂ φM.toLinearMap at hφq
  apply LinearMap.ext
  intro x
  have e₁ := LinearMap.congr_fun hsq₁ x
  have eφ := LinearMap.congr_fun hφq
    ((baseChangeSquare q₁ f₁ f₁' q₂ hf₁.symm M₁) x)
  have e₂ := LinearMap.congr_fun hsq₂inv
    (baseChangeMap q₂ φM.toLinearMap
      ((baseChangeSquare q₁ f₁ f₁' q₂ hf₁.symm M₁) x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at e₁ eφ e₂
  simp only [baseChangeEquivOfCommSquare, LinearEquiv.trans_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [e₁]
  change (baseChangeSquare q₁ f₂ f₂' q₂ hf₂.symm N₂).symm
      (baseChangeMap q₂ φN.toLinearMap
        (baseChangeMap q₂ (baseChangeMap f₁ u₁)
          ((baseChangeSquare q₁ f₁ f₁' q₂ hf₁.symm M₁) x))) = _
  rw [eφ, e₂]
  rfl

end BaseChangeEquiv

section PullbackBaseChangeCoherence

variable {R₁ R₂ R₃ S₁ S₂ S₃ : Type*}
  [CommRing R₁] [CommRing R₂] [CommRing R₃]
  [CommRing S₁] [CommRing S₂] [CommRing S₃]

/-- Pulling back an equivalence after scalar extension agrees, through the
canonical commutative-square comparisons, with scalar-extending its pullback.
This is the generic cube coherence used by all three descent cocycle faces. -/
lemma pullbackMap_baseChangeEquivOfCommSquare
    (q₁ : R₁ →+* S₁) (q₂ : R₂ →+* S₂) (q₃ : R₃ →+* S₃)
    (f₁ f₂ : R₁ →+* R₂) (f₁' f₂' : S₁ →+* S₂)
    (g : R₂ →+* R₃) (g' : S₂ →+* S₃)
    (hf₁ : q₂.comp f₁ = f₁'.comp q₁) (hf₂ : q₂.comp f₂ = f₂'.comp q₁)
    (hg : q₃.comp g = g'.comp q₂)
    {h₁ h₂ : R₁ →+* R₃} (hgf₁ : g.comp f₁ = h₁) (hgf₂ : g.comp f₂ = h₂)
    {h₁' h₂' : S₁ →+* S₃} (hgf₁' : g'.comp f₁' = h₁')
    (hgf₂' : g'.comp f₂' = h₂')
    (hh₁ : h₁'.comp q₁ = q₃.comp h₁) (hh₂ : h₂'.comp q₁ = q₃.comp h₂)
    (M₁ : Type*) [AddCommGroup M₁] [Module R₁ M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂) :
    (baseChangeSquare q₁ h₂ h₂' q₃ hh₂ M₂).toLinearMap ∘ₗ
        (pullbackMap f₁' f₂' g' hgf₁' hgf₂'
          (baseChangeAlong q₁ M₁) (baseChangeAlong q₁ M₂)
          (baseChangeEquivOfCommSquare q₁ f₁ f₂ f₁' f₂' q₂ hf₁ hf₂
            M₁ M₂ φ)).toLinearMap =
      (letI : Algebra R₃ S₃ := q₃.toAlgebra
       LinearEquiv.baseChange R₃ S₃ (baseChangeAlong h₁ M₁)
         (baseChangeAlong h₂ M₂)
         (pullbackMap f₁ f₂ g hgf₁ hgf₂ M₁ M₂ φ)).toLinearMap ∘ₗ
        (baseChangeSquare q₁ h₁ h₁' q₃ hh₁ M₁).toLinearMap := by
  refine baseChange_ext₂ q₁ h₁' (M := M₁) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [pullbackMap_tmul_apply, baseChangeEquivOfCommSquare_tmul,
    baseChangeSquare_tmul, LinearEquiv.baseChange_tmul, pullbackMap_tmul_apply]
  generalize φ (letI := f₁.toAlgebra; (1 : R₂) ⊗ₜ[R₁] m) = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul c m' =>
    let := g.toAlgebra
    let := h₂.toAlgebra
    let := q₃.toAlgebra
    rw [baseChangeSquare_symm_tmul, baseChangeAssocOfEq_tmul, baseChangeSquare_tmul]
    simp only [baseChangeAssocOfEq_tmul, Algebra.smul_def, map_one, mul_one, one_mul]
    rw [tmul_eq_smul_one_tmul ((algebraMap R₂ R₃) c) m', tmul_smul, smul_tmul']
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
    exact congrArg (fun r => r ⊗ₜ[R₃] ((1 : R₃) ⊗ₜ[R₁] m')) (RingHom.congr_fun hg c).symm

end PullbackBaseChangeCoherence

section Self

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of the ring along a ring homomorphism, identified with the target ring. -/
noncomputable def baseChangeSelfEquiv (f : R →+* S) :
    baseChangeAlong f R ≃ₗ[S] S := by
  letI : Algebra R S := f.toAlgebra
  exact TensorProduct.AlgebraTensorModule.rid R S S

@[simp]
lemma baseChangeSelfEquiv_tmul (f : R →+* S) (s : S) (r : R) :
    baseChangeSelfEquiv f ((letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] r)) =
      f r * s := by
  let : Algebra R S := f.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid R S S) (s ⊗ₜ[R] r) = f r * s
  rw [TensorProduct.AlgebraTensorModule.rid_tmul]
  rfl

@[simp]
lemma baseChangeSelfEquiv_symm_apply (f : R →+* S) (s : S) :
    (baseChangeSelfEquiv f).symm s =
      (letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] (1 : R)) := by
  let : Algebra R S := f.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid R S S).symm s = s ⊗ₜ[R] (1 : R)
  rw [TensorProduct.AlgebraTensorModule.rid_symm_apply]

/-- The self-base-change identification along a composite ring homomorphism
factors through the associativity comparison and the individual
identifications. -/
lemma baseChangeSelfEquiv_comp {T : Type*} [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    (baseChangeSelfEquiv (g.comp f)).toLinearMap =
      (baseChangeSelfEquiv g).toLinearMap ∘ₗ
        (baseChangeMap g (baseChangeSelfEquiv f).toLinearMap ∘ₗ
          (baseChangeAssoc f g R).symm.toLinearMap) := by
  let : Algebra R T := (g.comp f).toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro t r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeAssoc_symm_tmul,
    baseChangeMap_tmul, baseChangeSelfEquiv_tmul, RingHom.comp_apply, mul_one]

/-- The commutative-square comparison for a commuting cube of scalar
extensions intertwines the self-base-change identification with the canonical
tensor-unit identifications. -/
lemma baseChangeSquare_baseChangeSelfEquiv_comp_rid
    {A B C T : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    (π₀ : A →+* B) (f₀ : A →+* C) (f₁ : B →+* T) (π : C →+* T)
    (h : f₁.comp π₀ = π.comp f₀) :
    (baseChangeSelfEquiv f₁).toLinearMap ∘ₗ
        baseChangeMap f₁
          (letI : Algebra A B := π₀.toAlgebra
           (TensorProduct.AlgebraTensorModule.rid A B B).toLinearMap) =
      (letI : Algebra C T := π.toAlgebra
       (TensorProduct.AlgebraTensorModule.rid C T T).toLinearMap) ∘ₗ
        (baseChangeMap π (baseChangeSelfEquiv f₀).toLinearMap ∘ₗ
          (baseChangeSquare π₀ f₀ f₁ π h A).toLinearMap) := by
  refine baseChange_ext₂ π₀ f₁ (M := A) fun a => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap_tmul,
    baseChangeSquare_tmul, baseChangeSelfEquiv_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_one, mul_one]
  exact RingHom.congr_fun h a

/-- Pulling back the canonical self-base-change equivalence remains canonical. -/
lemma pullbackMap_baseChangeSelfEquiv
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂) :
    pullbackMap f₁ f₂ g hh₁ hh₂ R₁ R₁
      ((baseChangeSelfEquiv f₁).trans (baseChangeSelfEquiv f₂).symm) =
    (baseChangeSelfEquiv h₁).trans (baseChangeSelfEquiv h₂).symm := by
  subst hh₁
  subst hh₂
  let : Algebra R₁ R₃ := (g.comp f₁).toAlgebra
  apply LinearEquiv.toLinearMap_injective
  rw [LinearEquiv.coe_trans, LinearEquiv.eq_toLinearMap_symm_comp]
  apply TensorProduct.AlgebraTensorModule.ext
  intro r a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, pullbackMap_tmul_apply,
    LinearEquiv.trans_apply, baseChangeSelfEquiv_tmul, baseChangeSelfEquiv_symm_apply,
    baseChangeAssocOfEq_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    RingHom.comp_apply, map_one, mul_one, one_mul]

end Self

end Novikov.LinearAlgebra
