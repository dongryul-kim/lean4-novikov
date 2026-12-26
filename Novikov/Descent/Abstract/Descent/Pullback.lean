module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.AlongHom
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (pullback reassociation)
public import Novikov.LinearAlgebra.BaseChange.Hom
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Descent data over a cosimplicial ring

A *cosimplicial ring* (truncated to levels 1–3) consists of three rings
`R₁, R₂, R₃` together with ring homomorphisms

```
       π₁
  R₁ ------> R₂
       π₂

           π₁₂
         ------>
  R₁  →  R₂  π₁₃  R₃
         ------>
           π₂₃

  R₁ ------> R₃
       ρ₁, ρ₂, ρ₃
```

satisfying the composition identities
  ρ₁ = π₁₂ ∘ π₁ = π₁₃ ∘ π₁
  ρ₂ = π₁₂ ∘ π₂ = π₂₃ ∘ π₁
  ρ₃ = π₁₃ ∘ π₂ = π₂₃ ∘ π₂

Given a cosimplicial ring `C`, a *descent datum* is a finite projective
`R₁`-module `M` together with an `R₂`-linear isomorphism
`φ : R₂ ⊗_{R₁, π₁} M ≃ R₂ ⊗_{R₁, π₂} M` satisfying the cocycle condition
`π₂₃^* φ ∘ π₁₂^* φ = π₁₃^* φ`.
-/

@[expose] public section

open TensorProduct
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra

-- The three ring universes appear together in the structure type but separately in its fields.
/-- A cosimplicial ring truncated to levels 1–3.

This is a face-only truncation: it contains exactly the listed coface maps, not
all maps of a truncated simplex category and no degeneracy maps. The composites
`ρ_i : R₁ → R₃` are *defined* by specific compositions of the face maps, with
three propositional identifications among the alternate compositions (one per
`ρ_i`). Choosing definitions rather than fields lets `pullbackMap₂₃` be a
clean term-mode definition (no `rw`). -/
structure CosimplicialRing where
  /-- The level-one coefficient ring. -/
  R₁ : Type*
  /-- The level-two ring on which descent isomorphisms live. -/
  R₂ : Type*
  /-- The level-three ring on which the cocycle identity lives. -/
  R₃ : Type*
  [instR₁ : CommRing R₁]
  [instR₂ : CommRing R₂]
  [instR₃ : CommRing R₃]
  /-- The first face map from level one to level two. -/
  π₁ : R₁ →+* R₂
  /-- The second face map from level one to level two. -/
  π₂ : R₁ →+* R₂
  /-- The `π₁₂` face map from level two to level three. -/
  π₁₂ : R₂ →+* R₃
  /-- The `π₁₃` face map from level two to level three. -/
  π₁₃ : R₂ →+* R₃
  /-- The `π₂₃` face map from level two to level three. -/
  π₂₃ : R₂ →+* R₃
  /-- ρ₁ has two equivalent expressions; this is the one not picked as the def. -/
  π₁₃_π₁_eq_π₁₂_π₁ : π₁₃.comp π₁ = π₁₂.comp π₁
  /-- ρ₂ has two equivalent expressions; this is the one not picked as the def. -/
  π₁₂_π₂_eq_π₂₃_π₁ : π₁₂.comp π₂ = π₂₃.comp π₁
  /-- ρ₃ has two equivalent expressions; this is the one not picked as the def. -/
  π₁₃_π₂_eq_π₂₃_π₂ : π₁₃.comp π₂ = π₂₃.comp π₂

variable (C : CosimplicialRing)

-- Export the instances
attribute [instance] CosimplicialRing.instR₁ CosimplicialRing.instR₂ CosimplicialRing.instR₃

/-- The composite `R₁ → R₂ → R₃` along `π₁` then `π₁₂`. -/
def CosimplicialRing.ρ₁ (C : CosimplicialRing) : C.R₁ →+* C.R₃ := C.π₁₂.comp C.π₁
/-- The composite `R₁ → R₂ → R₃` along `π₁` then `π₂₃`. -/
def CosimplicialRing.ρ₂ (C : CosimplicialRing) : C.R₁ →+* C.R₃ := C.π₂₃.comp C.π₁
/-- The composite `R₁ → R₂ → R₃` along `π₂` then `π₂₃`. -/
def CosimplicialRing.ρ₃ (C : CosimplicialRing) : C.R₁ →+* C.R₃ := C.π₂₃.comp C.π₂

lemma CosimplicialRing.ρ₁_eq_π₁₂_π₁ : C.ρ₁ = C.π₁₂.comp C.π₁ := rfl
lemma CosimplicialRing.ρ₁_eq_π₁₃_π₁ : C.ρ₁ = C.π₁₃.comp C.π₁ := C.π₁₃_π₁_eq_π₁₂_π₁.symm
lemma CosimplicialRing.ρ₂_eq_π₂₃_π₁ : C.ρ₂ = C.π₂₃.comp C.π₁ := rfl
lemma CosimplicialRing.ρ₂_eq_π₁₂_π₂ : C.ρ₂ = C.π₁₂.comp C.π₂ := C.π₁₂_π₂_eq_π₂₃_π₁.symm
lemma CosimplicialRing.ρ₃_eq_π₂₃_π₂ : C.ρ₃ = C.π₂₃.comp C.π₂ := rfl
lemma CosimplicialRing.ρ₃_eq_π₁₃_π₂ : C.ρ₃ = C.π₁₃.comp C.π₂ := C.π₁₃_π₂_eq_π₂₃_π₂.symm

/-! ### Pullback (base change) types

Each ring homomorphism `f : R →+* S` induces an algebra structure and hence a
pullback operation `M ↦ S ⊗_{R, f} M`.  We define a family of reducible aliases
for the pullbacks along the face maps. -/

/-- Pullback along `π₁`. -/
@[reducible]
def π₁s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.π₁ M

/-- Pullback along `π₂`. -/
@[reducible]
def π₂s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.π₂ M

/-- Pullback along `ρ₁`. -/
@[reducible]
def ρ₁s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.ρ₁ M

/-- Pullback along `ρ₂`. -/
@[reducible]
def ρ₂s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.ρ₂ M

/-- Pullback along `ρ₃`. -/
@[reducible]
def ρ₃s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.ρ₃ M

/-! ### Extending the second pullback to a triple overlap -/

namespace CosimplicialRing

variable (M : Type*) [AddCommGroup M] [Module C.R₁ M]

/-- Extension of `π₂^* M` along `π₁₂` to the second vertex. -/
noncomputable def π₁₂Star : π₂s C M →ₛₗ[C.π₁₂] ρ₂s C M :=
  baseChangeAlongHom C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M

/-- Extension of `π₂^* M` along `π₁₃` to the third vertex. -/
noncomputable def π₁₃Star : π₂s C M →ₛₗ[C.π₁₃] ρ₃s C M :=
  baseChangeAlongHom C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M

/-- Extension of `π₂^* M` along `π₂₃` to the third vertex. -/
noncomputable def π₂₃Star : π₂s C M →ₛₗ[C.π₂₃] ρ₃s C M :=
  baseChangeAlongHom C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M

@[simp]
lemma π₁₂Star_unit (m : M) : C.π₁₂Star M (baseChangeUnit C.π₂ m) = baseChangeUnit C.ρ₂ m :=
  baseChangeAlongHom_unit _ _ _ _ _

@[simp]
lemma π₁₃Star_unit (m : M) : C.π₁₃Star M (baseChangeUnit C.π₂ m) = baseChangeUnit C.ρ₃ m :=
  baseChangeAlongHom_unit _ _ _ _ _

@[simp]
lemma π₂₃Star_unit (m : M) : C.π₂₃Star M (baseChangeUnit C.π₂ m) = baseChangeUnit C.ρ₃ m :=
  baseChangeAlongHom_unit _ _ _ _ _

variable {M} {N : Type*} [AddCommGroup N] [Module C.R₁ N]

lemma π₁₃Star_baseChangeMap (f : M →ₗ[C.R₁] N) (x : π₂s C M) :
    C.π₁₃Star N (baseChangeMap C.π₂ f x) = baseChangeMap C.ρ₃ f (C.π₁₃Star M x) :=
  baseChangeAlongHom_baseChangeMap _ _ _ f x

lemma π₂₃Star_baseChangeMap (f : M →ₗ[C.R₁] N) (x : π₂s C M) :
    C.π₂₃Star N (baseChangeMap C.π₂ f x) = baseChangeMap C.ρ₃ f (C.π₂₃Star M x) :=
  baseChangeAlongHom_baseChangeMap _ _ _ f x

end CosimplicialRing

/-! ### Abstract pullback along a ring map

Given ring homomorphisms `f₁ f₂ : R₁ →+* R₂` and `g : R₂ →+* R₃`, with
composites `h₁ = g.comp f₁` and `h₂ = g.comp f₂`, an `R₂`-linear equivalence

  `φ : R₂ ⊗[R₁, f₁] M₁ ≃ R₂ ⊗[R₁, f₂] M₂`

base-changes along `g` to an `R₃`-linear equivalence

  `R₃ ⊗[R₁, h₁] M₁ ≃ R₃ ⊗[R₁, h₂] M₂`.

This subsumes `pullbackMap₁₂`, `pullbackMap₁₃`, `pullbackMap₂₃`. -/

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

lemma pullbackMap_tmul_eq_tmul (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁)
    {h₂ : R₁ →+* R₃} (hh₂ : g.comp f₂ = h₂)
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChangeAlong f₁ M₁ ≃ₗ[R₂] baseChangeAlong f₂ M₂)
    (r : R₃) (m : M₁) (r' : R₃) (m' : M₂)
    (h : (pullbackMap f₁ f₂ g rfl rfl M₁ M₂ φ)
          (letI : Algebra R₁ R₃ := (g.comp f₁).toAlgebra; r ⊗ₜ[R₁] m) =
        (letI : Algebra R₁ R₃ := (g.comp f₂).toAlgebra; r' ⊗ₜ[R₁] m')) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M₁ M₂ φ
      (letI : Algebra R₁ R₃ := h₁.toAlgebra; r ⊗ₜ[R₁] m) =
      (letI : Algebra R₁ R₃ := h₂.toAlgebra; r' ⊗ₜ[R₁] m') := by
  subst hh₁ hh₂
  exact h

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
    Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) R₂
  let H2 : baseChangeAlong f₂ (M →ₗ[R₁] N) ≃ₗ[R₂]
           (baseChangeAlong f₂ M →ₗ[R₂] baseChangeAlong f₂ N) :=
    letI : Algebra R₁ R₂ := f₂.toAlgebra
    Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) R₂
  H1.trans ((φM.arrowCongr φN).trans H2.symm)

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
    ((Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₃)
      ((Novikov.LinearAlgebra.baseChangeAssoc f g (M →ₗ[R₁] N))
        (r ⊗ₜ[R₂] v))) (s ⊗ₜ[R₁] m) =
    r • ((Novikov.LinearAlgebra.baseChangeAssoc f g N)
      (s ⊗ₜ[R₂] ((Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂) v
        (1 ⊗ₜ[R₁] m)))) := by
  let : Algebra R₁ R₂ := f.toAlgebra
  let : Algebra R₂ R₃ := g.toAlgebra
  let : Algebra R₁ R₃ := (g.comp f).toAlgebra
  have : IsScalarTower R₁ R₂ R₃ :=
    IsScalarTower.of_algebraMap_eq (R := R₁) (S := R₂) (A := R₃) (fun _ => rfl)
  induction v using TensorProduct.inductionOn with
  | tmul a u =>
    simp only [Novikov.LinearAlgebra.baseChangeAssoc_tmul,
               Novikov.LinearAlgebra.homBaseChangeEquiv_tmul,
               LinearMap.smul_apply, LinearMap.baseChange_tmul,
               TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    -- Goal: (a • r * s) ⊗ u m = (r * a • s) ⊗ u m
    congr 1
    simp [Algebra.smul_def, mul_comm, mul_left_comm]
  | add v1 v2 h1 h2 =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, smul_add]
    rw [h1, h2]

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
     Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₃)
        (pullbackMap f₁ f₂ g hh₁ hh₂ (M →ₗ[R₁] N) (M →ₗ[R₁] N)
          (homConj f₁ f₂ M N φM φN) x) =
      (pullbackMap f₁ f₂ g hh₁ hh₂ N N φN).toLinearMap ∘ₗ
        ((letI : Algebra R₁ R₃ := h₁.toAlgebra
          Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₃) x) ∘ₗ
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
      have hnat := Novikov.LinearAlgebra.baseChangeAssoc_naturality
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

end AbstractPullback

/-! ### Pullback of a linear equivalence

Given `φ : π₁^* M ≃ π₂^* M`, we can pull it back along a face map
`h : R₂ →+* R₃` to obtain `ρ_a^* M ≃ ρ_b^* M`.  These are concrete
instances of the abstract `pullbackMap` above, specialised so that the
codomain composition matches the chosen definition of `ρ₂`/`ρ₃`. -/

/-- Pullback of `φ` along `π₁₂`, giving `ρ₁^* M ≃ ρ₂^* M`.

Instance of `pullbackMap` with `(g, f₁, f₂) = (π₁₂, π₁, π₂)`,
codomains `(h₁, h₂) = (ρ₁, ρ₂)`, and propositional witnesses
`ρ₁_eq_π₁₂_π₁.symm` (definitional `rfl`) and `ρ₂_eq_π₁₂_π₂.symm`. -/
noncomputable def pullbackMap₁₂ (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M) :
    ρ₁s C M ≃ₗ[C.R₃] ρ₂s C M :=
  Novikov.Descent.Abstract.pullbackMap C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm M M φ

/-- Pullback of `φ` along `π₁₃`, giving `ρ₁^* M ≃ ρ₃^* M`.

Instance of `pullbackMap` with `(g, f₁, f₂) = (π₁₃, π₁, π₂)`,
codomains `(h₁, h₂) = (ρ₁, ρ₃)`, and propositional witnesses
`ρ₁_eq_π₁₃_π₁.symm` and `ρ₃_eq_π₁₃_π₂.symm`. -/
noncomputable def pullbackMap₁₃ (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M) :
    ρ₁s C M ≃ₗ[C.R₃] ρ₃s C M :=
  Novikov.Descent.Abstract.pullbackMap C.π₁ C.π₂ C.π₁₃
    C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm M M φ

/-- Pullback of `φ` along `π₂₃`, giving `ρ₂^* M ≃ ρ₃^* M`.

Both face identities hold definitionally. We give the witnesses explicitly to keep
`ρ₂` and `ρ₃` visible when unfolding the pullback. -/
noncomputable def pullbackMap₂₃ (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M) :
    ρ₂s C M ≃ₗ[C.R₃] ρ₃s C M :=
  pullbackMap C.π₁ C.π₂ C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm M M φ

end Novikov.Descent.Abstract
