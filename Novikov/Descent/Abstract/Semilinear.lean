import Novikov.Descent.Abstract.Descent
import Novikov.Miscellany.Semilinear

/-!
# Semilinear descent infrastructure

Generic compatibility lemmas between semilinear base-change maps, natural
scalar extension, and the pullback operations used by descent data.
-/

namespace Novikov.Descent.Abstract

open Novikov.Miscellany

private noncomputable instance ringEquivRingHomInvPair
    {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

private noncomputable instance ringEquivRingHomInvPairSymm
    {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- Naturality of semilinear base-change self-maps under `pullbackMap`, provided
that the semilinear ring automorphism fixes the image of the pullback map. -/
lemma pullbackMap_baseChangeSemilinearSelf
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (σ σinv : R₃ →+* R₃) [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hσg : σ.comp g = g) (hσing : σinv.comp g = g)
    (hσ1 : σ.comp h₁ = h₁) (hσin1 : σinv.comp h₁ = h₁)
    (hσ2 : σ.comp h₂ = h₂) (hσin2 : σinv.comp h₂ = h₂)
    (M₁ : Type*) [AddCommGroup M₁] [Module R₁ M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChange_along f₁ M₁ ≃ₗ[R₂] baseChange_along f₂ M₂)
    (x : baseChange_along h₁ M₁) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M₁ M₂ φ
        (baseChangeSemilinearSelf h₁ σ σinv hσ1 hσin1 M₁ x) =
      baseChangeSemilinearSelf h₂ σ σinv hσ2 hσin2 M₂
        (pullbackMap f₁ f₂ g hh₁ hh₂ M₁ M₂ φ x) := by
  subst hh₁; subst hh₂
  letI : Algebra R₂ R₃ := g.toAlgebra
  have hpb : ∀ z, pullbackMap f₁ f₂ g rfl rfl M₁ M₂ φ z =
      baseChange_assoc f₂ g M₂
        ((LinearEquiv.baseChange R₂ R₃ (baseChange_along f₁ M₁) (baseChange_along f₂ M₂) φ)
          ((baseChange_assoc f₁ g M₁).symm z)) := fun z => rfl
  simp only [hpb]
  have hA : (baseChange_assoc f₁ g M₁).symm
        (baseChangeSemilinearSelf (g.comp f₁) σ σinv hσ1 hσin1 M₁ x) =
      baseChangeSemilinearSelf g σ σinv hσg hσing (baseChange_along f₁ M₁)
        ((baseChange_assoc f₁ g M₁).symm x) := by
    have h1 := baseChangeSemilinearSelf_baseChange_assoc f₁ g σ σinv hσg hσing hσ1 hσin1 M₁
      ((baseChange_assoc f₁ g M₁).symm x)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact (LinearEquiv.symm_apply_eq _).mpr h1
  rw [hA, baseChangeSemilinearSelf_baseChange_comm g σ σinv hσg hσing φ,
    ← baseChangeSemilinearSelf_baseChange_assoc f₂ g σ σinv hσg hσing hσ2 hσin2 M₂]

/-- The `RingEquiv`-bundled form of
`pullbackMap_baseChangeSemilinearSelf`. -/
lemma pullbackMap_baseChangeSemilinearSelfEquiv
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (σ : R₃ ≃+* R₃)
    (hσg : RingEquivFixes σ g) (hσ1 : RingEquivFixes σ h₁)
    (hσ2 : RingEquivFixes σ h₂)
    (M₁ : Type*) [AddCommGroup M₁] [Module R₁ M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module R₁ M₂]
    (φ : baseChange_along f₁ M₁ ≃ₗ[R₂] baseChange_along f₂ M₂)
    (x : baseChange_along h₁ M₁) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M₁ M₂ φ
        (baseChangeSemilinearSelfEquiv h₁ σ hσ1 M₁ x) =
      baseChangeSemilinearSelfEquiv h₂ σ hσ2 M₂
        (pullbackMap f₁ f₂ g hh₁ hh₂ M₁ M₂ φ x) := by
  subst hh₁; subst hh₂
  letI : Algebra R₂ R₃ := g.toAlgebra
  have hpb : ∀ z, pullbackMap f₁ f₂ g rfl rfl M₁ M₂ φ z =
      baseChange_assoc f₂ g M₂
        ((LinearEquiv.baseChange R₂ R₃ (baseChange_along f₁ M₁) (baseChange_along f₂ M₂) φ)
          ((baseChange_assoc f₁ g M₁).symm z)) := fun z => rfl
  simp only [hpb]
  have hA : (baseChange_assoc f₁ g M₁).symm
        (baseChangeSemilinearSelfEquiv (g.comp f₁) σ hσ1 M₁ x) =
      baseChangeSemilinearSelfEquiv g σ hσg (baseChange_along f₁ M₁)
        ((baseChange_assoc f₁ g M₁).symm x) := by
    have h1 := baseChangeSemilinearSelfEquiv_baseChange_assoc f₁ g σ hσg M₁
      ((baseChange_assoc f₁ g M₁).symm x)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact (LinearEquiv.symm_apply_eq _).mpr h1
  rw [hA, baseChangeSemilinearSelfEquiv_baseChange_comm g σ hσg φ,
    ← baseChangeSemilinearSelfEquiv_baseChange_assoc f₂ g σ hσg M₂]

/-- Naturality of the descent face map `pullbackMap_12` with respect to a
semilinear automorphism fixing the relevant face maps. -/
lemma pullbackMap_12_frob {C : CosimplicialRing}
    (σ σinv : C.R₃ →+* C.R₃) [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hπ12 : σ.comp C.π₁₂ = C.π₁₂) (hπ12i : σinv.comp C.π₁₂ = C.π₁₂)
    (hρ1 : σ.comp C.ρ₁ = C.ρ₁) (hρ1i : σinv.comp C.ρ₁ = C.ρ₁)
    (hρ2 : σ.comp C.ρ₂ = C.ρ₂) (hρ2i : σinv.comp C.ρ₂ = C.ρ₂)
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M)
    (w : ρ₁s C M) :
    pullbackMap_12 C M φ (baseChangeSemilinearSelf C.ρ₁ σ σinv hρ1 hρ1i M w) =
      baseChangeSemilinearSelf C.ρ₂ σ σinv hρ2 hρ2i M (pullbackMap_12 C M φ w) :=
  pullbackMap_baseChangeSemilinearSelf C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm σ σinv hπ12 hπ12i hρ1 hρ1i hρ2 hρ2i M M φ w

/-- The `RingEquiv`-bundled form of `pullbackMap_12_frob`. -/
lemma pullbackMap_12_frobEquiv {C : CosimplicialRing}
    (σ : C.R₃ ≃+* C.R₃)
    (hπ12 : RingEquivFixes σ C.π₁₂) (hρ1 : RingEquivFixes σ C.ρ₁)
    (hρ2 : RingEquivFixes σ C.ρ₂)
    (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M)
    (w : ρ₁s C M) :
    pullbackMap_12 C M φ (baseChangeSemilinearSelfEquiv C.ρ₁ σ hρ1 M w) =
      baseChangeSemilinearSelfEquiv C.ρ₂ σ hρ2 M (pullbackMap_12 C M φ w) :=
  pullbackMap_baseChangeSemilinearSelfEquiv C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm σ hπ12 hρ1 hρ2 M M φ w

/-- The generic conjugation argument showing that the semilinear self-maps on
`ρ₃s C M.M` constructed through `pullbackMap_13` and `pullbackMap_23` agree. -/
lemma FM3_13_eq_FM3_23_generic {C : CosimplicialRing}
    (σ σinv : C.R₃ →+* C.R₃) [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hπ12 : σ.comp C.π₁₂ = C.π₁₂) (hπ12i : σinv.comp C.π₁₂ = C.π₁₂)
    (hρ1 : σ.comp C.ρ₁ = C.ρ₁) (hρ1i : σinv.comp C.ρ₁ = C.ρ₁)
    (hρ2 : σ.comp C.ρ₂ = C.ρ₂) (hρ2i : σinv.comp C.ρ₂ = C.ρ₂)
    (M : DescentDatum C) (y : ρ₃s C M.M) :
    pullbackMap_13 C M.M M.φ
      (baseChangeSemilinearSelf C.ρ₁ σ σinv hρ1 hρ1i M.M
        ((pullbackMap_13 C M.M M.φ).symm y)) =
    pullbackMap_23 C M.M M.φ
      (baseChangeSemilinearSelf C.ρ₂ σ σinv hρ2 hρ2i M.M
        ((pullbackMap_23 C M.M M.φ).symm y)) := by
  rw [← M.cocycle_symm y]
  have hcoc := congrFun M.cocycle
    (baseChangeSemilinearSelf C.ρ₁ σ σinv hρ1 hρ1i M.M
      ((pullbackMap_12 C M.M M.φ).symm ((pullbackMap_23 C M.M M.φ).symm y)))
  simp only [Function.comp_apply, LinearEquiv.coe_coe] at hcoc
  rw [← hcoc, pullbackMap_12_frob σ σinv hπ12 hπ12i hρ1 hρ1i hρ2 hρ2i M.M M.φ,
      (pullbackMap_12 C M.M M.φ).apply_symm_apply]

/-- The `RingEquiv`-bundled form of `FM3_13_eq_FM3_23_generic`. -/
lemma FM3_13_eq_FM3_23_genericEquiv {C : CosimplicialRing}
    (σ : C.R₃ ≃+* C.R₃)
    (hπ12 : RingEquivFixes σ C.π₁₂) (hρ1 : RingEquivFixes σ C.ρ₁)
    (hρ2 : RingEquivFixes σ C.ρ₂)
    (M : DescentDatum C) (y : ρ₃s C M.M) :
    pullbackMap_13 C M.M M.φ
      (baseChangeSemilinearSelfEquiv C.ρ₁ σ hρ1 M.M
        ((pullbackMap_13 C M.M M.φ).symm y)) =
    pullbackMap_23 C M.M M.φ
      (baseChangeSemilinearSelfEquiv C.ρ₂ σ hρ2 M.M
        ((pullbackMap_23 C M.M M.φ).symm y)) := by
  rw [← M.cocycle_symm y]
  have hcoc := congrFun M.cocycle
    (baseChangeSemilinearSelfEquiv C.ρ₁ σ hρ1 M.M
      ((pullbackMap_12 C M.M M.φ).symm ((pullbackMap_23 C M.M M.φ).symm y)))
  simp only [Function.comp_apply, LinearEquiv.coe_coe] at hcoc
  rw [← hcoc, pullbackMap_12_frobEquiv σ hπ12 hρ1 hρ2 M.M M.φ,
      (pullbackMap_12 C M.M M.φ).apply_symm_apply]

end Novikov.Descent.Abstract

namespace Novikov.Descent

open Novikov.Miscellany Novikov.Descent.Abstract

private noncomputable instance ringEquivRingHomInvPair
    {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

private noncomputable instance ringEquivRingHomInvPairSymm
    {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-! ### Natural scalar extension -/

variable {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]

/-- Scalar extension `baseChange_along f M → baseChange_along h M`
along `g` (where `h = g.comp f`), sending `s ⊗ m ↦ g s ⊗ m`. The middle map is
`g` viewed as an `R₁`-linear map (`R₂` an `R₁`-module via `f`, `R₃` via
`g.comp f`). -/
noncomputable def natExt (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h : R₁ →+* R₃} (hh : g.comp f = h)
    (M : Type*) [AddCommGroup M] [Module R₁ M] :
    baseChange_along f M →ₗ[R₁] baseChange_along h M := by
  subst hh
  letI : Algebra R₁ R₂ := f.toAlgebra
  letI : Algebra R₁ R₃ := (g.comp f).toAlgebra
  -- `g` is automatically an `R₁`-algebra hom (`commutes'` is `rfl` here), so its
  -- underlying `R₁`-linear map is `AlgHom.toLinearMap`.
  exact LinearMap.rTensor M
    (({ g with commutes' := fun _ => rfl } : R₂ →ₐ[R₁] R₃).toLinearMap)

@[simp]
lemma natExt_tmul (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h : R₁ →+* R₃} (hh : g.comp f = h)
    (M : Type*) [AddCommGroup M] [Module R₁ M] (s : R₂) (m : M) :
    natExt f g hh M (letI : Algebra R₁ R₂ := f.toAlgebra; s ⊗ₜ[R₁] m) =
      (letI : Algebra R₁ R₃ := h.toAlgebra; g s ⊗ₜ[R₁] m) := by
  subst hh
  rfl

/-- The scalar-extension map `natExt f g hh` agrees, as a function, with
`G.rTensor M` for any `R₁`-linear map `G : R₂ → R₃` equal to `g` pointwise
(with the module structures induced by `f` and `h`). -/
lemma natExt_eq_rTensor (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h : R₁ →+* R₃} (hh : g.comp f = h)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (G : letI : Algebra R₁ R₂ := f.toAlgebra
         letI : Algebra R₁ R₃ := h.toAlgebra
         R₂ →ₗ[R₁] R₃)
    (hG : ∀ s, G s = g s) (w : baseChange_along f M) :
    natExt f g hh M w =
      (letI : Algebra R₁ R₂ := f.toAlgebra
       letI : Algebra R₁ R₃ := h.toAlgebra
       G.rTensor M w) := by
  subst hh
  letI : Algebra R₁ R₂ := f.toAlgebra
  letI : Algebra R₁ R₃ := (g.comp f).toAlgebra
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => rw [natExt_tmul, LinearMap.rTensor_tmul, hG]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `natExt` intertwines the semilinear self-maps `τ` (at `R₂`) and `σ` (at
`R₃`) when `g` intertwines them, i.e. `σ.comp g = g.comp τ`. -/
lemma natExt_baseChangeSemilinearSelf
    (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    (τ τinv : R₂ →+* R₂) (σ σinv : R₃ →+* R₃)
    [RingHomInvPair τ τinv] [RingHomInvPair τinv τ]
    [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    {h : R₁ →+* R₃} (hh : g.comp f = h)
    (hτ : τ.comp f = f) (hτinv : τinv.comp f = f)
    (hσ : σ.comp h = h) (hσinv : σinv.comp h = h)
    (hcompat : σ.comp g = g.comp τ)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (w : baseChange_along f M) :
    natExt f g hh M (baseChangeSemilinearSelf f τ τinv hτ hτinv M w) =
      baseChangeSemilinearSelf h σ σinv hσ hσinv M (natExt f g hh M w) := by
  subst hh
  letI : Algebra R₁ R₂ := f.toAlgebra
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
      rw [baseChangeSemilinearSelf_tmul, natExt_tmul, natExt_tmul,
          baseChangeSemilinearSelf_tmul]
      congr 1
      exact (congrFun (congrArg DFunLike.coe hcompat) s).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The `RingEquiv`-bundled form of `natExt_baseChangeSemilinearSelf`. -/
lemma natExt_baseChangeSemilinearSelfEquiv
    (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    (τ : R₂ ≃+* R₂) (σ : R₃ ≃+* R₃)
    {h : R₁ →+* R₃} (hh : g.comp f = h)
    (hτ : RingEquivFixes τ f) (hσ : RingEquivFixes σ h)
    (hcompat : RingEquivIntertwines τ σ g)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (w : baseChange_along f M) :
    natExt f g hh M (baseChangeSemilinearSelfEquiv f τ hτ M w) =
      baseChangeSemilinearSelfEquiv h σ hσ M (natExt f g hh M w) := by
  subst hh
  letI : Algebra R₁ R₂ := f.toAlgebra
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
      rw [baseChangeSemilinearSelfEquiv_tmul, natExt_tmul, natExt_tmul,
          baseChangeSemilinearSelfEquiv_tmul]
      congr 1
      exact (congrFun (congrArg DFunLike.coe hcompat.comp_eq) s).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `natExt` is `baseChange_assoc` applied to the unit `w ↦ 1 ⊗ w`. -/
lemma natExt_eq_assoc (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (w : baseChange_along f M) :
    natExt f g rfl M w =
      (letI : Algebra R₁ R₂ := f.toAlgebra
       letI : Algebra R₂ R₃ := g.toAlgebra
       baseChange_assoc f g M (1 ⊗ₜ[R₂] w)) := by
  letI : Algebra R₁ R₂ := f.toAlgebra
  letI : Algebra R₂ R₃ := g.toAlgebra
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
      rw [natExt_tmul, baseChange_assoc_tmul]
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
  | add x y hx hy =>
      rw [map_add, hx, hy, TensorProduct.tmul_add, map_add]

/-- Naturality of `pullbackMap` with respect to `natExt`: pulling back `φ` along
`g` intertwines the scalar extensions `natExt f₁ g` and `natExt f₂ g`. -/
lemma pullbackMap_natExt
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (φ : baseChange_along f₁ M ≃ₗ[R₂] baseChange_along f₂ M)
    (w : baseChange_along f₁ M) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M M φ (natExt f₁ g hh₁ M w) =
      natExt f₂ g hh₂ M (φ w) := by
  subst hh₁ hh₂
  rw [natExt_eq_assoc f₁ g M, natExt_eq_assoc f₂ g M]
  simp only [pullbackMap, LinearEquiv.trans_apply,
             LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul]

/-- Generic compatibility of a face scalar-extension `natExt π₂ g` with the
conjugated semilinear self-maps. `τ` acts on `R₂`, `σ` acts on `R₃`, and `g`
intertwines them. -/
lemma natExt_FM_generic {C : CosimplicialRing}
    (M : DescentDatum C)
    (g : C.R₂ →+* C.R₃)
    {ρa : C.R₁ →+* C.R₃} (hgπ₁ : g.comp C.π₁ = ρa) (hgπ₂ : g.comp C.π₂ = C.ρ₃)
    (τ τinv : C.R₂ →+* C.R₂) (σ σinv : C.R₃ →+* C.R₃)
    [RingHomInvPair τ τinv] [RingHomInvPair τinv τ]
    [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hτπ₁ : τ.comp C.π₁ = C.π₁) (hτπ₁inv : τinv.comp C.π₁ = C.π₁)
    (hσρa : σ.comp ρa = ρa) (hσρainv : σinv.comp ρa = ρa)
    (hcompat : σ.comp g = g.comp τ)
    (x : π₂s C M.M) :
    natExt C.π₂ g hgπ₂ M.M
        (((M.φ.symm.trans
            (baseChangeSemilinearSelf C.π₁ τ τinv hτπ₁ hτπ₁inv M.M)).trans M.φ) x) =
      pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ
        (baseChangeSemilinearSelf ρa σ σinv hσρa hσρainv M.M
          ((pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ).symm
            (natExt C.π₂ g hgπ₂ M.M x))) := by
  have hkey : natExt C.π₁ g hgπ₁ M.M (M.φ.symm x) =
      (pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ).symm
        (natExt C.π₂ g hgπ₂ M.M x) := by
    apply (pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ).injective
    rw [pullbackMap_natExt]
    simp only [LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      ← pullbackMap_natExt C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.φ,
      natExt_baseChangeSemilinearSelf C.π₁ g τ τinv σ σinv hgπ₁ hτπ₁ hτπ₁inv
        hσρa hσρainv hcompat M.M,
      hkey]

/-- The `RingEquiv`-bundled form of `natExt_FM_generic`. -/
lemma natExt_FM_genericEquiv {C : CosimplicialRing}
    (M : DescentDatum C)
    (g : C.R₂ →+* C.R₃)
    {ρa : C.R₁ →+* C.R₃} (hgπ₁ : g.comp C.π₁ = ρa) (hgπ₂ : g.comp C.π₂ = C.ρ₃)
    (τ : C.R₂ ≃+* C.R₂) (σ : C.R₃ ≃+* C.R₃)
    (hτπ₁ : RingEquivFixes τ C.π₁) (hσρa : RingEquivFixes σ ρa)
    (hcompat : RingEquivIntertwines τ σ g)
    (x : π₂s C M.M) :
    natExt C.π₂ g hgπ₂ M.M
        (((M.φ.symm.trans
            (baseChangeSemilinearSelfEquiv C.π₁ τ hτπ₁ M.M)).trans M.φ) x) =
      pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ
        (baseChangeSemilinearSelfEquiv ρa σ hσρa M.M
          ((pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ).symm
            (natExt C.π₂ g hgπ₂ M.M x))) := by
  have hkey : natExt C.π₁ g hgπ₁ M.M (M.φ.symm x) =
      (pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ).symm
        (natExt C.π₂ g hgπ₂ M.M x) := by
    apply (pullbackMap C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.M M.φ).injective
    rw [pullbackMap_natExt]
    simp only [LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      ← pullbackMap_natExt C.π₁ C.π₂ g hgπ₁ hgπ₂ M.M M.φ,
      natExt_baseChangeSemilinearSelfEquiv C.π₁ g τ σ hgπ₁ hτπ₁ hσρa hcompat M.M,
      hkey]

/-- The `π₁₃`-face specialization of `natExt_FM_generic`, with the
`pullbackMap_13` wrapper folded into its statement. -/
lemma natExt_FM13 {C : CosimplicialRing} (M : DescentDatum C)
    (τ τinv : C.R₂ →+* C.R₂) (σ σinv : C.R₃ →+* C.R₃)
    [RingHomInvPair τ τinv] [RingHomInvPair τinv τ]
    [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hτπ₁ : τ.comp C.π₁ = C.π₁) (hτπ₁inv : τinv.comp C.π₁ = C.π₁)
    (hσρ₁ : σ.comp C.ρ₁ = C.ρ₁) (hσρ₁inv : σinv.comp C.ρ₁ = C.ρ₁)
    (hcompat : σ.comp C.π₁₃ = C.π₁₃.comp τ)
    (x : π₂s C M.M) :
    (natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M)
        (((M.φ.symm.trans
            (baseChangeSemilinearSelf C.π₁ τ τinv hτπ₁ hτπ₁inv M.M)).trans M.φ) x) =
      pullbackMap_13 C M.M M.φ
        ((baseChangeSemilinearSelf C.ρ₁ σ σinv hσρ₁ hσρ₁inv M.M)
          ((pullbackMap_13 C M.M M.φ).symm
            ((natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M) x))) :=
  natExt_FM_generic M C.π₁₃ C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
    τ τinv σ σinv hτπ₁ hτπ₁inv hσρ₁ hσρ₁inv hcompat x

/-- The `RingEquiv`-bundled form of `natExt_FM13`. -/
lemma natExt_FM13Equiv {C : CosimplicialRing} (M : DescentDatum C)
    (τ : C.R₂ ≃+* C.R₂) (σ : C.R₃ ≃+* C.R₃)
    (hτπ₁ : RingEquivFixes τ C.π₁) (hσρ₁ : RingEquivFixes σ C.ρ₁)
    (hcompat : RingEquivIntertwines τ σ C.π₁₃)
    (x : π₂s C M.M) :
    (natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M)
        (((M.φ.symm.trans
            (baseChangeSemilinearSelfEquiv C.π₁ τ hτπ₁ M.M)).trans M.φ) x) =
      pullbackMap_13 C M.M M.φ
        ((baseChangeSemilinearSelfEquiv C.ρ₁ σ hσρ₁ M.M)
          ((pullbackMap_13 C M.M M.φ).symm
            ((natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M) x))) :=
  natExt_FM_genericEquiv M C.π₁₃ C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
    τ σ hτπ₁ hσρ₁ hcompat x

/-- The `π₂₃`-face specialization of `natExt_FM_generic`, with the
`pullbackMap_23` wrapper folded into its statement. -/
lemma natExt_FM23 {C : CosimplicialRing} (M : DescentDatum C)
    (τ τinv : C.R₂ →+* C.R₂) (σ σinv : C.R₃ →+* C.R₃)
    [RingHomInvPair τ τinv] [RingHomInvPair τinv τ]
    [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hτπ₁ : τ.comp C.π₁ = C.π₁) (hτπ₁inv : τinv.comp C.π₁ = C.π₁)
    (hσρ₂ : σ.comp C.ρ₂ = C.ρ₂) (hσρ₂inv : σinv.comp C.ρ₂ = C.ρ₂)
    (hcompat : σ.comp C.π₂₃ = C.π₂₃.comp τ)
    (x : π₂s C M.M) :
    (natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M)
        (((M.φ.symm.trans
            (baseChangeSemilinearSelf C.π₁ τ τinv hτπ₁ hτπ₁inv M.M)).trans M.φ) x) =
      pullbackMap_23 C M.M M.φ
        ((baseChangeSemilinearSelf C.ρ₂ σ σinv hσρ₂ hσρ₂inv M.M)
          ((pullbackMap_23 C M.M M.φ).symm
            ((natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M) x))) :=
  natExt_FM_generic M C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm
    τ τinv σ σinv hτπ₁ hτπ₁inv hσρ₂ hσρ₂inv hcompat x

/-- The `RingEquiv`-bundled form of `natExt_FM23`. -/
lemma natExt_FM23Equiv {C : CosimplicialRing} (M : DescentDatum C)
    (τ : C.R₂ ≃+* C.R₂) (σ : C.R₃ ≃+* C.R₃)
    (hτπ₁ : RingEquivFixes τ C.π₁) (hσρ₂ : RingEquivFixes σ C.ρ₂)
    (hcompat : RingEquivIntertwines τ σ C.π₂₃)
    (x : π₂s C M.M) :
    (natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M)
        (((M.φ.symm.trans
            (baseChangeSemilinearSelfEquiv C.π₁ τ hτπ₁ M.M)).trans M.φ) x) =
      pullbackMap_23 C M.M M.φ
        ((baseChangeSemilinearSelfEquiv C.ρ₂ σ hσρ₂ M.M)
          ((pullbackMap_23 C M.M M.φ).symm
            ((natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M) x))) :=
  natExt_FM_genericEquiv M C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm
    τ σ hτπ₁ hσρ₂ hcompat x

end Novikov.Descent
