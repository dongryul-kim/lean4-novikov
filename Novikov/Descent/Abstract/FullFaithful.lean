module

public import Novikov.Descent.Abstract.Constant
public import Novikov.Miscellany.ModuleEqualizer
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of constant descent

This file proves an abstract full-faithfulness criterion for constant descent.
When the coefficient ring is the equalizer of the first two face maps, every
morphism between constant descent data descends uniquely to the coefficient
level.

## Main declarations

* `equalizerMap`: the canonical map from the coefficient ring to the face-map
  equalizer.
* `constantDescentDatumFunctorFullyFaithful`: full faithfulness of constant
  descent under the equalizer hypothesis.
-/

@[expose] public section

open TensorProduct CategoryTheory
open Novikov.Miscellany

namespace Novikov.Descent.Abstract

variable (E : ExtendedCosimplicialRing)

/-- The natural map from `R₀` to the equalizer of `π₁` and `π₂`. -/
def equalizerMap (E : ExtendedCosimplicialRing) : E.R₀ → E.π₁.eqLocus E.π₂ :=
  fun a => ⟨E.π₀ a, by
    rw [RingHom.mem_eqLocus]
    exact congr_fun (congr_arg DFunLike.coe E.π₁_π₀_eq_π₂_π₀) a⟩

/-- The canonical ring homomorphism from the coefficient ring to the face-map
equalizer. -/
def equalizerRingHom (E : ExtendedCosimplicialRing) :
    E.R₀ →+* ↥(E.π₁.eqLocus E.π₂) where
  toFun := equalizerMap E
  map_one' := Subtype.ext (map_one E.π₀)
  map_mul' a b := Subtype.ext (map_mul E.π₀ a b)
  map_zero' := Subtype.ext (map_zero E.π₀)
  map_add' a b := Subtype.ext (map_add E.π₀ a b)

/-- The bundled equalizer homomorphism is computed by the augmentation. -/
@[simp]
lemma equalizerRingHom_apply (E : ExtendedCosimplicialRing) (a : E.R₀) :
    (equalizerRingHom E a : E.R₁) = E.π₀ a :=
  rfl

/-- `equalizerMap` is the underlying function of the bundled equalizer
homomorphism. -/
lemma equalizerMap_eq_equalizerRingHom (E : ExtendedCosimplicialRing) :
    ⇑(equalizerRingHom E) = equalizerMap E :=
  rfl

/-- When the canonical map is bijective, the coefficient ring is isomorphic to
the face-map equalizer. -/
noncomputable def equalizerRingEquiv (E : ExtendedCosimplicialRing)
    (hEq : Function.Bijective (equalizerMap E)) :
    E.R₀ ≃+* ↥(E.π₁.eqLocus E.π₂) :=
  RingEquiv.ofBijective (equalizerRingHom E) hEq

/-- The equalizer ring equivalence is computed by the augmentation. -/
@[simp]
lemma equalizerRingEquiv_apply (E : ExtendedCosimplicialRing)
    (hEq : Function.Bijective (equalizerMap E)) (a : E.R₀) :
    (equalizerRingEquiv E hEq a : E.R₁) = E.π₀ a :=
  rfl

/-- A face map `π : R₁ → R₂` as an `R₀`-linear map, where `R₂` carries the
`R₀`-action through the canonical middle composite `π₁ ∘ π₀`.  This requires
`π ∘ π₀ = π₁ ∘ π₀`, which holds for both `π₁` (by `rfl`) and `π₂` (by
`π₁_π₀_eq_π₂_π₀`). -/
private noncomputable def faceLinear (π : E.R₁ →+* E.R₂)
    (hπ : π.comp E.π₀ = E.π₁.comp E.π₀) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    E.R₁ →ₗ[E.R₀] E.R₂ := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  exact
  { toFun := π
    map_add' := π.map_add
    map_smul' := by
      intro a r
      change π (E.π₀ a * r) = (E.π₁.comp E.π₀) a * π r
      rw [map_mul, ← congr_fun (congr_arg DFunLike.coe hπ) a]
      rfl }

/-- The difference of the two face maps as an `E.R₀`-linear map. -/
private noncomputable def faceSub (E : ExtendedCosimplicialRing) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    E.R₁ →ₗ[E.R₀] E.R₂ :=
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  faceLinear E E.π₁ rfl - faceLinear E E.π₂ E.π₁_π₀_eq_π₂_π₀.symm

private lemma faceSub_apply (E : ExtendedCosimplicialRing) (x : E.R₁) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    faceSub E x = E.π₁ x - E.π₂ x := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  rfl

/-- Exactness of the augmentation followed by the face difference, from the
equalizer bijectivity hypothesis. -/
private lemma faceSub_exact (E : ExtendedCosimplicialRing)
    (hEq : Function.Bijective (equalizerMap E)) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    Function.Exact (Algebra.linearMap E.R₀ E.R₁) (faceSub E) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  intro x
  rw [faceSub_apply E x, sub_eq_zero]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hEq.2 ⟨x, by rw [RingHom.mem_eqLocus]; exact h⟩
    exact ⟨a, congr_arg Subtype.val ha⟩
  · rintro ⟨a, rfl⟩
    exact congr_fun (congr_arg DFunLike.coe E.π₁_π₀_eq_π₂_π₀) a

private lemma equalizer_of_φ_fixed
    (hEq : Function.Bijective (equalizerMap E))
    (P : Type*) [AddCommGroup P] [Module E.R₀ P]
    [Module.Finite E.R₀ P] [Module.Projective E.R₀ P] :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    ∀ x : E.R₁ ⊗[E.R₀] P,
      (constantDescentDatum E P).φ
          (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
           (1 : E.R₂) ⊗ₜ[E.R₁] x) =
        (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] x) →
      ∃ p : P, x = (1 : E.R₁) ⊗ₜ[E.R₀] p := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  intro x hφ
  -- Deduce face₁ ⊗ id = face₂ ⊗ id from hφ
  let e₁ : (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
      E.R₂ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P)) ≃ₗ[E.R₂] E.R₂ ⊗[E.R₀] P :=
    baseChangeAssocOfEq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) P
  let e₂ : (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
      E.R₂ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P)) ≃ₗ[E.R₂] E.R₂ ⊗[E.R₀] P :=
    baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm P
  let σ₁ := faceLinear E E.π₁ rfl
  let σ₂ := faceLinear E E.π₂ E.π₁_π₀_eq_π₂_π₀.symm
  have h₁ (w : E.R₁ ⊗[E.R₀] P) :
      e₁ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
        (1 : E.R₂) ⊗ₜ[E.R₁] w) = TensorProduct.map σ₁ LinearMap.id w := by
    induction w using TensorProduct.inductionOn with
    | tmul r p => rw [TensorProduct.map_tmul]; simp [e₁, σ₁, faceLinear, Algebra.smul_def]; rfl
    | add x y hx hy =>
      let : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
      rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
  have h₂ (w : E.R₁ ⊗[E.R₀] P) :
      e₂ (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
        (1 : E.R₂) ⊗ₜ[E.R₁] w) = TensorProduct.map σ₂ LinearMap.id w := by
    induction w using TensorProduct.inductionOn with
    | tmul r p => rw [TensorProduct.map_tmul]; simp [e₂, σ₂, faceLinear, Algebra.smul_def]; rfl
    | add x y hx hy =>
      let : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
      rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
  have hh := congr_arg e₂.toLinearMap hφ
  change e₂ ((e₁.trans e₂.symm) (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
      (1 : E.R₂) ⊗ₜ[E.R₁] x)) =
    e₂ (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
      (1 : E.R₂) ⊗ₜ[E.R₁] x) at hh
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hh
  have h_eq : TensorProduct.map σ₁ LinearMap.id x = TensorProduct.map σ₂ LinearMap.id x :=
    calc
      TensorProduct.map σ₁ LinearMap.id x = e₁ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
        (1 : E.R₂) ⊗ₜ[E.R₁] x) := (h₁ x).symm
      _ = e₂ (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
        (1 : E.R₂) ⊗ₜ[E.R₁] x) := hh
      _ = TensorProduct.map σ₂ LinearMap.id x := h₂ x
  -- Now h_eq : σ₁ ⊗ id = σ₂ ⊗ id, so `x` is killed by the face difference and
  -- the generic flat-equalizer theorem applies.
  have hzero : (faceSub E).rTensor P x = 0 := by
    rw [faceSub, LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h_eq
  exact module_equalizer_oneTmul_of_exact (faceSub E) (faceSub_exact E hEq) P x hzero

private lemma homBaseChange_symm_fixed_raw
    (M N : Type u) [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M]
    [Module.Projective E.R₀ M] [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N]
    [Module.Projective E.R₀ N]
    (F : constantDescentDatum E M ⟶ constantDescentDatum E N) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let x := (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm F.toLinearMap
    (constantDescentDatum E (M →ₗ[E.R₀] N)).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
         (1 : E.R₂) ⊗ₜ[E.R₁] x) =
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
       (1 : E.R₂) ⊗ₜ[E.R₁] x) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let H := homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁
  let x := H.symm F.toLinearMap
  let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M
  let Ndd : DescentDatum E.toCosimplicialRing := constantDescentDatum E N
  have hFfixed := (DescentDatum.hom_iff_eq_φ (C := E.toCosimplicialRing)
    (M := Mdd) (N := Ndd) (f := F.toLinearMap)).mp F.commute_φ
  have hcomm := constantDescentDatum_internalHom_inv_commute_φ (E := E) M N
  have happ := LinearMap.congr_fun hcomm
    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
     (1 : E.R₂) ⊗ₜ[E.R₁] F.toLinearMap)
  simp only [LinearMap.comp_apply] at happ
  change ((constantDescentDatum E M).internalHom (constantDescentDatum E N)).φ
    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
     (1 : E.R₂) ⊗ₜ[E.R₁] F.toLinearMap) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
     (1 : E.R₂) ⊗ₜ[E.R₁] F.toLinearMap) at hFfixed
  change (constantDescentDatum E (M →ₗ[E.R₀] N)).φ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
       (LinearMap.baseChange E.R₂
         (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap)
          ((1 : E.R₂) ⊗ₜ[E.R₁] F.toLinearMap)) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
     (LinearMap.baseChange E.R₂
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap)
      (((constantDescentDatum E M).internalHom (constantDescentDatum E N)).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
         (1 : E.R₂) ⊗ₜ[E.R₁] F.toLinearMap))) at happ
  rw [hFfixed] at happ
  have hbase (π : E.R₁ →+* E.R₂) :
      (letI : Algebra E.R₁ E.R₂ := π.toAlgebra
       (LinearMap.baseChange E.R₂
          (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap)
          ((1 : E.R₂) ⊗ₜ[E.R₁] F.toLinearMap)) =
        (letI : Algebra E.R₁ E.R₂ := π.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁]
          (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm F.toLinearMap) := by
    let : Algebra E.R₁ E.R₂ := π.toAlgebra
    erw [LinearMap.baseChange_tmul]
    rfl
  rw [hbase E.π₁] at happ
  let : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  erw [LinearMap.baseChange_tmul] at happ
  exact happ

/-- If `R₀` is the equalizer of the two face maps `R₁ → R₂`, then the constant
 descent datum functor is fully faithful. -/
@[no_expose]
noncomputable def constantDescentDatumFunctorFullyFaithful
    (hEq : Function.Bijective (equalizerMap E)) :
    (constantDescentDatumFunctor E).FullyFaithful := by
  let Ftor := constantDescentDatumFunctor E
  have hπ₀ : Function.Injective E.π₀ := by
    intro a b h
    apply hEq.1
    exact Subtype.ext h
  have hFull : Ftor.Full := by
    constructor
    intro M N F
    let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let H := homBaseChangeEquiv (R := E.R₀) (M := M.M) (N := N.M) E.R₁
    let x := H.symm F.toLinearMap
    have hx_fixed : (constantDescentDatum E (M.M →ₗ[E.R₀] N.M)).φ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] x) =
        (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
         (1 : E.R₂) ⊗ₜ[E.R₁] x) := by
      exact homBaseChange_symm_fixed_raw E M.M N.M F
    let ex := equalizer_of_φ_fixed E hEq (M.M →ₗ[E.R₀] N.M) x hx_fixed
    refine ⟨Classical.choose ex, ?_⟩
    apply DescentDatum.hom_ext
    change LinearMap.baseChange E.R₁ (Classical.choose ex) = F.toLinearMap
    have hchoose := Classical.choose_spec ex
    have hH := congr_arg H hchoose
    dsimp [x] at hH
    erw [H.apply_symm_apply] at hH
    simp [H, homBaseChangeEquiv_tmul] at hH
    exact hH.symm
  have hFaithful : Ftor.Faithful := by
    constructor
    intro M N f g hfg
    let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let f₀ : M.M →ₗ[E.R₀] N.M := f
    let g₀ : M.M →ₗ[E.R₀] N.M := g
    have hlin : LinearMap.baseChange E.R₁ f₀ = LinearMap.baseChange E.R₁ g₀ := by
      have hmaps := congr_arg DescentDatum.Hom.toLinearMap hfg
      change LinearMap.baseChange E.R₁ f₀ = LinearMap.baseChange E.R₁ g₀ at hmaps
      exact hmaps
    have : FaithfulSMul E.R₀ E.R₁ :=
      (faithfulSMul_iff_algebraMap_injective E.R₀ E.R₁).mpr hπ₀
    have : Module.Flat E.R₀ N.M := Module.Flat.of_projective
    exact LinearMap.baseChangeHom_injective E.R₀ E.R₁ (M := M.M) (N := N.M) hlin
  letI : Ftor.Full := hFull
  letI : Ftor.Faithful := hFaithful
  exact Functor.FullyFaithful.ofFullyFaithful Ftor

end Novikov.Descent.Abstract
