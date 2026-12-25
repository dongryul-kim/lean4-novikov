module

public import Novikov.Descent.Abstract.Constant
public import Novikov.Descent.Abstract.Constant.Basic -- shake: keep (fixed sections over R₀)
public import Novikov.Descent.Abstract.Descent -- shake: keep (fixed elements)
public import Novikov.Descent.Abstract.Descent.Category -- shake: keep (fixed sections of isos)
public import Novikov.Descent.Abstract.Descent.InternalHom -- shake: keep (fixed sections of Hom)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension generators)
public import Novikov.LinearAlgebra.ModuleEqualizer
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (injectivity of the unit)
public import Mathlib.Algebra.Module.Submodule.Equiv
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
* `constantDescentDatumFixedSectionsEquiv`: a module is recovered as the fixed sections of
  its constant descent datum.
* `constantDescentDatumFunctorFullyFaithful`: full faithfulness of constant
  descent under the equalizer hypothesis.
-/

@[expose] public section

open TensorProduct CategoryTheory
open Novikov.LinearAlgebra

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

/-- A face map as a linear map over the augmentation ring. -/
private noncomputable def faceLinear (π : E.R₁ →+* E.R₂)
    (hπ : π.comp E.π₀ = E.π₁.comp E.π₀) :
    letI := E.π₀.toAlgebra
    letI := (E.π₁.comp E.π₀).toAlgebra
    E.R₁ →ₗ[E.R₀] E.R₂ :=
  letI := E.π₀.toAlgebra
  letI := (E.π₁.comp E.π₀).toAlgebra
  ({ π with commutes' := RingHom.congr_fun hπ } : E.R₁ →ₐ[E.R₀] E.R₂).toLinearMap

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

/-- Reassociation identifies fixed sections of a constant datum with the kernel of
`(π₁ - π₂) ⊗ id`. -/
private lemma mem_fixedSections_iff_rTensor_eq_zero
    (P : Type*) [AddCommGroup P] [Module E.R₀ P] [Module.Finite E.R₀ P]
    [Module.Projective E.R₀ P] (x : baseChangeAlong E.π₀ P) :
    letI := E.π₀.toAlgebra
    letI := (E.π₁.comp E.π₀).toAlgebra
    x ∈ (constantDescentDatum E P).fixedSections ↔ (faceSub E).rTensor P x = 0 := by
  let := E.π₀.toAlgebra
  let := (E.π₁.comp E.π₀).toAlgebra
  have h (π : E.R₁ →+* E.R₂) (hπ : π.comp E.π₀ = E.π₁.comp E.π₀) :
      (faceLinear E π hπ).rTensor P x = baseChangeAssocOfEq E.π₀ π hπ P (baseChangeUnit π x) := by
    let := π.toAlgebra
    induction x using TensorProduct.inductionOn with
    | tmul r p =>
      rw [LinearMap.rTensor_tmul, baseChangeUnit_apply, baseChangeAssocOfEq_tmul,
        Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [faceSub, LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero, h, h,
    ← constantDescentDatum_baseChange_assoc_φ_apply E P]
  exact (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm P).injective.eq_iff.symm

variable (hEq : Function.Bijective (equalizerMap E))

/-- Under the equalizer hypothesis, `p ↦ 1 ⊗ p` identifies a finite projective module with
all fixed sections of its constant descent datum. -/
noncomputable def constantDescentDatumFixedSectionsEquiv
    (P : Type*) [AddCommGroup P] [Module E.R₀ P]
    [Module.Finite E.R₀ P] [Module.Projective E.R₀ P] :
    P ≃ₗ[E.R₀] (constantDescentDatum E P).fixedSectionsSubmodule E :=
  let f : P →ₗ[E.R₀] (constantDescentDatum E P).fixedSectionsSubmodule E :=
    { toFun p := ⟨baseChangeUnit E.π₀ p, constantDescentDatum_delta_unit E P p⟩
      map_add' p q := Subtype.ext (map_add (baseChangeUnit E.π₀) p q)
      map_smul' r p := Subtype.ext (map_smulₛₗ (baseChangeUnit E.π₀) r p) }
  LinearEquiv.ofBijective f (by
    let := E.π₀.toAlgebra
    constructor
    · have hπ₀ : Function.Injective E.π₀ := fun _ _ h => hEq.1 (Subtype.ext h)
      intro x y h
      exact one_tmul_injective_of_injective (R := E.R₀) (S := E.R₁) hπ₀ (congrArg Subtype.val h)
    · intro x
      let := (E.π₁.comp E.π₀).toAlgebra
      have hx := (mem_fixedSections_iff_rTensor_eq_zero E P x.val).mp x.property
      obtain ⟨p, hp⟩ :=
        module_equalizer_oneTmul_of_exact (faceSub E) (faceSub_exact E hEq) P x.val hx
      exact ⟨p, Subtype.ext hp.symm⟩)

@[simp]
lemma coe_constantDescentDatumFixedSectionsEquiv_apply
    (P : Type*) [AddCommGroup P] [Module E.R₀ P]
    [Module.Finite E.R₀ P] [Module.Projective E.R₀ P] (p : P) :
    (constantDescentDatumFixedSectionsEquiv E hEq P p).val = baseChangeUnit E.π₀ p := rfl

/-- Applying the fixed-section description to the module of linear maps gives the
correspondence between linear maps and morphisms of constant descent data. -/
noncomputable def constantDescentDatumHomEquiv (P Q : FiniteProjectiveModule E.R₀) :
    (P ⟶ Q) ≃+ (constantDescentDatum E P.M ⟶ constantDescentDatum E Q.M) :=
  (constantDescentDatumFixedSectionsEquiv E hEq (P.M →ₗ[E.R₀] Q.M)).toAddEquiv.trans
    ((DescentDatum.fixedSectionsCongr (constantDescentDatumInternalHom E P.M Q.M)).trans
      (DescentDatum.homAddEquivFixedSections _ _).symm)

@[simp]
lemma constantDescentDatumHomEquiv_apply {P Q : FiniteProjectiveModule E.R₀} (f : P ⟶ Q) :
    constantDescentDatumHomEquiv E hEq P Q f = (constantDescentDatumFunctor E).map f := by
  apply DescentDatum.hom_ext
  exact (constantDescentDatumInternalHom_hom_tmul E P.M Q.M 1 f).trans (one_smul _ _)

/-- If `R₀` is the equalizer of the two face maps `R₁ → R₂`, then the constant
descent functor is fully faithful. -/
noncomputable def constantDescentDatumFunctorFullyFaithful :
    (constantDescentDatumFunctor E).FullyFaithful where
  preimage {P Q} := (constantDescentDatumHomEquiv E hEq P Q).symm
  map_preimage {P Q} f := by
    rw [← constantDescentDatumHomEquiv_apply E hEq]
    exact (constantDescentDatumHomEquiv E hEq P Q).apply_symm_apply f
  preimage_map {P Q} f := by
    rw [← constantDescentDatumHomEquiv_apply E hEq]
    exact (constantDescentDatumHomEquiv E hEq P Q).symm_apply_apply f

end Novikov.Descent.Abstract
