module

public import Novikov.Descent.Abstract.Category -- shake: keep (composition)
public import Novikov.Descent.Abstract.Constant
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension generators)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
public import Novikov.LinearAlgebra.BaseChange.Flat
public import Novikov.LinearAlgebra.Projective -- shake: keep (coefficient isomorphisms)
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of constant descent

This file proves an abstract full-faithfulness criterion for constant descent.
When the coefficient ring is the equalizer of the first two face maps, every
morphism between constant descent data descends uniquely to the coefficient
level.

## Main declarations

* `DescentDatum.homEquivFixedSections`: the universal property before imposing exactness.
* `equalizerRingHom`: the canonical map from the coefficient ring to the face-map
  equalizer.
* `DescentDatum.constantFixedSectionsEquiv`: a module is recovered as the fixed sections of
  its constant descent datum.
* `DescentDatum.constantFunctor.fullyFaithful`: full faithfulness of constant
  descent under the equalizer hypothesis.
* `DescentDatum.isConstant_iff_isIso_fixedSectionsEval`: detection by evaluation.
-/

@[expose] public section

open TensorProduct CategoryTheory
open Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

variable (E : ExtendedCosimplicialRing)

/-- The augmentation takes values in the equalizer of the two faces. -/
def equalizerRingHom (E : ExtendedCosimplicialRing) : E.R₀ →+* E.π₁.eqLocus E.π₂ :=
  E.π₀.codRestrict _ fun a => RingHom.congr_fun E.π₁_π₀_eq_π₂_π₀ a

/-- The bundled equalizer homomorphism is computed by the augmentation. -/
@[simp]
lemma equalizerRingHom_apply (E : ExtendedCosimplicialRing) (a : E.R₀) :
    (equalizerRingHom E a : E.R₁) = E.π₀ a :=
  rfl

/-- When the canonical map is bijective, the coefficient ring is isomorphic to
the face-map equalizer. -/
noncomputable def equalizerRingEquiv (E : ExtendedCosimplicialRing)
    (hEq : Function.Bijective (equalizerRingHom E)) :
    E.R₀ ≃+* ↥(E.π₁.eqLocus E.π₂) :=
  RingEquiv.ofBijective (equalizerRingHom E) hEq

/-- The equalizer ring equivalence is computed by the augmentation. -/
@[simp]
lemma equalizerRingEquiv_apply (E : ExtendedCosimplicialRing)
    (hEq : Function.Bijective (equalizerRingHom E)) (a : E.R₀) :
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
    (hEq : Function.Bijective (equalizerRingHom E)) :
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
    exact RingHom.congr_fun E.π₁_π₀_eq_π₂_π₀ a

/-- Reassociation identifies fixed sections of a constant datum with the kernel of
`(π₁ - π₂) ⊗ id`. -/
private lemma mem_fixedSections_iff_rTensor_eq_zero
    (P : Type*) [AddCommGroup P] [Module E.R₀ P] [Module.Finite E.R₀ P]
    [Module.Projective E.R₀ P] (x : baseChangeAlong E.π₀ P) :
    letI := E.π₀.toAlgebra
    letI := (E.π₁.comp E.π₀).toAlgebra
    x ∈ (DescentDatum.constant E P).fixedSections ↔ (faceSub E).rTensor P x = 0 := by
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
    ← DescentDatum.constant_baseChange_assoc_φ_apply E P]
  exact (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm P).injective.eq_iff.symm

namespace DescentDatum

universe u₀ u₁ u₂ u₃ v

section UniversalProperty

variable (E : ExtendedCosimplicialRing.{u₀, u₃, u₂, u₁})
  (P : FiniteProjectiveModule.{u₀, v} E.R₀) (M : DescentDatum.{max u₁ v} E.toCosimplicialRing)

/-- Extend a coefficient-linear family of fixed sections to a descent morphism. -/
noncomputable def homOfFixedSections (f : P.M →ₗ[E.R₀] M.fixedSectionsSubmodule E) :
    constant E P.M ⟶ M := by
  let u : P.M →ₛₗ[E.π₀] M.M :=
    { toFun := fun p => (f p).val
      map_add' := fun p q => congrArg Subtype.val (f.map_add p q)
      map_smul' := fun r p => congrArg Subtype.val (f.map_smul r p) }
  let g := baseChangeHomEquiv E.π₀ u
  refine ⟨g, ?_⟩
  refine baseChange_ext₂ E.π₀ E.π₁ (M := P.M) fun p => ?_
  change M.delta (g (baseChangeUnit E.π₀ p)) =
    baseChangeMap E.π₂ g ((constant E P.M).delta (baseChangeUnit E.π₀ p))
  rw [constant_delta_unit, baseChangeMap_unit]
  unfold g
  rw [baseChangeHomEquiv_apply_unit]
  exact (f p).property

@[simp]
lemma homOfFixedSections_unit (f : P.M →ₗ[E.R₀] M.fixedSectionsSubmodule E) (p : P.M) :
    homOfFixedSections E P M f (baseChangeUnit E.π₀ p) = (f p).val :=
  one_smul E.R₁ _

/-- Universal property of constant descent, without any equalizer hypothesis. -/
noncomputable def homEquivFixedSections :
    (constant E P.M ⟶ M) ≃+ (P.M →ₗ[E.R₀] M.fixedSectionsSubmodule E) where
  toFun g :=
    { toFun := fun p => ⟨g (baseChangeUnit E.π₀ p), g.map_fixed (constant_delta_unit E P.M p)⟩
      map_add' p q := Subtype.ext ((baseChangeHomEquiv E.π₀).symm g.toLinearMap |>.map_add p q)
      map_smul' r p :=
        Subtype.ext ((baseChangeHomEquiv E.π₀).symm g.toLinearMap |>.map_smulₛₗ r p) }
  invFun := homOfFixedSections E P M
  left_inv g := hom_ext _ _ ((baseChangeHomEquiv E.π₀).apply_symm_apply g.toLinearMap)
  right_inv f := LinearMap.ext fun p => Subtype.ext (homOfFixedSections_unit E P M f p)
  map_add' _ _ := rfl

@[simp]
lemma coe_homEquivFixedSections_apply (g : constant E P.M ⟶ M) (p : P.M) :
    (homEquivFixedSections E P M g p).val = g (baseChangeUnit E.π₀ p) := rfl

@[simp]
lemma homEquivFixedSections_symm_apply (f : P.M →ₗ[E.R₀] M.fixedSectionsSubmodule E) :
    (homEquivFixedSections E P M).symm f = homOfFixedSections E P M f := rfl

/-- Naturality in the coefficient module: precompose before or after restriction. -/
lemma homEquivFixedSections_naturality_left (Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (u : P ⟶ Q) (g : constant E Q.M ⟶ M) :
    homEquivFixedSections E P M ((constantFunctor E).map u ≫ g) =
      (homEquivFixedSections E Q M g).comp u :=
  LinearMap.ext fun p => Subtype.ext (congrArg g (baseChangeMap_unit E.π₀ u p))

/-- Naturality in the descent datum: postcompose on fixed sections. -/
lemma homEquivFixedSections_naturality_right {N : DescentDatum.{max u₁ v} E.toCosimplicialRing}
    (g : constant E P.M ⟶ M) (k : M ⟶ N) :
    homEquivFixedSections E P N (g ≫ k) =
      (k.mapFixedSectionsLinear E).comp (homEquivFixedSections E P M g) := rfl

variable [Module.Finite E.R₀ (M.fixedSectionsSubmodule E)]
  [Module.Projective E.R₀ (M.fixedSectionsSubmodule E)]

/-- Evaluation from the scalar extension of the fixed sections. -/
noncomputable def fixedSectionsEval : constant E (M.fixedSectionsSubmodule E) ⟶ M :=
  homOfFixedSections E ⟨M.fixedSectionsSubmodule E⟩ M LinearMap.id

@[simp]
lemma fixedSectionsEval_unit (x : M.fixedSectionsSubmodule E) :
    fixedSectionsEval E M (baseChangeUnit E.π₀ x) = x.val := one_smul E.R₁ _

end UniversalProperty

/-- Transport of fixed sections respects scalars from the augmentation ring. -/
noncomputable def fixedSectionsSubmoduleCongr {M N : DescentDatum E.toCosimplicialRing}
    (i : M ≅ N) : M.fixedSectionsSubmodule E ≃ₗ[E.R₀] N.fixedSectionsSubmodule E :=
  ((fixedSectionsModuleFunctor E).mapIso i).toLinearEquiv

/-- Faithfulness only needs injectivity of the augmentation, not the equalizer condition. -/
lemma constantFunctor.faithful (hi : Function.Injective E.π₀) : (constantFunctor E).Faithful where
  map_injective {P Q} _ _ he := by
    let := E.π₀.toAlgebra
    exact linearMap_eq_of_baseChange_eq_of_injective (S := E.R₁) (X := P.M) (Y := Q.M) hi
      (congrArg Hom.toLinearMap he)

variable (hEq : Function.Bijective (equalizerRingHom E))

/-- Under the equalizer hypothesis, `p ↦ 1 ⊗ p` identifies a finite projective module with
all fixed sections of its constant descent datum. -/
noncomputable def constantFixedSectionsEquiv
    (P : Type*) [AddCommGroup P] [Module E.R₀ P]
    [Module.Finite E.R₀ P] [Module.Projective E.R₀ P] :
    P ≃ₗ[E.R₀] (constant E P).fixedSectionsSubmodule E :=
  let f : P →ₗ[E.R₀] (constant E P).fixedSectionsSubmodule E :=
    { toFun p := ⟨baseChangeUnit E.π₀ p, constant_delta_unit E P p⟩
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
lemma coe_constantFixedSectionsEquiv_apply
    (P : Type*) [AddCommGroup P] [Module E.R₀ P]
    [Module.Finite E.R₀ P] [Module.Projective E.R₀ P] (p : P) :
    (constantFixedSectionsEquiv E hEq P p).val = baseChangeUnit E.π₀ p := rfl

/-- Full faithfulness on Hom groups follows by evaluating on constant generators. -/
noncomputable def constantHomEquiv (P Q : FiniteProjectiveModule E.R₀) :
    (P ⟶ Q) ≃+ (constant E P.M ⟶ constant E Q.M) :=
  (LinearEquiv.congrRight (M := P.M) (constantFixedSectionsEquiv E hEq Q.M)).toAddEquiv.trans
    (homEquivFixedSections E P (constant E Q.M)).symm

@[simp]
lemma constantHomEquiv_apply {P Q : FiniteProjectiveModule E.R₀} (f : P ⟶ Q) :
    constantHomEquiv E hEq P Q f = (constantFunctor E).map f := by
  apply (homEquivFixedSections E P (constant E Q.M)).injective
  rw [constantHomEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact LinearMap.ext fun p => Subtype.ext (baseChangeMap_unit E.π₀ f p).symm

/-- If `R₀` is the equalizer of the two face maps `R₁ → R₂`, then the constant
descent functor is fully faithful. -/
noncomputable def constantFunctor.fullyFaithful :
    (constantFunctor E).FullyFaithful where
  preimage {P Q} := (constantHomEquiv E hEq P Q).symm
  map_preimage {P Q} f := by
    rw [← constantHomEquiv_apply E hEq]
    exact (constantHomEquiv E hEq P Q).apply_symm_apply f
  preimage_map {P Q} f := by
    rw [← constantHomEquiv_apply E hEq]
    exact (constantHomEquiv E hEq P Q).symm_apply_apply f

section Constancy

variable {E : ExtendedCosimplicialRing.{u₀, u₃, u₂, u₁}}
  {M : DescentDatum.{max u₁ v} E.toCosimplicialRing}

/-- Fixed sections of constant data are finite projective under the equalizer hypothesis. -/
theorem IsConstant.finite_projective_fixedSections
    (hM : IsConstant.{u₀, u₁, u₂, u₃, v} E M) (hEq : Function.Bijective (equalizerRingHom E)) :
    Module.Finite E.R₀ (M.fixedSectionsSubmodule E) ∧
      Module.Projective E.R₀ (M.fixedSectionsSubmodule E) := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  let l := (constantFixedSectionsEquiv E hEq P.M).trans (fixedSectionsSubmoduleCongr E e)
  exact ⟨Module.Finite.equiv l, Module.Projective.of_equiv l⟩

/-- For finite projective fixed sections, constancy is detected by evaluation. -/
theorem isConstant_iff_isIso_fixedSectionsEval (hEq : Function.Bijective (equalizerRingHom E))
    [Module.Finite E.R₀ (M.fixedSectionsSubmodule E)]
    [Module.Projective E.R₀ (M.fixedSectionsSubmodule E)] :
    IsConstant.{u₀, u₁, u₂, u₃, max u₁ v} E M ↔ IsIso (fixedSectionsEval E M) := by
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    let Q : FiniteProjectiveModule E.R₀ := ⟨M.fixedSectionsSubmodule E⟩
    let l := (constantFixedSectionsEquiv E hEq P.M).trans (fixedSectionsSubmoduleCongr E e)
    let i : P ≅ Q := FiniteProjectiveModule.isoOfLinearEquiv E.R₀ l
    refine IsIso.of_isIso_fac_left (f := ((constantFunctor E).mapIso i).hom) (h := e.hom) ?_
    apply hom_ext
    refine baseChange_ext E.π₀ (M := P.M) fun p => ?_
    change fixedSectionsEval E M (baseChangeMap E.π₀ l.toLinearMap (baseChangeUnit E.π₀ p)) = _
    rw [baseChangeMap_unit, fixedSectionsEval_unit]
    rfl
  · intro h
    exact ⟨⟨M.fixedSectionsSubmodule E⟩, ⟨@asIso _ _ _ _ (fixedSectionsEval E M) h⟩⟩

end Constancy

end DescentDatum

end Novikov.Descent.Abstract
