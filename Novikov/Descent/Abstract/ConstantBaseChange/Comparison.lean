module

public import Novikov.Descent.Abstract.ConstantBaseChange.RingHom
public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.Constant.Basic -- shake: keep (constant objects)
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (coefficient base change)
public import Novikov.Descent.Abstract.Descent.Category -- shake: keep (bundling isomorphisms)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar-extension comparison)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
public import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (commutative squares)
public import Mathlib.CategoryTheory.Iso

/-!
# Base change of a constant descent datum
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

universe uE₀ uE₁ uE₂ uE₃ uD₀ uD₁ uD₂ uD₃ uP

variable {E D : ExtendedCosimplicialRing}

/-- The underlying module comparison between base-changed constant descent and
constant descent of the base-changed module. -/
noncomputable def constantDescentDatumBaseChangeEquiv
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule E.R₀) :
    ((constantDescentDatum E P.M).baseChange F.toCosimplicialRingHom).M
      ≃ₗ[D.R₁] (constantDescentDatum D (P.baseChange F.f₀).M).M := by
  exact baseChangeSquare E.π₀ F.f₀ F.f₁ D.π₀ F.comm_π₀ P.M

/-- Pure-tensor formula for `constantDescentDatumBaseChangeEquiv`. -/
@[simp]
lemma constantDescentDatumBaseChangeEquiv_tmul
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule E.R₀)
    (s : D.R₁) (t : E.R₁) (p : P.M) :
    constantDescentDatumBaseChangeEquiv F P
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra
       (s ⊗ₜ[E.R₁] (t ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M))) =
      (letI : Algebra E.R₀ D.R₀ := F.f₀.toAlgebra
       letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
       ((F.f₁ t * s) ⊗ₜ[D.R₀] ((1 : D.R₀) ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[D.R₀] (D.R₀ ⊗[E.R₀] P.M))) := by
  exact baseChangeSquare_tmul E.π₀ F.f₀ F.f₁ D.π₀ F.comm_π₀ s t p

/-- The comparison commutes with the descent maps. It suffices to check the image
of `1 ⊗ (1 ⊗ (1 ⊗ p))` for each element of the original module. -/
lemma constantDescentDatumBaseChangeEquiv_commute
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule E.R₀) :
    let X := (constantDescentDatum E P.M).baseChange F.toCosimplicialRingHom
    let Y := constantDescentDatum D (P.baseChange F.f₀).M
    Y.φ.toLinearMap ∘ₗ
        baseChangeMap D.π₁ (constantDescentDatumBaseChangeEquiv F P).toLinearMap =
      baseChangeMap D.π₂
          (constantDescentDatumBaseChangeEquiv F P).toLinearMap ∘ₗ
        X.φ.toLinearMap := by
  dsimp only
  refine baseChange_ext₃ E.π₀ F.f₁ D.π₁ (M := P.M) fun p => ?_
  let e := constantDescentDatumBaseChangeEquiv F P
  let x := baseChangeUnit F.f₁ (baseChangeUnit E.π₀ p)
  have hx : e x = baseChangeUnit D.π₀ (baseChangeUnit F.f₀ p) :=
    (constantDescentDatumBaseChangeEquiv_tmul F P 1 1 p).trans (by rw [map_one, one_mul]; rfl)
  change (constantDescentDatum D (P.baseChange F.f₀).M).delta (e x) =
    baseChangeMap D.π₂ e.toLinearMap
      (((constantDescentDatum E P.M).baseChange F.toCosimplicialRingHom).delta x)
  erw [DescentDatum.delta_baseChange_unit F.toCosimplicialRingHom _
    (constantDescentDatum_delta_unit E P.M p), baseChangeMap_unit, LinearEquiv.coe_toLinearMap, hx]
  exact constantDescentDatum_delta_unit D (P.baseChange F.f₀).M (baseChangeUnit F.f₀ p)

/-- Constant descent data commute with base change along a morphism of extended
cosimplicial rings. -/
noncomputable def constantDescentDatumBaseChangeIso
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (constantDescentDatum E P.M).baseChange F.toCosimplicialRingHom ≅
      constantDescentDatum D (P.baseChange F.f₀).M :=
  DescentDatum.isoOfLinearEquivWithCommute (constantDescentDatumBaseChangeEquiv F P)
    (constantDescentDatumBaseChangeEquiv_commute F P)

/-- The forward carrier map of the constant-descent base-change comparison is
the canonical tensor associativity comparison. -/
@[simp]
lemma constantDescentDatum_baseChangeIso_hom_toLinearMap
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (constantDescentDatumBaseChangeIso F P).hom.toLinearMap =
      (constantDescentDatumBaseChangeEquiv F P).toLinearMap :=
  rfl

/-- The inverse carrier map of the constant-descent base-change comparison is
the inverse canonical tensor associativity comparison. -/
@[simp]
lemma constantDescentDatum_baseChangeIso_inv_toLinearMap
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (constantDescentDatumBaseChangeIso F P).inv.toLinearMap =
      (constantDescentDatumBaseChangeEquiv F P).symm.toLinearMap :=
  rfl

/-- The forward constant-descent base-change comparison on a nested pure
tensor. -/
lemma constantDescentDatum_baseChangeIso_hom_tmul
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀)
    (s : D.R₁) (t : E.R₁) (p : P.M) :
    (constantDescentDatumBaseChangeIso F P).hom.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra
       (s ⊗ₜ[E.R₁] (t ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M))) =
      (letI : Algebra E.R₀ D.R₀ := F.f₀.toAlgebra
       letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
       ((F.f₁ t * s) ⊗ₜ[D.R₀] ((1 : D.R₀) ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[D.R₀] (D.R₀ ⊗[E.R₀] P.M))) :=
  constantDescentDatumBaseChangeEquiv_tmul F P s t p

/-- The inverse constant-descent base-change comparison on the canonical nested
pure tensor in its target. -/
lemma constantDescentDatum_baseChangeIso_inv_tmul
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀)
    (s : D.R₁) (t : E.R₁) (p : P.M) :
    (constantDescentDatumBaseChangeIso F P).inv.toLinearMap
      (letI : Algebra E.R₀ D.R₀ := F.f₀.toAlgebra
       letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
       ((F.f₁ t * s) ⊗ₜ[D.R₀] ((1 : D.R₀) ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[D.R₀] (D.R₀ ⊗[E.R₀] P.M))) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra
       (s ⊗ₜ[E.R₁] (t ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M))) := by
  let x :=
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra
    (s ⊗ₜ[E.R₁] (t ⊗ₜ[E.R₀] p) :
      D.R₁ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M))
  have h := (constantDescentDatumBaseChangeEquiv F P).symm_apply_apply x
  rw [constantDescentDatumBaseChangeEquiv_tmul] at h
  exact h

end Novikov.Descent.Abstract
