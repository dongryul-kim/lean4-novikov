module

public import Novikov.Descent.Abstract.BaseChange.Coherence
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (change of rings)
public import Novikov.Descent.Abstract.Category -- shake: keep (bundling isomorphisms)
public import Novikov.Descent.Abstract.Constant -- shake: keep (constant objects)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (augmented morphisms)
public import Novikov.Descent.Abstract.StructureSheaf
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar-extension comparison)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
public import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (commutative squares)
public import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (pullback maps)
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (coefficient base change)
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso

/-!
# Base change of a constant descent datum
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

universe v uE₀ uE₁ uE₂ uE₃ uD₀ uD₁ uD₂ uD₃ uP

variable {E D : ExtendedCosimplicialRing}

/-- The underlying module comparison between base-changed constant descent and
constant descent of the base-changed module. -/
noncomputable def DescentDatum.constantBaseChangeEquiv
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule E.R₀) :
    ((DescentDatum.constant E P.M).baseChange F.toCosimplicialRingHom).M
      ≃ₗ[D.R₁] (DescentDatum.constant D (P.baseChange F.f₀).M).M := by
  exact baseChangeSquare E.π₀ F.f₀ F.f₁ D.π₀ F.comm_π₀ P.M

/-- Pure-tensor formula for `DescentDatum.constantBaseChangeEquiv`. -/
@[simp]
lemma DescentDatum.constantBaseChangeEquiv_tmul
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule E.R₀)
    (s : D.R₁) (t : E.R₁) (p : P.M) :
    DescentDatum.constantBaseChangeEquiv F P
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
lemma DescentDatum.constantBaseChangeEquiv_commute
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule E.R₀) :
    let X := (DescentDatum.constant E P.M).baseChange F.toCosimplicialRingHom
    let Y := DescentDatum.constant D (P.baseChange F.f₀).M
    Y.φ.toLinearMap ∘ₗ
        baseChangeMap D.π₁ (DescentDatum.constantBaseChangeEquiv F P).toLinearMap =
      baseChangeMap D.π₂
          (DescentDatum.constantBaseChangeEquiv F P).toLinearMap ∘ₗ
        X.φ.toLinearMap := by
  dsimp only
  refine baseChange_ext₃ E.π₀ F.f₁ D.π₁ (M := P.M) fun p => ?_
  let e := DescentDatum.constantBaseChangeEquiv F P
  let x := baseChangeUnit F.f₁ (baseChangeUnit E.π₀ p)
  have hx : e x = baseChangeUnit D.π₀ (baseChangeUnit F.f₀ p) :=
    (DescentDatum.constantBaseChangeEquiv_tmul F P 1 1 p).trans (by rw [map_one, one_mul]; rfl)
  change (DescentDatum.constant D (P.baseChange F.f₀).M).delta (e x) =
    baseChangeMap D.π₂ e.toLinearMap
      (((DescentDatum.constant E P.M).baseChange F.toCosimplicialRingHom).delta x)
  erw [DescentDatum.delta_baseChange_unit F.toCosimplicialRingHom _
    (DescentDatum.constant_delta_unit E P.M p), baseChangeMap_unit, LinearEquiv.coe_toLinearMap, hx]
  exact DescentDatum.constant_delta_unit D (P.baseChange F.f₀).M (baseChangeUnit F.f₀ p)

/-- Constant descent data commute with base change along a morphism of extended
cosimplicial rings. -/
noncomputable def DescentDatum.constantBaseChangeIso
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (DescentDatum.constant E P.M).baseChange F.toCosimplicialRingHom ≅
      DescentDatum.constant D (P.baseChange F.f₀).M :=
  DescentDatum.isoOfLinearEquiv (DescentDatum.constantBaseChangeEquiv F P)
    (DescentDatum.constantBaseChangeEquiv_commute F P)

/-- Base change preserves constancy. -/
lemma DescentDatum.IsConstant.baseChange
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    {M : DescentDatum.{max uE₁ uD₀ uD₁ uP} E.toCosimplicialRing}
    (hM : IsConstant.{uE₀, uE₁, uE₂, uE₃, max uE₁ uD₀ uD₁ uP} E M)
    (F : ExtendedCosimplicialRing.Hom E D) :
    IsConstant.{uD₀, uD₁, uD₂, uD₃, max uE₁ uD₀ uD₁ uP} D
      (M.baseChange F.toCosimplicialRingHom) := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  exact ⟨P.baseChange F.f₀, ⟨(constantBaseChangeIso F P).symm ≪≫
    (baseChangeFunctor F.toCosimplicialRingHom).mapIso e⟩⟩

/-- The forward carrier map of the constant-descent base-change comparison is
the canonical tensor associativity comparison. -/
@[simp]
lemma DescentDatum.constantBaseChangeIso_hom_toLinearMap
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (DescentDatum.constantBaseChangeIso F P).hom.toLinearMap =
      (DescentDatum.constantBaseChangeEquiv F P).toLinearMap :=
  rfl

/-- The inverse carrier map of the constant-descent base-change comparison is
the inverse canonical tensor associativity comparison. -/
@[simp]
lemma DescentDatum.constantBaseChangeIso_inv_toLinearMap
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (DescentDatum.constantBaseChangeIso F P).inv.toLinearMap =
      (DescentDatum.constantBaseChangeEquiv F P).symm.toLinearMap :=
  rfl

/-- The forward constant-descent base-change comparison on a nested pure
tensor. -/
lemma DescentDatum.constantBaseChangeIso_hom_tmul
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀)
    (s : D.R₁) (t : E.R₁) (p : P.M) :
    (DescentDatum.constantBaseChangeIso F P).hom.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra
       (s ⊗ₜ[E.R₁] (t ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M))) =
      (letI : Algebra E.R₀ D.R₀ := F.f₀.toAlgebra
       letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
       ((F.f₁ t * s) ⊗ₜ[D.R₀] ((1 : D.R₀) ⊗ₜ[E.R₀] p) :
         D.R₁ ⊗[D.R₀] (D.R₀ ⊗[E.R₀] P.M))) :=
  DescentDatum.constantBaseChangeEquiv_tmul F P s t p

/-- The inverse constant-descent base-change comparison on the canonical nested
pure tensor in its target. -/
lemma DescentDatum.constantBaseChangeIso_inv_tmul
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀)
    (s : D.R₁) (t : E.R₁) (p : P.M) :
    (DescentDatum.constantBaseChangeIso F P).inv.toLinearMap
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
  have h := (DescentDatum.constantBaseChangeEquiv F P).symm_apply_apply x
  rw [DescentDatum.constantBaseChangeEquiv_tmul] at h
  exact h

universe u uH₀ uH₁ uH₂ uH₃

section Naturality

variable {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
  {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}

/-- Naturality of the carrier comparison between base-changed constant descent
and constant descent of a base-changed finite-projective module. -/
lemma DescentDatum.constantBaseChangeEquiv_naturality
    (F : ExtendedCosimplicialRing.Hom E D)
    (P Q : FiniteProjectiveModule E.R₀) (f : P ⟶ Q) :
    (DescentDatum.constantBaseChangeEquiv F Q).toLinearMap ∘ₗ
        baseChangeMap F.f₁ (baseChangeMap E.π₀ f) =
      baseChangeMap D.π₀ (baseChangeMap F.f₀ f) ∘ₗ
        (DescentDatum.constantBaseChangeEquiv F P).toLinearMap :=
  baseChangeSquare_naturality E.π₀ F.f₀ F.f₁ D.π₀ F.comm_π₀ f

/-- Constant descent commutes naturally with base change of the coefficient
ring and the extended cosimplicial ring. -/
noncomputable def DescentDatum.constantBaseChangeNatIso
    (F : ExtendedCosimplicialRing.Hom E D) :
    (DescentDatum.constantFunctor E :
        FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ v} E.R₀ ⥤ DescentDatum E.toCosimplicialRing) ⋙
      baseChangeFunctor F.toCosimplicialRingHom ≅
    FiniteProjectiveModule.baseChangeFunctor F.f₀ ⋙ DescentDatum.constantFunctor D :=
  NatIso.ofComponents (DescentDatum.constantBaseChangeIso F)
    (fun {P Q} f => DescentDatum.hom_ext _ _
      (DescentDatum.constantBaseChangeEquiv_naturality F P Q f))

/-- The forward component of the constant-descent base-change natural
isomorphism is the objectwise comparison. -/
@[simp]
lemma DescentDatum.constantBaseChangeNatIso_hom_app
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (DescentDatum.constantBaseChangeNatIso F).hom.app P =
      (DescentDatum.constantBaseChangeIso F P).hom :=
  rfl

/-- The inverse component of the constant-descent base-change natural
isomorphism is the inverse objectwise comparison. -/
@[simp]
lemma DescentDatum.constantBaseChangeNatIso_inv_app
    (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{uE₀, max uE₁ uD₀ uD₁ uP} E.R₀) :
    (DescentDatum.constantBaseChangeNatIso F).inv.app P =
      (DescentDatum.constantBaseChangeIso F P).inv :=
  rfl

/-- Identity coherence for the natural comparison between constant descent and
base change. -/
lemma DescentDatum.constantBaseChangeNatIso_id
    (E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁})
    (P : FiniteProjectiveModule.{uE₀, max uE₀ uE₁ uP} E.R₀) :
    (DescentDatum.constantBaseChangeNatIso
        (ExtendedCosimplicialRing.Hom.id E)).hom.app P ≫
        (DescentDatum.constantFunctor E).map
          ((FiniteProjectiveModule.baseChangeIdIso.{uE₀, max uE₁ uP} E.R₀).hom.app P) =
      (baseChangeIdIso.{uE₁, uE₂, uE₃, max uE₀ uP} E.toCosimplicialRing).hom.app
        ((DescentDatum.constantFunctor E).obj P) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.constantBaseChangeNatIso_hom_app,
    FiniteProjectiveModule.baseChangeIdIso_hom, baseChangeIdIso_hom_toLinearMap]
  exact baseChangeSquare_id E.π₀
    (ExtendedCosimplicialRing.Hom.id E).comm_π₀ P.M

/-- Composition coherence for the natural comparison between constant descent
and base change. -/
lemma DescentDatum.constantBaseChangeNatIso_comp
    {H : ExtendedCosimplicialRing.{uH₀, uH₃, uH₂, uH₁}}
    (F : ExtendedCosimplicialRing.Hom E D)
    (G : ExtendedCosimplicialRing.Hom D H)
    (P : FiniteProjectiveModule.{uE₀, max uE₀ uE₁ uD₀ uD₁ uH₀ uH₁ uP} E.R₀) :
    ((baseChangeFunctor G.toCosimplicialRingHom).map
          ((constantBaseChangeNatIso.{max uE₀ uH₀ uH₁ uP} F).hom.app P) ≫
        (constantBaseChangeNatIso.{max uE₀ uE₁ uD₀ uP} G).hom.app
          (P.baseChange F.f₀)) ≫
        (constantFunctor H).map
          ((FiniteProjectiveModule.baseChangeCompIso.{_, _, _, max uE₁ uD₁ uH₁ uP}
            F.f₀ G.f₀).hom.app P) =
      (Abstract.baseChangeCompIso.{_, _, _, max uE₀ uE₁ uD₀ uH₀ uH₁ uP}
        F.toCosimplicialRingHom G.toCosimplicialRingHom).hom.app ((constantFunctor E).obj P) ≫
        (constantBaseChangeNatIso.{max uE₀ uD₀ uD₁ uP} (G.comp F)).hom.app P := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, DescentDatum.constantBaseChangeNatIso_hom_app,
    FiniteProjectiveModule.baseChangeCompIso_hom, baseChangeCompIso_hom_app]
  exact baseChangeSquare_comp E.π₀ F.f₀ F.f₁ D.π₀
    G.f₀ G.f₁ H.π₀ F.comm_π₀ G.comm_π₀ (G.comp F).comm_π₀ P.M

end Naturality

/-- The constant-unit comparison is compatible with base change: the
structure-sheaf base-change isomorphism agrees with the constant base-change
comparison at the rank-one free module. -/
lemma DescentDatum.constantSelfIso_naturality
    {E : ExtendedCosimplicialRing.{u, uE₃, uE₂, u}}
    {D : ExtendedCosimplicialRing.{u, uD₃, uD₂, u}}
    (F : ExtendedCosimplicialRing.Hom E D) :
    (baseChangeFunctor F.toCosimplicialRingHom).map
        (DescentDatum.constantSelfIso E).hom ≫
      F.toCosimplicialRingHom.structureSheafBaseChangeIso.hom =
    (DescentDatum.constantBaseChangeNatIso F).hom.app
        (FiniteProjectiveModule.self E.R₀) ≫
      ((DescentDatum.constantFunctor D).map
        (X := (FiniteProjectiveModule.self E.R₀).baseChange F.f₀)
        (Y := FiniteProjectiveModule.self D.R₀)
        (baseChangeSelfEquiv F.f₀).toLinearMap ≫
        (DescentDatum.constantSelfIso D).hom) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.constantBaseChangeNatIso_hom_app]
  exact baseChangeSquare_baseChangeSelfEquiv_comp_rid
    E.π₀ F.f₀ F.f₁ D.π₀ F.comm_π₀

namespace CosimplicialRing.Hom

/-- Identity coherence for structure-sheaf base change. -/
lemma structureSheafBaseChangeIso_id (C : CosimplicialRing.{u, uE₂, uE₃}) :
    (CosimplicialRing.Hom.id C).structureSheafBaseChangeIso.hom =
      (baseChangeIdIso C).hom.app (structureSheaf C) := by
  apply DescentDatum.hom_ext
  rw [baseChangeIdIso_hom_toLinearMap]
  change (baseChangeSelfEquiv (RingHom.id C.R₁)).toLinearMap =
    (baseChangeIdLinearEquivOfEq rfl C.R₁).toLinearMap
  refine baseChange_ext (RingHom.id C.R₁) (M := C.R₁) fun s => ?_
  simp only [LinearEquiv.coe_toLinearMap, baseChangeUnit_apply, baseChangeSelfEquiv_tmul,
    baseChangeIdLinearEquivOfEq_tmul, RingHom.id_apply, mul_one, one_smul]

/-- Composition coherence for structure-sheaf base change. -/
lemma structureSheafBaseChangeIso_comp
    {C : CosimplicialRing.{u, uE₂, uE₃}} {D : CosimplicialRing.{u, uD₂, uD₃}}
    {H : CosimplicialRing.{max u uH₁, uH₂, uH₃}}
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D H) :
    (G.comp F).structureSheafBaseChangeIso.hom =
      (baseChangeCompIso F G).inv.app (structureSheaf C) ≫
        (baseChangeFunctor G).map F.structureSheafBaseChangeIso.hom ≫
        G.structureSheafBaseChangeIso.hom := by
  apply DescentDatum.hom_ext
  simp only [CosimplicialRing.Hom.comp_f₁, structureSheafBaseChangeIso_hom_toLinearMap,
    baseChangeCompIso_inv_app]
  exact baseChangeSelfEquiv_comp F.f₁ G.f₁

end CosimplicialRing.Hom

end Novikov.Descent.Abstract
