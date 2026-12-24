import Novikov.Descent.Abstract.BaseChangeCoherence
import Novikov.Descent.Abstract.ConstantBaseChange
import Novikov.Descent.Abstract.StructureSheaf

/-!
# Coherence for constant descent and the structure sheaf

This file records the identity and composition laws for the natural comparison
between constant descent and base change, together with the analogous minimal
coherence for the structure-sheaf comparison.
-/

open CategoryTheory TensorProduct

namespace Novikov.Descent.Abstract

open Novikov.Miscellany

universe u

/-- Identity coherence for the natural comparison between constant descent and
base change. -/
lemma constantDescentDatumBaseChangeNatIso_id
    (E : ExtendedCosimplicialRing.{u, u, u, u})
    (P : FiniteProjectiveModule.{u, u} E.R₀) :
    (constantDescentDatumBaseChangeNatIso
        (ExtendedCosimplicialRingHom.id E)).hom.app P ≫
        (constantDescentDatumFunctor E).map
          ((FiniteProjectiveModule.baseChangeIdIso E.R₀).hom.app P) =
      (baseChangeIdIso E.toCosimplicialRing).hom.app
        ((constantDescentDatumFunctor E).obj P) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap,
    constantDescentDatumBaseChangeNatIso_hom_app,
    constantDescentDatum_baseChangeIso_hom_toLinearMap,
    FiniteProjectiveModule.baseChangeIdIso_hom,
    baseChangeIdIso_hom_toLinearMap]
  exact baseChangeSquare_id E.π₀
    (ExtendedCosimplicialRingHom.id E).comm_π₀ P.M

/-- Composition coherence for the natural comparison between constant descent
and base change. -/
lemma constantDescentDatumBaseChangeNatIso_comp
    {E D H : ExtendedCosimplicialRing.{u, u, u, u}}
    (F : ExtendedCosimplicialRingHom E D)
    (G : ExtendedCosimplicialRingHom D H)
    (P : FiniteProjectiveModule.{u, u} E.R₀) :
    ((baseChangeFunctor G.toCosimplicialRingHom).map
          ((constantDescentDatumBaseChangeNatIso F).hom.app P) ≫
        (constantDescentDatumBaseChangeNatIso G).hom.app (P.baseChange F.f₀)) ≫
        (constantDescentDatumFunctor H).map
          ((FiniteProjectiveModule.baseChangeCompIso F.f₀ G.f₀).hom.app P) =
      (baseChangeCompIso F.toCosimplicialRingHom
          G.toCosimplicialRingHom).hom.app
            ((constantDescentDatumFunctor E).obj P) ≫
        (constantDescentDatumBaseChangeNatIso (G.comp F)).hom.app P := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, baseChangeFunctor_map,
    DescentDatum.Hom.baseChange_toLinearMap,
    constantDescentDatumBaseChangeNatIso_hom_app,
    constantDescentDatum_baseChangeIso_hom_toLinearMap,
    FiniteProjectiveModule.baseChangeCompIso_hom,
    baseChangeCompIso_hom_app,
    DescentDatum.baseChangeCompIso_hom_toLinearMap]
  exact baseChangeSquare_comp E.π₀ F.f₀ F.f₁ D.π₀
    G.f₀ G.f₁ H.π₀ F.comm_π₀ G.comm_π₀ (G.comp F).comm_π₀ P.M

/-- The constant-unit comparison is compatible with base change: the
structure-sheaf base-change isomorphism agrees with the constant base-change
comparison at the rank-one free module. -/
lemma constantDescentDatumUnitIso_naturality
    {E D : ExtendedCosimplicialRing.{u, u, u, u}}
    (F : ExtendedCosimplicialRingHom E D) :
    (baseChangeFunctor F.toCosimplicialRingHom).map
        (constantDescentDatumUnitIso E).hom ≫
      F.toCosimplicialRingHom.structureSheafBaseChangeIso.hom =
    (constantDescentDatumBaseChangeNatIso F).hom.app
        (FiniteProjectiveModule.self E.R₀) ≫
      ((constantDescentDatumFunctor D).map (X := (FiniteProjectiveModule.self E.R₀).baseChange F.f₀)
        (Y := FiniteProjectiveModule.self D.R₀)
        (baseChangeSelfEquiv F.f₀).toLinearMap ≫
        (constantDescentDatumUnitIso D).hom) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, baseChangeFunctor_map,
    DescentDatum.Hom.baseChange_toLinearMap,
    constantDescentDatumUnitIso_hom_toLinearMap,
    CosimplicialRingHom.structureSheafBaseChangeIso_hom_toLinearMap,
    constantDescentDatumBaseChangeNatIso_hom_app,
    constantDescentDatum_baseChangeIso_hom_toLinearMap]
  exact baseChangeSquare_baseChangeSelfEquiv_comp_rid
    E.π₀ F.f₀ F.f₁ D.π₀ F.comm_π₀

namespace CosimplicialRingHom

/-- Identity coherence for structure-sheaf base change. -/
lemma structureSheafBaseChangeIso_id (C : CosimplicialRing.{u, u, u}) :
    (CosimplicialRingHom.id C).structureSheafBaseChangeIso.hom =
      (baseChangeIdIso C).hom.app (structureSheaf C) := by
  apply DescentDatum.hom_ext
  change (baseChangeSelfEquiv (RingHom.id C.R₁)).toLinearMap =
    (baseChangeIdLinearEquivOfEq rfl C.R₁).toLinearMap
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s =>
      erw [baseChangeSelfEquiv_tmul]
      erw [baseChangeIdLinearEquivOfEq_tmul]
      change s * r = r * s
      rw [mul_comm]

/-- Composition coherence for structure-sheaf base change. -/
lemma structureSheafBaseChangeIso_comp
    {C D H : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D H) :
    (G.comp F).structureSheafBaseChangeIso.hom =
      (baseChangeCompIso F G).inv.app (structureSheaf C) ≫
        (baseChangeFunctor G).map F.structureSheafBaseChangeIso.hom ≫
        G.structureSheafBaseChangeIso.hom := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, baseChangeFunctor_map,
    CosimplicialRingHom.comp_f₁,
    structureSheafBaseChangeIso_hom_toLinearMap,
    baseChangeCompIso_inv_app,
    DescentDatum.baseChangeCompIso_inv_toLinearMap]
  exact baseChangeSelfEquiv_comp F.f₁ G.f₁

end CosimplicialRingHom

end Novikov.Descent.Abstract
