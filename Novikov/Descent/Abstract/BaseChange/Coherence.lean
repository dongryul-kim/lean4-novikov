module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.Category -- shake: keep (descent morphisms)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (face comparisons)
import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (unit and tetrahedron)

/-!
# Functorial coherence for descent base change

This file packages identity and composition base change of descent data as
natural isomorphisms.  Their unit and associativity laws are proved from the
standard scalar-extension identity, associativity, and tetrahedron coherence.
No pseudofunctor structure is installed.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra

universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ t

namespace DescentDatum

variable {C : CosimplicialRing.{u₁, u₂, u₃}}

/-- The underlying linear equivalence from identity base change back to the
original descent datum. -/
noncomputable def baseChangeIdLinearEquiv
    (M : DescentDatum C) :
    (M.baseChange (CosimplicialRing.Hom.id C)).M ≃ₗ[C.R₁] M.M :=
  baseChangeIdLinearEquivOfEq rfl M.M

/-- The identity-base-change linear equivalence on a pure tensor. -/
@[simp]
lemma baseChangeIdLinearEquiv_tmul
    (M : DescentDatum C) (c : C.R₁) (m : M.M) :
    baseChangeIdLinearEquiv M
        (letI : Algebra C.R₁ C.R₁ := (RingHom.id C.R₁).toAlgebra
         c ⊗ₜ[C.R₁] m) = c • m :=
  baseChangeIdLinearEquivOfEq_tmul rfl M.M c m

private lemma baseChangeId_commute (M : DescentDatum C) :
    M.φ.toLinearMap ∘ₗ
        baseChangeMap C.π₁ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap =
      baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap ∘ₗ
        ((CosimplicialRing.Hom.id C).baseChangeφ M).toLinearMap := by
  rw [baseChangeIdLinearEquivOfEq_toLinearMap_eq_lid]
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := ((CosimplicialRing.Hom.id C).pullbackBaseChangeπ₁ M.M).symm.surjective x
  change M.φ (baseChangeMap C.π₁ _ _) = baseChangeMap C.π₂ _
    ((CosimplicialRing.Hom.id C).baseChangeφ M _)
  simp only [CosimplicialRing.Hom.baseChangeφ, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact (congrArg M.φ (LinearMap.congr_fun (baseChangeSquare_id C.π₁ rfl M.M) y)).trans
    ((baseChangeIdLinearEquivOfEq_naturality rfl M.φ.toLinearMap y).symm.trans
      (LinearMap.congr_fun (baseChangeSquare_id C.π₂ rfl M.M)
        (baseChangeMap (RingHom.id C.R₂) M.φ.toLinearMap y)).symm)

private noncomputable def baseChangeIdIsoApp (M : DescentDatum.{max u₁ t} C) :
    M.baseChange (CosimplicialRing.Hom.id C) ≅ M :=
  isoOfLinearEquiv (baseChangeIdLinearEquiv M) (baseChangeId_commute M)

end DescentDatum

/-- Base change along the identity cosimplicial-ring homomorphism is naturally
isomorphic to the identity functor. -/
@[no_expose]
noncomputable def baseChangeIdIso (C : CosimplicialRing.{u₁, u₂, u₃}) :
    baseChangeFunctor (CosimplicialRing.Hom.id C) ≅
      𝟭 (DescentDatum.{max u₁ t} C) :=
  NatIso.ofComponents
    (fun M => DescentDatum.baseChangeIdIsoApp M)
    (fun {M N} f => by
      apply DescentDatum.hom_ext
      change (baseChangeIdLinearEquivOfEq rfl N.M).toLinearMap.comp
          (baseChangeMap (RingHom.id C.R₁) f.toLinearMap) =
        f.toLinearMap.comp
          (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
      apply DFunLike.ext _ _
      intro x
      exact baseChangeIdLinearEquivOfEq_naturality rfl f.toLinearMap x)

section Composition

variable {C E : CosimplicialRing} {D : CosimplicialRing.{v₁, v₂, v₃}}

/-- Iterated descent base change is naturally isomorphic to base change along
the composite cosimplicial-ring homomorphism. -/
noncomputable def baseChangeCompIso
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E) :
    (baseChangeFunctor F : DescentDatum.{max v₁ t} C ⥤ DescentDatum D) ⋙
        baseChangeFunctor G ≅
      (baseChangeFunctor (G.comp F) :
        DescentDatum.{max v₁ t} C ⥤ DescentDatum E) :=
  NatIso.ofComponents
    (fun M => M.baseChangeCompIso F G)
    (fun {M N} f => by
      apply DescentDatum.hom_ext
      change (baseChangeAssoc F.f₁ G.f₁ N.M).toLinearMap.comp
          (baseChangeMap G.f₁ (baseChangeMap F.f₁ f.toLinearMap)) =
        (baseChangeMap (G.f₁.comp F.f₁) f.toLinearMap).comp
          (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap
      exact baseChangeAssoc_baseChangeMap_naturality F.f₁ G.f₁ f.toLinearMap)

/-- The forward component of the composition natural isomorphism is the
existing objectwise descent comparison. -/
@[simp]
lemma baseChangeCompIso_hom_app
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (M : DescentDatum.{max v₁ t} C) :
    (baseChangeCompIso F G).hom.app M = (M.baseChangeCompIso F G).hom :=
  rfl

/-- The inverse component of the composition natural isomorphism is the
inverse of the existing objectwise descent comparison. -/
@[simp]
lemma baseChangeCompIso_inv_app
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (M : DescentDatum.{max v₁ t} C) :
    (baseChangeCompIso F G).inv.app M = (M.baseChangeCompIso F G).inv :=
  rfl

end Composition

/-- The forward identity-base-change component has the canonical identity
scalar-extension map. -/
@[simp]
lemma baseChangeIdIso_hom_toLinearMap
    (C : CosimplicialRing.{u₁, u₂, u₃}) (M : DescentDatum.{max u₁ t} C) :
    ((baseChangeIdIso C).hom.app M).toLinearMap =
      (DescentDatum.baseChangeIdLinearEquiv M).toLinearMap := by
  rfl

/-- The inverse identity-base-change component has the inverse canonical
identity scalar-extension map. -/
@[simp]
lemma baseChangeIdIso_inv_toLinearMap
    (C : CosimplicialRing.{u₁, u₂, u₃}) (M : DescentDatum.{max u₁ t} C) :
    ((baseChangeIdIso C).inv.app M).toLinearMap =
      (DescentDatum.baseChangeIdLinearEquiv M).symm.toLinearMap := by
  rfl

variable {C : CosimplicialRing.{u₁, u₂, u₃}} {D : CosimplicialRing.{v₁, v₂, v₃}}

/-- Right-unit coherence for composition base change.  The `eqToHom` transports
along `(id D).comp F = F`. -/
lemma baseChangeCompIso_right_unit
    (F : CosimplicialRing.Hom C D) (M : DescentDatum.{max v₁ t} C) :
    (baseChangeCompIso F (CosimplicialRing.Hom.id D)).hom.app M ≫
        eqToHom (congrArg (fun K => M.baseChange K)
          (CosimplicialRing.Hom.id_comp F)) =
      (baseChangeIdIso D).hom.app (M.baseChange F) := by
  apply DescentDatum.hom_ext
  simp only [baseChangeCompIso_hom_app, baseChangeIdIso_hom_toLinearMap]
  let h : (RingHom.id D.R₁).comp F.f₁ = F.f₁ := by ext; rfl
  change (baseChangeAssocOfEq F.f₁ (RingHom.id D.R₁) h M.M).toLinearMap =
    (baseChangeIdLinearEquivOfEq rfl (baseChangeAlong F.f₁ M.M)).toLinearMap
  exact baseChangeAssocOfEq_right_id F.f₁ h M.M

/-- Left-unit coherence for composition base change.  The `eqToHom` transports
along `F.comp (id C) = F`. -/
lemma baseChangeCompIso_left_unit
    (F : CosimplicialRing.Hom C D) (M : DescentDatum.{max u₁ t} C) :
    (baseChangeCompIso (CosimplicialRing.Hom.id C) F).hom.app M ≫
        eqToHom (congrArg (fun K => M.baseChange K)
          (CosimplicialRing.Hom.comp_id F)) =
      (baseChangeFunctor F).map ((baseChangeIdIso C).hom.app M) := by
  apply DescentDatum.hom_ext
  simp only [baseChangeCompIso_hom_app, baseChangeFunctor_map,
    DescentDatum.Hom.baseChange_toLinearMap, baseChangeIdIso_hom_toLinearMap]
  let h : F.f₁.comp (RingHom.id C.R₁) = F.f₁ := by ext; rfl
  change (baseChangeAssocOfEq (RingHom.id C.R₁) F.f₁ h M.M).toLinearMap =
    baseChangeMap F.f₁ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
  exact baseChangeAssocOfEq_left_id F.f₁ h M.M

/-- Associativity coherence for three successive descent base changes.  It is
the categorical specialization of `baseChangeAssoc_tetrahedron`. -/
lemma baseChangeCompIso_assoc
    {E : CosimplicialRing.{w₁, w₂, w₃}} {H : CosimplicialRing}
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (K : CosimplicialRing.Hom E H) (M : DescentDatum.{max v₁ w₁ t} C) :
    (baseChangeFunctor K).map ((baseChangeCompIso.{v₁, v₂, v₃, max w₁ t} F G).hom.app M) ≫
        (baseChangeCompIso.{w₁, w₂, w₃, max v₁ t} (G.comp F) K).hom.app M =
      ((baseChangeCompIso.{w₁, w₂, w₃, max v₁ t} G K).hom.app (M.baseChange F) ≫
          (baseChangeCompIso.{v₁, v₂, v₃, max w₁ t} F (K.comp G)).hom.app M) ≫
        eqToHom (congrArg (fun L => M.baseChange L)
          (CosimplicialRing.Hom.comp_assoc F G K)) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, baseChangeCompIso_hom_app]
  exact baseChangeAssoc_tetrahedron F.f₁ G.f₁ K.f₁

end Novikov.Descent.Abstract
