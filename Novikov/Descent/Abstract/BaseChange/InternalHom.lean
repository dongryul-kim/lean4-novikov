module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (pullback comparison)
public import Novikov.Descent.Abstract.Basic -- shake: keep (fixed sections and hom_ext)
public import Novikov.Descent.Abstract.Category -- shake: keep (isomorphism constructor)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.Descent.Abstract.InternalHom
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)
public import Novikov.LinearAlgebra.BaseChange.HomConj -- shake: keep (conjugation)
public import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (pullback equivalences)
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Simps.Basic

/-!
# Base change of internal Hom and naturality in both arguments
-/

@[expose] public section

open TensorProduct CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

namespace CosimplicialRing.Hom

variable {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)

/-- Base change of an internal Hom is linearly equivalent to the internal Hom
of the base changes. -/
noncomputable def baseChangeInternalHomLinearEquiv (M N : DescentDatum C) :
    ((DescentDatum.internalHom M N).baseChange F).M ≃ₗ[D.R₁]
      (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)).M :=
  letI := F.f₁.toAlgebra
  homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁

@[simp]
lemma baseChangeInternalHomLinearEquiv_apply (M N : DescentDatum C)
    (x : ((DescentDatum.internalHom M N).baseChange F).M)
    (y : (M.baseChange F).M) :
    (show (M.baseChange F).M →ₗ[D.R₁] (N.baseChange F).M from
      F.baseChangeInternalHomLinearEquiv M N x) y =
      (letI := F.f₁.toAlgebra
       homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁ x y) := rfl

/-- The Hom comparison commutes with the descent isomorphisms. -/
private lemma baseChangeInternalHomLinearEquiv_commute_φ (M N : DescentDatum C) :
    (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)).φ.toLinearMap ∘ₗ
        baseChangeMap D.π₁ (F.baseChangeInternalHomLinearEquiv M N).toLinearMap =
      baseChangeMap D.π₂ (F.baseChangeInternalHomLinearEquiv M N).toLinearMap ∘ₗ
        ((DescentDatum.internalHom M N).baseChange F).φ.toLinearMap := by
  let A := M.baseChange F
  let B := N.baseChange F
  let H := letI := D.π₂.toAlgebra
    homBaseChangeEquiv (R := D.R₁) (M := A.M) (N := B.M) D.R₂
  let H₁ := letI := (D.π₁.comp F.f₁).toAlgebra
    homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₂
  let H₂ := letI := (D.π₂.comp F.f₁).toAlgebra
    homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₂
  let p := pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ N.M N.M N.φ
  refine LinearMap.ext fun x => H.injective (LinearMap.ext fun y => ?_)
  apply (baseChangeAssoc F.f₁ D.π₂ N.M).injective
  -- Evaluate the left-hand conjugation, then reassociate its output.
  have h := homBaseChangeEquiv_homConj D.π₁ D.π₂ A.M B.M A.φ B.φ
    (baseChangeMap D.π₁ (F.baseChangeInternalHomLinearEquiv M N).toLinearMap x)
  refine (congrArg (baseChangeAssoc F.f₁ D.π₂ N.M) (LinearMap.congr_fun h y)).trans ?_
  let z := A.φ.symm y
  let t := letI := D.π₁.toAlgebra
    homBaseChangeEquiv (R := D.R₁) (M := A.M) (N := B.M) D.R₂
      (baseChangeMap D.π₁ (F.baseChangeInternalHomLinearEquiv M N).toLinearMap x) z
  refine (LinearMap.congr_fun (F.baseChangeφ_assoc N) t).trans ?_
  -- The two iterated Hom comparisons evaluate over the corresponding composite faces.
  have h₁ := LinearMap.congr_fun₂ (homBaseChangeEquiv_baseChangeAssoc F.f₁ D.π₁ M.M N.M) x z
  have h₂ := LinearMap.congr_fun₂ (homBaseChangeEquiv_baseChangeAssoc F.f₁ D.π₂ M.M N.M)
    (F.baseChangeφ (M.internalHom N) x) y
  refine (congrArg p h₁).trans (Eq.trans ?_ h₂.symm)
  -- Compatibility with the other two descent isomorphisms leaves pullback of conjugation.
  let x₁ := baseChangeAssoc F.f₁ D.π₁ (M.M →ₗ[C.R₁] N.M) x
  let y₂ := baseChangeAssoc F.f₁ D.π₂ M.M y
  refine (congrArg (fun v => p (H₁ x₁ v))
    (LinearMap.congr_fun (F.baseChangeφ_assoc_symm M) y)).trans ?_
  refine Eq.trans ?_ (congrArg (fun v => H₂ v y₂)
    (LinearMap.congr_fun (F.baseChangeφ_assoc (M.internalHom N)) x)).symm
  exact (LinearMap.congr_fun (homBaseChangeEquiv_pullbackMap_homConj C.π₁ C.π₂ F.f₂
    F.comm_π₁ F.comm_π₂ M.M N.M M.φ N.φ x₁) y₂).symm

/-- Base change of an internal Hom is isomorphic to the internal Hom of the
base changes. -/
noncomputable def baseChangeInternalHomIso (M N : DescentDatum C) :
    (DescentDatum.internalHom M N).baseChange F ≅
      DescentDatum.internalHom (M.baseChange F) (N.baseChange F) :=
  DescentDatum.isoOfLinearEquiv (F.baseChangeInternalHomLinearEquiv M N)
    (by exact F.baseChangeInternalHomLinearEquiv_commute_φ M N)

@[simp]
lemma baseChangeInternalHomIso_hom_toLinearMap (M N : DescentDatum C) :
    (F.baseChangeInternalHomIso M N).hom.toLinearMap =
      (F.baseChangeInternalHomLinearEquiv M N).toLinearMap := rfl

@[simp]
lemma baseChangeInternalHomIso_inv_toLinearMap (M N : DescentDatum C) :
    (F.baseChangeInternalHomIso M N).inv.toLinearMap =
      (F.baseChangeInternalHomLinearEquiv M N).symm.toLinearMap := rfl

end CosimplicialRing.Hom

namespace DescentDatum

/-- The base-change linear equivalence of internal Homs is natural in both
variables. -/
lemma baseChangeInternalHomLinearEquiv_naturality {C D : CosimplicialRing}
    (F : CosimplicialRing.Hom C D)
    (M M' : DescentDatum C) (N N' : DescentDatum C) (f : M' ⟶ M) (g : N ⟶ N') :
    (F.baseChangeInternalHomLinearEquiv M' N').toLinearMap ∘ₗ
        baseChangeMap F.f₁ (Hom.internalHomMap f g).toLinearMap =
      (Hom.internalHomMap ((baseChangeFunctor F).map f)
        ((baseChangeFunctor F).map g)).toLinearMap ∘ₗ
        (F.baseChangeInternalHomLinearEquiv M N).toLinearMap := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  apply LinearMap.ext
  intro x
  simp only [Hom.internalHomMap_toLinearMap, baseChangeFunctor_obj, baseChangeFunctor_map,
    Hom.baseChange_toLinearMap]
  exact Novikov.LinearAlgebra.homBaseChangeEquiv_internalHomMap
    (S := D.R₁) f.toLinearMap g.toLinearMap x

end DescentDatum

namespace CosimplicialRing.Hom

open DescentDatum

universe u₁ u₂ u₃ w₁ w₂ w₃ v t

variable {C : CosimplicialRing.{u₁, u₂, u₃}} {D : CosimplicialRing.{w₁, w₂, w₃}}
  (F : CosimplicialRing.Hom C D)

/-- Fixed sections of the extended internal Hom are morphisms of the extended objects. -/
noncomputable def fixedSectionsBaseChangeInternalHomEquiv (M N : DescentDatum C) :
    ((M.internalHom N).baseChange F).fixedSections ≃+ (M.baseChange F ⟶ N.baseChange F) :=
  (fixedSectionsCongr (F.baseChangeInternalHomIso M N)).trans
    (homAddEquivFixedSections _ _).symm

@[simp]
lemma fixedSectionsBaseChangeInternalHomEquiv_apply (M N : DescentDatum C) (f : M ⟶ N) :
    F.fixedSectionsBaseChangeInternalHomEquiv M N
      ((M.internalHom N).baseChangeFixedSections F (homAddEquivFixedSections M N f)) =
        f.baseChange F := by
  apply hom_ext
  let := F.f₁.toAlgebra
  change homBaseChangeEquiv D.R₁ (1 ⊗ₜ[C.R₁] f.toLinearMap) =
    LinearMap.baseChange D.R₁ f.toLinearMap
  rw [homBaseChangeEquiv_tmul, one_smul]

/-- The comparison is natural in both arguments. -/
lemma baseChangeInternalHomIso_naturality {M M' : DescentDatum.{v} C}
    {N N' : DescentDatum.{t} C} (f : M' ⟶ M) (g : N ⟶ N') :
    (Hom.internalHomMap f g).baseChange F ≫ (F.baseChangeInternalHomIso M' N').hom =
      (F.baseChangeInternalHomIso M N).hom ≫ Hom.internalHomMap (f.baseChange F) (g.baseChange F) :=
  hom_ext _ _ (baseChangeInternalHomLinearEquiv_naturality F M M' N N' f g)

/-- Scalar extension commutes with the internal Hom bifunctor. -/
@[simps! hom_app inv_app]
noncomputable def baseChangeInternalHomNatIso :
    internalHomFunctor.{u₁, u₂, u₃, v, t} C ⋙ baseChangeFunctor F ≅
      (baseChangeFunctor F).op.prod (baseChangeFunctor F) ⋙ internalHomFunctor D :=
  NatIso.ofComponents (fun X => F.baseChangeInternalHomIso X.1.unop X.2)
    (fun f => F.baseChangeInternalHomIso_naturality f.1.unop f.2)

end CosimplicialRing.Hom

end Novikov.Descent.Abstract
