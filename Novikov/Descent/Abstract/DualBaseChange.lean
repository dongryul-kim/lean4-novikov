module

public import Novikov.Descent.Abstract.InternalHomBaseChange
public import Novikov.Miscellany.Projective.HomBaseChange -- shake: keep (evaluation pairing)
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

open TensorProduct CategoryTheory

/-!
# Duals and base change in abstract descent

This file defines dual descent data and dual morphisms, compares duals with
constant descent and cosimplicial base change, and records the corresponding
pointwise and naturality formulas.
-/

namespace Novikov.Descent.Abstract
open Novikov.Miscellany

namespace DescentDatum

/-- The dual descent datum, defined as the internal Hom into the structure sheaf. -/
noncomputable def dual {C : CosimplicialRing} (M : DescentDatum C) : DescentDatum C :=
  DescentDatum.internalHom M (structureSheaf C)

@[simp]
lemma dual_M {C : CosimplicialRing} (M : DescentDatum C) :
    M.dual.M = (M.M →ₗ[C.R₁] C.R₁) := rfl

/-- Applying the Hom/base-change equivalence to the descent isomorphism on the
dual datum unwraps it as conjugation by the descent isomorphism of `M` and the
structure sheaf.  This is a lightweight rewrite lemma for later duality
compatibility proofs. -/
lemma dual_φ_homBaseChangeEquiv {C : CosimplicialRing} (M : DescentDatum C)
    (x : π₁s C M.dual.M) :
    (let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      H2 (M.dual.φ x)) =
    (let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)) := by
  let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  change H2 (M.dual.φ x) = (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)
  dsimp [DescentDatum.dual, DescentDatum.internalHom]
  change H2 ((H1.trans ((M.φ.arrowCongr (structureSheaf C).φ).trans H2.symm)) x) = _
  exact H2.apply_symm_apply _

end DescentDatum

namespace DescentDatum.Hom

variable {C : CosimplicialRing} {M N : DescentDatum C}

/-- Dual of a morphism of descent data, obtained by precomposition. -/
noncomputable def dual (f : M ⟶ N) : N.dual ⟶ M.dual :=
  DescentDatum.internalHomPrecompMap N M (structureSheaf C) f

@[simp]
lemma dual_toLinearMap_apply {C : CosimplicialRing} {M N : DescentDatum C}
    (f : M ⟶ N) (g : N.M →ₗ[C.R₁] C.R₁) :
    DFunLike.coe (F := (N.M →ₗ[C.R₁] C.R₁) →ₗ[C.R₁] M.M →ₗ[C.R₁] C.R₁)
      f.dual.toLinearMap g = g.comp f.toLinearMap := rfl

end DescentDatum.Hom

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

/-- The underlying linear equivalence comparing base change of a dual descent
module with the dual of the base-changed descent module.  This is the
Hom/base-change equivalence followed by the self-base-change identification of
the codomain ring. -/
noncomputable def baseChangeDualLinearEquiv (M : DescentDatum C) :
    (M.dual.baseChange F).M ≃ₗ[D.R₁] (M.baseChange F).dual.M := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact (Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := C.R₁) D.R₁).trans
    (LinearEquiv.congrRight (baseChangeSelfEquiv F.f₁))

lemma baseChangeDualLinearEquiv_apply (M : DescentDatum C)
    (x : (M.dual.baseChange F).M) (y : (M.baseChange F).M) :
    (let h : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := baseChangeDualLinearEquiv F M x;
      h y) =
      (baseChangeSelfEquiv F.f₁)
        (((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra;
          Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
            (N := C.R₁) D.R₁) x) y) := rfl

/-- Compatibility of the base-change/dual comparison with double-dual evaluation:
base-changing the inverse of `Module.evalEquiv` and then pairing with a
base-changed functional agrees with first viewing the double-dual element via
`baseChangeDualLinearEquiv`. -/
lemma baseChangeDualLinearEquiv_doubleDual_symm_apply (M : DescentDatum C)
    (z : (M.dual.dual.baseChange F).M) (x : (M.dual.baseChange F).M) :
    (let β : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M x
     β ((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       LinearMap.baseChange D.R₁ (Module.evalEquiv C.R₁ M.M).symm.toLinearMap) z)) =
    (let γ : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual z
     γ x) := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let e := LinearEquiv.baseChange C.R₁ D.R₁ _ _ (Module.evalEquiv C.R₁ M.M)
  obtain ⟨y, rfl⟩ := e.surjective z
  change (baseChangeSelfEquiv F.f₁) (homBaseChangeEquiv D.R₁ x (e.symm (e y))) = _
  rw [e.symm_apply_apply]
  exact congrArg (baseChangeSelfEquiv F.f₁)
    (homBaseChangeEquiv_baseChange_eval_apply (M := M.M) D.R₁ y x).symm

end CosimplicialRingHom


/-- The dual of a constant descent datum is the constant descent datum of the
ordinary dual module. -/
noncomputable def constantDescentDatumDual (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    constantDescentDatum E (M →ₗ[E.R₀] E.R₀) ≅ (constantDescentDatum E M).dual :=
  Iso.trans (constantDescentDatumInternalHom E M E.R₀)
    (DescentDatum.internalHomCongrRight (constantDescentDatum E M)
      (constantDescentDatum E E.R₀) (structureSheaf E.toCosimplicialRing)
      (constantDescentDatumUnitIso E))

/-- The forward underlying map of the constant-dual comparison is
postcomposition by the unit comparison after the Hom/base-change equivalence. -/
@[simp]
lemma constantDescentDatum_dual_hom_toLinearMap (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    (constantDescentDatumDual E M).hom.toLinearMap =
      (LinearMap.llcomp (σ₁₂ := RingHom.id E.R₁) (σ₁₃ := RingHom.id E.R₁)
          E.R₁ (constantDescentDatum E M).M
          (constantDescentDatum E E.R₀).M (structureSheaf E.toCosimplicialRing).M
          (constantDescentDatumUnitIso E).hom.toLinearMap).comp
        ((letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
          (Novikov.Miscellany.homBaseChangeEquiv (R := E.R₀) (M := M)
            (N := E.R₀) E.R₁).toLinearMap)) := by
  rw [constantDescentDatumDual]
  simp [DescentDatum.internalHomCongrRight]
  rfl

/-- Pairing formula: the constant-dual comparison on a pure tensor pairs by
the base-changed coefficient-level functional. -/
lemma constantDescentDatum_dual_hom_apply (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (s t : E.R₁) (f : M →ₗ[E.R₀] E.R₀) (m : M) :
    (let h : (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; E.R₁ ⊗[E.R₀] M) →ₗ[E.R₁] E.R₁ :=
       (constantDescentDatumDual E M).hom.toLinearMap
         (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; s ⊗ₜ[E.R₀] f)
     h (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; t ⊗ₜ[E.R₀] m)) =
    E.π₀ (f m) * (s * t) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      (((Novikov.Miscellany.homBaseChangeEquiv (R := E.R₀) (M := M) (N := E.R₀) E.R₁)
        (s ⊗ₜ[E.R₀] f)) (t ⊗ₜ[E.R₀] m)) = E.π₀ (f m) * (s * t)
  rw [homBaseChangeEquiv_tmul]
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      (s • ((LinearMap.baseChange E.R₁ f) (t ⊗ₜ[E.R₀] m))) = E.π₀ (f m) * (s * t)
  rw [LinearMap.baseChange_tmul]
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      (s • (t ⊗ₜ[E.R₀] f m)) = E.π₀ (f m) * (s * t)
  rw [TensorProduct.smul_tmul']
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      ((s * t) ⊗ₜ[E.R₀] f m) = E.π₀ (f m) * (s * t)
  rw [constantDescentDatumUnitIso_hom_tmul]

/-- The inverse underlying map of the constant-dual comparison is the
precomposition by the inverse unit comparison after the inverse Hom/base-change
equivalence. -/
@[simp]
lemma constantDescentDatum_dual_inv_toLinearMap (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    (constantDescentDatumDual E M).inv.toLinearMap =
      ((letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        (Novikov.Miscellany.homBaseChangeEquiv (R := E.R₀) (M := M)
          (N := E.R₀) E.R₁).symm.toLinearMap)).comp
        (LinearMap.llcomp (σ₁₂ := RingHom.id E.R₁) (σ₁₃ := RingHom.id E.R₁)
          E.R₁ (constantDescentDatum E M).M
          (structureSheaf E.toCosimplicialRing).M (constantDescentDatum E E.R₀).M
          (constantDescentDatumUnitIso E).inv.toLinearMap) := by
  rw [constantDescentDatumDual]
  simp [DescentDatum.internalHomCongrRight]
  rfl

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

/-- Base change of a dual descent datum maps canonically to the dual of the
base-changed descent datum. -/
noncomputable def baseChangeDualHom (M : DescentDatum C) :
    DescentDatum.Hom (M.dual.baseChange F) ((M.baseChange F).dual) :=
  F.baseChangeInternalHomHom M (structureSheaf C) ≫
    DescentDatum.internalHomCongrRightHom (M.baseChange F)
      ((structureSheaf C).baseChange F) (structureSheaf D)
      (F.structureSheafBaseChangeIso.hom)

@[simp]
lemma baseChangeDualHom_toLinearMap (M : DescentDatum C) :
    (F.baseChangeDualHom M).toLinearMap =
      (F.baseChangeDualLinearEquiv M).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

/-- The inverse morphism to `baseChangeDualHom`, with underlying linear map the
inverse of `baseChangeDualLinearEquiv`.  We keep this as a `DescentDatum.Hom`
rather than an abstract `Iso`, since the two abstract descent objects can live in
slightly different universe levels even though their Hom type is well formed. -/
noncomputable def baseChangeDualInvHom (M : DescentDatum C) :
    DescentDatum.Hom ((M.baseChange F).dual) (M.dual.baseChange F) := by
  let e := F.baseChangeDualLinearEquiv M
  refine { toLinearMap := e.symm.toLinearMap, commute_φ := ?_ }
  let B := letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
    LinearEquiv.baseChange D.R₁ D.R₂ _ _ e
  let G := letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
    LinearEquiv.baseChange D.R₁ D.R₂ _ _ e
  have h := (F.baseChangeDualHom M).commute_φ
  rw [F.baseChangeDualHom_toLinearMap M] at h
  exact Novikov.Miscellany.linearMap_comp_symm_of_comp (B := B) (C := G) h

@[simp]
lemma baseChangeDualInvHom_toLinearMap (M : DescentDatum C) :
    (F.baseChangeDualInvHom M).toLinearMap =
      (F.baseChangeDualLinearEquiv M).symm.toLinearMap := rfl

/-- The forward dual base-change morphism followed by the inverse is the
identity on the underlying linear maps. -/
lemma baseChangeDualHom_toLinearMap_comp_inv (M : DescentDatum C) :
    (F.baseChangeDualHom M).toLinearMap ∘ₗ (F.baseChangeDualInvHom M).toLinearMap =
      LinearMap.id := by
  apply LinearMap.ext
  intro y
  simp only [DescentDatum.dual_M, baseChangeDualHom_toLinearMap, baseChangeDualInvHom_toLinearMap]
  exact (F.baseChangeDualLinearEquiv M).apply_symm_apply y

/-- The inverse dual base-change morphism followed by the forward is the
identity on the underlying linear maps. -/
lemma baseChangeDualInvHom_toLinearMap_comp_hom (M : DescentDatum C) :
    (F.baseChangeDualInvHom M).toLinearMap ∘ₗ (F.baseChangeDualHom M).toLinearMap =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [DescentDatum.dual_M, baseChangeDualInvHom_toLinearMap, baseChangeDualHom_toLinearMap,
    LinearMap.id_coe, id_eq]
  exact (F.baseChangeDualLinearEquiv M).symm_apply_apply x

universe u

/-- Same-universe packaging of the dual base-change comparison as an
isomorphism of descent data. -/
noncomputable def baseChangeDualIso {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    M.dual.baseChange F ≅ (M.baseChange F).dual :=
  DescentDatum.isoOfLinearEquiv (F.baseChangeDualHom M)
    (F.baseChangeDualLinearEquiv M) rfl

/-- The forward underlying map of the same-universe dual comparison is the
dual base-change linear equivalence. -/
@[simp]
lemma baseChangeDualIso_hom_toLinearMap {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    (F.baseChangeDualIso M).hom.toLinearMap =
      (F.baseChangeDualLinearEquiv M).toLinearMap :=
  rfl

/-- The inverse underlying map of the same-universe dual comparison is the
inverse dual base-change linear equivalence. -/
@[simp]
lemma baseChangeDualIso_inv_toLinearMap {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    (F.baseChangeDualIso M).inv.toLinearMap =
      (F.baseChangeDualLinearEquiv M).symm.toLinearMap :=
  rfl


/-- The base-change/dual linear equivalence is natural for dual morphisms, at
 the level of pairings. -/
lemma baseChangeDualLinearEquiv_dual_apply {A B : DescentDatum C} (f : A ⟶ B)
    (x : (B.dual.baseChange F).M) (y : (A.baseChange F).M) :
    (let β : (A.baseChange F).M →ₗ[D.R₁] D.R₁ :=
      baseChangeDualLinearEquiv F A
        ((DescentDatum.Hom.baseChange F f.dual).toLinearMap x)
     β y) =
    (let α : (B.baseChange F).M →ₗ[D.R₁] D.R₁ :=
      baseChangeDualLinearEquiv F B x
     α ((DescentDatum.Hom.baseChange F f).toLinearMap y)) := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let H_A := Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M)
    (N := (structureSheaf C).M) D.R₁
  let H_B := Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := B.M)
    (N := (structureSheaf C).M) D.R₁
  let precomp := LinearMap.lcomp C.R₁ (structureSheaf C).M f.toLinearMap
  have hpre : H_A ((LinearMap.baseChange D.R₁ precomp) x) =
      H_B x ∘ₗ LinearMap.baseChange D.R₁ f.toLinearMap :=
    homBaseChangeEquiv_lcomp (S := D.R₁) f.toLinearMap x
  rw [baseChangeDualLinearEquiv_apply, baseChangeDualLinearEquiv_apply]
  change (baseChangeSelfEquiv F.f₁)
      (H_A ((LinearMap.baseChange D.R₁ precomp) x) y) =
    (baseChangeSelfEquiv F.f₁)
      ((H_B x) ((LinearMap.baseChange D.R₁ f.toLinearMap) y))
  rw [hpre]
  rfl

/-- The base-change/dual comparison is natural in the dualized morphism, as an
equality of underlying linear maps. -/
lemma baseChangeDualHom_naturality {A B : DescentDatum C} (f : A ⟶ B) :
    (F.baseChangeDualHom A).toLinearMap ∘ₗ
        (DescentDatum.Hom.baseChange F (DescentDatum.Hom.dual f)).toLinearMap =
      (DescentDatum.Hom.dual (DescentDatum.Hom.baseChange F f)).toLinearMap ∘ₗ
        (F.baseChangeDualHom B).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply]
  erw [DescentDatum.Hom.dual_toLinearMap_apply]
  exact baseChangeDualLinearEquiv_dual_apply F f x y

/-- The base-change/dual comparison is natural in the dualized morphism, as an
equality of descent-data morphisms. -/
lemma baseChangeDualHom_naturality_hom {A B : DescentDatum C} (f : A ⟶ B) :
    DescentDatum.Hom.baseChange F (DescentDatum.Hom.dual f) ≫ F.baseChangeDualHom A =
      F.baseChangeDualHom B ≫ DescentDatum.Hom.dual (DescentDatum.Hom.baseChange F f) := by
  apply DescentDatum.hom_ext
  rw [DescentDatum.comp_toLinearMap, DescentDatum.comp_toLinearMap]
  exact baseChangeDualHom_naturality F f

/-- Evaluation form of naturality for a dualized morphism out of a dual object:
after applying the inverse double-dual evaluation for `M`, pairing with a
base-changed functional agrees with pairing the source functional against the
base-changed original morphism. -/
lemma baseChangeDualLinearEquiv_dual_eval_symm_apply (M : DescentDatum C) {B : DescentDatum C}
    (f : M.dual ⟶ B)
    (x : (B.dual.baseChange F).M) (y : (M.dual.baseChange F).M) :
    (let β : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M y
     β ((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       LinearMap.baseChange D.R₁ (Module.evalEquiv C.R₁ M.M).symm.toLinearMap)
        ((DescentDatum.Hom.baseChange F f.dual).toLinearMap x))) =
    (let α : (B.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv B x
     α ((DescentDatum.Hom.baseChange F f).toLinearMap y)) := by
  rw [F.baseChangeDualLinearEquiv_doubleDual_symm_apply M]
  exact F.baseChangeDualLinearEquiv_dual_apply f x y

end CosimplicialRingHom

end Novikov.Descent.Abstract
