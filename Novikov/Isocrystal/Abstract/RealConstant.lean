module

public import Novikov.Isocrystal.Abstract.Basic -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Abstract.Constant -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Abstract.Real
public import Novikov.Isocrystal.Constant
public import Novikov.Miscellany.BaseChange -- shake: keep (direct API dependency)
public import Novikov.Miscellany.Projective -- shake: keep (direct API dependency)
public import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
import Novikov.Miscellany.Semilinear -- shake: keep (direct API dependency)

/-!
# Constant real-Novikov semilinear modules

This file compares concrete constant Novikov isocrystals with generic constant
semilinear modules. The inverse of `baseChangeAlongAlgebraMapEquiv` changes from
coefficientwise scalars to the algebra structure induced by the explicit extension map.

## Main definitions

* `realNovikovConstantTensor`: the canonical pure tensor in a specialized
  generic constant object.
* `NovikovIsocrystal.constIsocrystalToSemilinearModuleIso`: comparison of
  concrete and generic constant objects.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov

open Miscellany

universe u v

namespace Isocrystal.Abstract

@[reducible]
private noncomputable def realNovikovFixedBaseModule
    (A : Type u) [CommRing A] : Module A (RealNovikovSeries A) :=
  (algebraMap A (RealNovikovSeries A)).toAlgebra.toModule

/-- The canonical pure tensor in a generic constant semilinear module for real
Novikov series. -/
@[no_expose]
noncomputable def realNovikovConstantTensor
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    (constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P).M :=
  @TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
    (realNovikovFixedBaseModule A) _ r p

/-- Frobenius acts on the coefficient of the specialized generic constant pure
tensor. -/
lemma realNovikovConstantTensor_semilinearAut
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    (constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P).semilinearAut
        (realNovikovConstantTensor P r p) =
      realNovikovConstantTensor P
        (frobeniusRingHom (Λ := Λ) (A := A) r) p :=
  constantSemilinearModule_semilinearAut_tmul
    (realNovikovExtendedRingWithAut (Λ := Λ) A) P r p

/-- Scalar extension of a coefficient-module map acts on the second factor of
the specialized generic constant pure tensor. -/
@[simp]
lemma constantSemilinearModuleMap_realNovikovConstantTensor
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    {P Q : FiniteProjectiveModule.{u, v} A} (f : P ⟶ Q)
    (r : RealNovikovSeries A) (p : P.M) :
    constantSemilinearModuleMap
        (realNovikovExtendedRingWithAut (Λ := Λ) A) f
        (realNovikovConstantTensor P r p) =
      realNovikovConstantTensor Q r
        ((show P.M →ₗ[A] Q.M from f) p) :=
  constantSemilinearModuleMap_tmul
    (realNovikovExtendedRingWithAut (Λ := Λ) A) f r p

end Isocrystal.Abstract

open Isocrystal.Abstract

namespace NovikovIsocrystal

/-- The carrier equivalence from a concrete constant isocrystal to the generic
constant semilinear module. -/
@[no_expose]
noncomputable def constIsocrystalToSemilinearModuleLinearEquiv
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A) :
    let C := realNovikovRingWithAut (Λ := Λ) A
    let M := (ConstIsocrystal (Λ := Λ) P).toSemilinearModule
    let N := Isocrystal.Abstract.constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P
    letI : Module C.R M.M := M.instModule
    letI : Module C.R N.M := N.instModule
    M.M ≃ₗ[C.R] N.M :=
  (baseChangeAlongAlgebraMapEquiv A (RealNovikovSeries A) P.M).symm

@[simp]
lemma constIsocrystalToSemilinearModuleLinearEquiv_tmul
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P (r ⊗ₜ[A] p) =
      Isocrystal.Abstract.realNovikovConstantTensor P r p :=
  baseChangeAlongAlgebraMapEquiv_symm_tmul A (RealNovikovSeries A) P.M r p

@[simp]
lemma constIsocrystalToSemilinearModuleLinearEquiv_symm_tmul
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    (constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P).symm
        (Isocrystal.Abstract.realNovikovConstantTensor P r p) =
      r ⊗ₜ[A] p :=
  baseChangeAlongAlgebraMapEquiv_tmul A (RealNovikovSeries A) P.M r p

private lemma constIsocrystalToSemilinearModule_action
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (x : (ConstIsocrystal (Λ := Λ) P).M) :
    (Isocrystal.Abstract.constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P).semilinearAut
        (constIsocrystalToSemilinearModuleLinearEquiv P x) =
      constIsocrystalToSemilinearModuleLinearEquiv P
        ((ConstIsocrystal (Λ := Λ) P).frobeniusEquiv x) := by
  let E := realNovikovExtendedRingWithAut (Λ := Λ) A
  let e := baseChangeAlongAlgebraMapEquiv A (RealNovikovSeries A) P.M
  let F := (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap.rTensor P.M
  have h := baseChangeAlongAlgebraMapEquiv_semilinear A E.σ E.fixes P.M (e.symm x)
  exact e.eq_symm_apply.mpr (h.symm.trans (congrArg F (e.apply_symm_apply x)))

/-- A concrete constant isocrystal becomes the generic constant semilinear
module under the comparison equivalence. -/
noncomputable def constIsocrystalToSemilinearModuleIso
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A) :
    (ConstIsocrystal (Λ := Λ) P).toSemilinearModule ≅
      Isocrystal.Abstract.constantSemilinearModule
        (realNovikovExtendedRingWithAut (Λ := Λ) A) P := by
  let C := realNovikovRingWithAut (Λ := Λ) A
  let M := (ConstIsocrystal (Λ := Λ) P).toSemilinearModule
  let N := Isocrystal.Abstract.constantSemilinearModule
    (realNovikovExtendedRingWithAut (Λ := Λ) A) P
  letI : Module C.R M.M := M.instModule
  letI : Module C.R N.M := N.instModule
  let e := constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P
  let hom : Isocrystal.Abstract.SemilinearModule.Hom M N :=
    { toLinearMap := e.toLinearMap
      commute := by exact constIsocrystalToSemilinearModule_action P }
  let inv : Isocrystal.Abstract.SemilinearModule.Hom N M :=
    { toLinearMap := e.symm.toLinearMap
      commute := by
        intro y
        apply e.injective
        calc
          e ((ConstIsocrystal (Λ := Λ) P).frobeniusEquiv (e.symm y)) =
              N.semilinearAut (e (e.symm y)) :=
            (constIsocrystalToSemilinearModule_action P (e.symm y)).symm
          _ = N.semilinearAut y := congrArg _ (e.apply_symm_apply y)
          _ = e (e.symm (N.semilinearAut y)) :=
            (e.apply_symm_apply _).symm }
  refine ⟨hom, inv, ?_, ?_⟩
  · apply Isocrystal.Abstract.SemilinearModule.hom_ext
    apply LinearMap.ext
    exact e.symm_apply_apply
  · apply Isocrystal.Abstract.SemilinearModule.hom_ext
    apply LinearMap.ext
    exact e.apply_symm_apply

/-- The constant-object isomorphism is natural in the coefficient module. -/
lemma constIsocrystalToSemilinearModuleIso_hom_naturality
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    {P Q : FiniteProjectiveModule.{u, v} A} (f : P ⟶ Q) :
    (toSemilinearModuleFunctor (Λ := Λ) A).map ((vectToNovIsoc A).map f) ≫
        (constIsocrystalToSemilinearModuleIso Q).hom =
      (constIsocrystalToSemilinearModuleIso P).hom ≫
        constantSemilinearModuleMap (realNovikovExtendedRingWithAut (Λ := Λ) A) f := by
  apply Isocrystal.Abstract.SemilinearModule.Hom.ext
  intro x
  let R := RealNovikovSeries A
  let eP := baseChangeAlongAlgebraMapEquiv A R P.M
  let eQ := baseChangeAlongAlgebraMapEquiv A R Q.M
  let g : P.M →ₗ[A] Q.M := f
  exact eQ.symm_apply_eq.mpr <|
    (congrArg (g.baseChange R) (eP.apply_symm_apply x).symm).trans
      (baseChangeAlongAlgebraMapEquiv_naturality A R g (eP.symm x))

@[simp]
lemma constIsocrystalToSemilinearModuleIso_hom_apply
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (x : (ConstIsocrystal (Λ := Λ) P).M) :
    (constIsocrystalToSemilinearModuleIso (Λ := Λ) P).hom x =
      constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P x :=
  rfl

@[simp]
lemma constIsocrystalToSemilinearModuleIso_inv_apply
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (x : (Isocrystal.Abstract.constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P).M) :
    (constIsocrystalToSemilinearModuleIso (Λ := Λ) P).inv x =
      (constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P).symm x :=
  rfl

@[simp]
lemma constIsocrystalToSemilinearModuleIso_hom_tmul
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    (constIsocrystalToSemilinearModuleIso (Λ := Λ) P).hom (r ⊗ₜ[A] p) =
      Isocrystal.Abstract.realNovikovConstantTensor P r p := by
  exact constIsocrystalToSemilinearModuleLinearEquiv_tmul (Λ := Λ) P r p

lemma constIsocrystalToSemilinearModuleIso_inv_tmul
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    (constIsocrystalToSemilinearModuleIso (Λ := Λ) P).inv
        (Isocrystal.Abstract.realNovikovConstantTensor P r p) =
      r ⊗ₜ[A] p := by
  rw [constIsocrystalToSemilinearModuleIso_inv_apply,
    constIsocrystalToSemilinearModuleLinearEquiv_symm_tmul]

end NovikovIsocrystal

end Novikov
