module

public import Novikov.Isocrystal.Abstract.Real
public import Novikov.Isocrystal.Constant

/-!
# Constant real-Novikov semilinear modules

This file compares concrete constant Novikov isocrystals with generic constant
semilinear modules. It isolates the unavoidable transport between the global
Novikov algebra instance and the algebra structure induced by the explicit
extension map.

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

@[reducible]
private noncomputable def realNovikovTensorModule
    (A : Type u) [CommRing A] (P : FiniteProjectiveModule.{u, v} A)
    (a : Algebra A (RealNovikovSeries A)) :
    Module (RealNovikovSeries A)
      (@TensorProduct A _ (RealNovikovSeries A) P.M _ _ a.toModule _) := by
  letI : Algebra A (RealNovikovSeries A) := a
  infer_instance

private noncomputable def idTensorRLinearEquiv
    (A : Type u) [CommRing A] (P : FiniteProjectiveModule.{u, v} A)
    (a₁ a₂ : Algebra A (RealNovikovSeries A)) (h : a₁ = a₂) :
    let T₁ := @TensorProduct A _ (RealNovikovSeries A) P.M _ _ a₁.toModule _
    let T₂ := @TensorProduct A _ (RealNovikovSeries A) P.M _ _ a₂.toModule _
    letI : Module (RealNovikovSeries A) T₁ := realNovikovTensorModule A P a₁
    letI : Module (RealNovikovSeries A) T₂ := realNovikovTensorModule A P a₂
    T₁ ≃ₗ[RealNovikovSeries A] T₂ := by
  subst a₂
  exact LinearEquiv.refl _ _

@[simp]
private lemma idTensorRLinearEquiv_tmul
    (A : Type u) [CommRing A] (P : FiniteProjectiveModule.{u, v} A)
    (a₁ a₂ : Algebra A (RealNovikovSeries A)) (h : a₁ = a₂)
    (r : RealNovikovSeries A) (p : P.M) :
    idTensorRLinearEquiv A P a₁ a₂ h
        (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
          a₁.toModule _ r p) =
      (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
        a₂.toModule _ r p) := by
  subst a₂
  rfl

@[simp]
private lemma idTensorRLinearEquiv_symm_tmul
    (A : Type u) [CommRing A] (P : FiniteProjectiveModule.{u, v} A)
    (a₁ a₂ : Algebra A (RealNovikovSeries A)) (h : a₁ = a₂)
    (r : RealNovikovSeries A) (p : P.M) :
    (idTensorRLinearEquiv A P a₁ a₂ h).symm
        (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
          a₂.toModule _ r p) =
      (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
        a₁.toModule _ r p) := by
  subst a₂
  rfl

private noncomputable def constantTensorRLinearEquiv
    (A : Type u) [CommRing A] (P : FiniteProjectiveModule.{u, v} A) :
    let a₁ := Novikov.novikovAlgebra
    let a₂ := (algebraMap A (RealNovikovSeries A)).toAlgebra
    let T₁ := @TensorProduct A _ (RealNovikovSeries A) P.M _ _ a₁.toModule _
    let T₂ := @TensorProduct A _ (RealNovikovSeries A) P.M _ _ a₂.toModule _
    letI : Module (RealNovikovSeries A) T₁ := realNovikovTensorModule A P a₁
    letI : Module (RealNovikovSeries A) T₂ := realNovikovTensorModule A P a₂
    T₁ ≃ₗ[RealNovikovSeries A] T₂ :=
  idTensorRLinearEquiv A P Novikov.novikovAlgebra
    (algebraMap A (RealNovikovSeries A)).toAlgebra toAlgebra_algebraMap.symm

@[simp]
private lemma constantTensorRLinearEquiv_tmul
    (A : Type u) [CommRing A] (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    constantTensorRLinearEquiv A P
        (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
          Novikov.novikovAlgebra.toModule _ r p) =
      (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
        (realNovikovFixedBaseModule A) _ r p) :=
  idTensorRLinearEquiv_tmul A P _ _ _ r p

@[simp]
private lemma constantTensorRLinearEquiv_symm_tmul
    (A : Type u) [CommRing A] (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    (constantTensorRLinearEquiv A P).symm
        (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
          (realNovikovFixedBaseModule A) _ r p) =
      (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
        Novikov.novikovAlgebra.toModule _ r p) :=
  idTensorRLinearEquiv_symm_tmul A P _ _ _ r p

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
    M.M ≃ₗ[C.R] N.M := by
  exact constantTensorRLinearEquiv A P

@[simp]
lemma constIsocrystalToSemilinearModuleLinearEquiv_tmul
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P (r ⊗ₜ[A] p) =
      Isocrystal.Abstract.realNovikovConstantTensor P r p :=
  constantTensorRLinearEquiv_tmul A P r p

@[simp]
lemma constIsocrystalToSemilinearModuleLinearEquiv_symm_tmul
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    (constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P).symm
        (Isocrystal.Abstract.realNovikovConstantTensor P r p) =
      r ⊗ₜ[A] p :=
  constantTensorRLinearEquiv_symm_tmul A P r p

private lemma constIsocrystalToSemilinearModule_action
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A)
    (x : (ConstIsocrystal (Λ := Λ) P).M) :
    (Isocrystal.Abstract.constantSemilinearModule
      (realNovikovExtendedRingWithAut (Λ := Λ) A) P).semilinearAut
        (constIsocrystalToSemilinearModuleLinearEquiv P x) =
      constIsocrystalToSemilinearModuleLinearEquiv P
        ((ConstIsocrystal (Λ := Λ) P).frobeniusEquiv x) := by
  let C := realNovikovRingWithAut (Λ := Λ) A
  let M := ConstIsocrystal (Λ := Λ) P
  let MS := M.toSemilinearModule
  let N := Isocrystal.Abstract.constantSemilinearModule
    (realNovikovExtendedRingWithAut (Λ := Λ) A) P
  let : Module C.R MS.M := MS.instModule
  let : Module C.R N.M := N.instModule
  let e := constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P
  let lhs : (RealNovikovSeries A ⊗[A] P.M) →+ N.M := by
    change M.M →+ N.M
    exact N.semilinearAut.toLinearMap.toAddMonoidHom.comp
      e.toLinearMap.toAddMonoidHom
  let rhs : (RealNovikovSeries A ⊗[A] P.M) →+ N.M := by
    change M.M →+ N.M
    exact e.toLinearMap.toAddMonoidHom.comp
      M.frobeniusEquiv.toLinearMap.toAddMonoidHom
  change lhs x = rhs x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [lhs.map_add, rhs.map_add, hx, hy]
  | tmul r p =>
      change N.semilinearAut (e (r ⊗ₜ[A] p)) = e (M.frobeniusEquiv (r ⊗ₜ[A] p))
      rw [constIsocrystalToSemilinearModuleLinearEquiv_tmul,
        Isocrystal.Abstract.realNovikovConstantTensor_semilinearAut]
      change _ = constIsocrystalToSemilinearModuleLinearEquiv P
        ((frobeniusRingHom (Λ := Λ) (A := A) r) ⊗ₜ[A] p)
      rw [constIsocrystalToSemilinearModuleLinearEquiv_tmul]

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
