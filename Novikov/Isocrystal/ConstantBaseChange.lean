import Novikov.Isocrystal.BaseChange
import Novikov.Isocrystal.Constant
import Novikov.Isocrystal.Equiv -- shake: keep (direct API dependency)
import Novikov.Series.ModuleBaseChange -- shake: keep (direct API dependency)

/-!
# Coefficient base change of constant Novikov isocrystals

This file compares coefficient base change of a constant Novikov isocrystal
with the constant isocrystal attached to the scalar-extended coefficient
module. The carrier comparison is the canonical two-presentation equivalence
from `Novikov.Series.ModuleBaseChange`.

## Main declarations

* `NovikovIsocrystal.constIsocrystalBaseChangeLinearEquiv`: the carrier
  comparison.
* `NovikovIsocrystal.constIsocrystalBaseChangeIso`: the natural comparison of
  the constant and coefficient-base-change functors.
* `NovikovIsocrystal.IsConstant.baseChange`: preservation of constantness under
  coefficient base change.
-/

open CategoryTheory TensorProduct

namespace Novikov

open Miscellany

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]

namespace NovikovIsocrystal

/-- The carrier equivalence between coefficient base change of a constant
isocrystal and the constant isocrystal of the scalar-extended module. -/
noncomputable def constIsocrystalBaseChangeLinearEquiv
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A) :
    (baseChange f (ConstIsocrystal (Λ := Λ) P)).M ≃ₗ[RealNovikovSeries B]
      (ConstIsocrystal (Λ := Λ) (P.baseChange f)).M :=
  coefficientModuleBaseChangeEquiv (ι := Unit) f P

/-- The canonical nested pure tensor in the constant target after coefficient
base change. This facade keeps the scalar structures on the bundled
finite-projective base change opaque. -/
noncomputable def constIsocrystalBaseChangeTensor
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A)
    (s : RealNovikovSeries B) (p : P.M) :
    (ConstIsocrystal (Λ := Λ) (P.baseChange f)).M := by
  letI : Algebra A B := f.toAlgebra
  exact s ⊗ₜ[B] ((1 : B) ⊗ₜ[A] p)

/-- The constant/base-change carrier equivalence on a nested pure tensor. -/
@[simp]
lemma constIsocrystalBaseChangeLinearEquiv_tmul
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A)
    (s : RealNovikovSeries B) (r : RealNovikovSeries A) (p : P.M) :
    constIsocrystalBaseChangeLinearEquiv (Λ := Λ) f P
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra f
       letI : Module (RealNovikovSeries A) (RealNovikovSeries B) :=
        Algebra.toModule
       s ⊗ₜ[RealNovikovSeries A] (r ⊗ₜ[A] p)) =
      constIsocrystalBaseChangeTensor (Λ := Λ) f P
        (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f r * s) p := by
  letI : Algebra A B := f.toAlgebra
  dsimp [constIsocrystalBaseChangeLinearEquiv,
    constIsocrystalBaseChangeTensor, coefficientModuleBaseChangeEquiv]
  change ((mapRingHom f) r * s) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] p) =
    ((mapRingHom f) r * s) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] p)
  rfl

private lemma constIsocrystalBaseChangeLinearEquiv_commute
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A)
    (x : (baseChange f (ConstIsocrystal (Λ := Λ) P)).M) :
    (ConstIsocrystal (Λ := Λ) (P.baseChange f)).F_M
        (constIsocrystalBaseChangeLinearEquiv f P x) =
      constIsocrystalBaseChangeLinearEquiv f P
        ((baseChange f (ConstIsocrystal (Λ := Λ) P)).F_M x) := by
  let R := RealNovikovSeries A
  let S := RealNovikovSeries B
  letI : Algebra R S := realNovikovSeriesAlgebra f
  letI : Module R S := Algebra.toModule
  letI : Algebra A B := f.toAlgebra
  let X := baseChange f (ConstIsocrystal (Λ := Λ) P)
  let Y := ConstIsocrystal (Λ := Λ) (P.baseChange f)
  let e := constIsocrystalBaseChangeLinearEquiv (Λ := Λ) f P
  let lhs : (S ⊗[R] (R ⊗[A] P.M)) →+ Y.M := by
    change X.M →+ Y.M
    exact Y.F_M.toLinearMap.toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom
  let rhs : (S ⊗[R] (R ⊗[A] P.M)) →+ Y.M := by
    change X.M →+ Y.M
    exact e.toLinearMap.toAddMonoidHom.comp X.F_M.toLinearMap.toAddMonoidHom
  change lhs x = rhs x
  suffices h : ∀ z : S ⊗[R] (R ⊗[A] P.M), lhs z = rhs z by
    exact h x
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact lhs.map_zero.trans rhs.map_zero.symm
  | add x y hx hy => rw [lhs.map_add, rhs.map_add, hx, hy]
  | tmul s y =>
      induction y using TensorProduct.induction_on with
      | zero =>
          rw [TensorProduct.tmul_zero, lhs.map_zero, rhs.map_zero]
      | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add, lhs.map_add, rhs.map_add, hy₁, hy₂]
      | tmul r p =>
          change Y.F_M (e (s ⊗ₜ[R] (r ⊗ₜ[A] p))) =
            e (X.F_M (s ⊗ₜ[R] (r ⊗ₜ[A] p)))
          rw [constIsocrystalBaseChangeLinearEquiv_tmul]
          have hF := NovikovIsocrystal.baseChange_F_tmul f
            (ConstIsocrystal (Λ := Λ) P) s (r ⊗ₜ[A] p)
          erw [hF]
          dsimp only [constIsocrystalBaseChangeTensor]
          change (TensorProduct.map
              (frobeniusAlgHom (Λ := Λ) (A := B)).toLinearMap LinearMap.id)
              ((mapRingHom f r * s) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] p)) = _
          rw [TensorProduct.map_tmul, LinearMap.id_apply,
            AlgHom.toLinearMap_apply, map_mul]
          change (frobeniusRingHom (Λ := Λ) (A := B) (mapRingHom f r) *
              frobeniusRingHom (Λ := Λ) (A := B) s) ⊗ₜ[B]
                ((1 : B) ⊗ₜ[A] p) = _
          rw [show frobeniusRingHom (Λ := Λ) (A := B) (mapRingHom f r) =
              mapRingHom f (frobeniusRingHom (Λ := Λ) (A := A) r) from
            RingHom.congr_fun (frobeniusRingHom_comp_baseChange (Λ := Λ) f) r]
          change _ = e
            ((frobeniusRingHom (Λ := Λ) (A := B) s) ⊗ₜ[R]
              ((frobeniusRingHom (Λ := Λ) (A := A) r) ⊗ₜ[A] p))
          rw [constIsocrystalBaseChangeLinearEquiv_tmul]
          rfl

private noncomputable def constIsocrystalBaseChangeIsoApp
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A) :
    baseChange f (ConstIsocrystal (Λ := Λ) P) ≅
      ConstIsocrystal (Λ := Λ) (P.baseChange f) :=
  isoOfLinearEquiv (constIsocrystalBaseChangeLinearEquiv f P)
    (constIsocrystalBaseChangeLinearEquiv_commute f P)

private lemma constIsocrystalBaseChangeIso_naturality
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) {P Q : FiniteProjectiveModule.{u, v} A}
    (φ : P ⟶ Q) :
    baseChangeMap f ((vectToNovIsoc (Λ := Λ) A).map φ) ≫
        (constIsocrystalBaseChangeIsoApp f Q).hom =
      (constIsocrystalBaseChangeIsoApp f P).hom ≫
        (vectToNovIsoc (Λ := Λ) B).map
          ((FiniteProjectiveModule.baseChangeFunctor f).map φ) := by
  apply hom_ext
  let R := RealNovikovSeries A
  let S := RealNovikovSeries B
  letI : Algebra R S := realNovikovSeriesAlgebra f
  letI : Module R S := Algebra.toModule
  letI : Algebra A B := f.toAlgebra
  let XP := baseChange f (ConstIsocrystal (Λ := Λ) P)
  let YQ := ConstIsocrystal (Λ := Λ) (Q.baseChange f)
  let eP := constIsocrystalBaseChangeLinearEquiv (Λ := Λ) f P
  let eQ := constIsocrystalBaseChangeLinearEquiv (Λ := Λ) f Q
  let lhs : (S ⊗[R] (R ⊗[A] P.M)) →+ YQ.M := by
    change XP.M →+ YQ.M
    exact eQ.toLinearMap.toAddMonoidHom.comp
      (baseChangeMap f
        ((vectToNovIsoc (Λ := Λ) A).map φ)).toLinearMap.toAddMonoidHom
  let rhs : (S ⊗[R] (R ⊗[A] P.M)) →+ YQ.M := by
    change XP.M →+ YQ.M
    exact ((vectToNovIsoc (Λ := Λ) B).map
      ((FiniteProjectiveModule.baseChangeFunctor f).map φ)).toLinearMap.toAddMonoidHom.comp
        eP.toLinearMap.toAddMonoidHom
  apply LinearMap.ext
  intro x
  change lhs x = rhs x
  suffices h : ∀ z : S ⊗[R] (R ⊗[A] P.M), lhs z = rhs z by
    exact h x
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact lhs.map_zero.trans rhs.map_zero.symm
  | add x y hx hy => rw [lhs.map_add, rhs.map_add, hx, hy]
  | tmul s y =>
      induction y using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, lhs.map_zero, rhs.map_zero]
      | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add, lhs.map_add, rhs.map_add, hy₁, hy₂]
      | tmul r p =>
          change eQ
              ((baseChangeMap f ((vectToNovIsoc (Λ := Λ) A).map φ))
                (s ⊗ₜ[R] (r ⊗ₜ[A] p))) =
            ((vectToNovIsoc (Λ := Λ) B).map
              ((FiniteProjectiveModule.baseChangeFunctor f).map φ))
                (eP (s ⊗ₜ[R] (r ⊗ₜ[A] p)))
          erw [NovikovIsocrystal.baseChangeMap_tmul]
          change eQ
              (s ⊗ₜ[R] (LinearMap.baseChange R
                (show P.M →ₗ[A] Q.M from φ) (r ⊗ₜ[A] p))) = _
          rw [LinearMap.baseChange_tmul]
          rw [constIsocrystalBaseChangeLinearEquiv_tmul,
            constIsocrystalBaseChangeLinearEquiv_tmul]
          dsimp only [constIsocrystalBaseChangeTensor]
          change _ = LinearMap.baseChange S
            (LinearMap.baseChange B (show P.M →ₗ[A] Q.M from φ))
                (((mapRingHom f) r * s) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] p))
          rw [LinearMap.baseChange_tmul]
          change _ = ((mapRingHom f) r * s) ⊗ₜ[B]
            (LinearMap.baseChange B (show P.M →ₗ[A] Q.M from φ)
              ((1 : B) ⊗ₜ[A] p))
          rw [LinearMap.baseChange_tmul]
          rfl

/-- Coefficient base change of the constant-isocrystal functor agrees naturally
with scalar extension of the coefficient module followed by the constant
functor. -/
noncomputable def constIsocrystalBaseChangeIso
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (vectToNovIsoc.{u, v} (Λ := Λ) (A := A) ⋙ baseChangeFunctor f) ≅
      (FiniteProjectiveModule.baseChangeFunctor f ⋙
        vectToNovIsoc.{u, max u v} (Λ := Λ) (A := B)) :=
  NatIso.ofComponents
    (fun P => constIsocrystalBaseChangeIsoApp f P)
    (fun φ => constIsocrystalBaseChangeIso_naturality f φ)

@[simp]
lemma constIsocrystalBaseChangeIso_hom_toLinearMap
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A) :
    ((constIsocrystalBaseChangeIso (Λ := Λ) f).hom.app P).toLinearMap =
      (constIsocrystalBaseChangeLinearEquiv f P).toLinearMap :=
  rfl

@[simp]
lemma constIsocrystalBaseChangeIso_inv_toLinearMap
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A) :
    ((constIsocrystalBaseChangeIso (Λ := Λ) f).inv.app P).toLinearMap =
      (constIsocrystalBaseChangeLinearEquiv f P).symm.toLinearMap :=
  rfl

/-- The categorical constant/base-change comparison has the canonical carrier
formula on nested pure tensors. -/
lemma constIsocrystalBaseChangeIso_hom_tmul
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A)
    (s : RealNovikovSeries B) (r : RealNovikovSeries A) (p : P.M) :
    (constIsocrystalBaseChangeIso (Λ := Λ) f).hom.app P
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra f
       letI : Module (RealNovikovSeries A) (RealNovikovSeries B) :=
        Algebra.toModule
       s ⊗ₜ[RealNovikovSeries A] (r ⊗ₜ[A] p)) =
      constIsocrystalBaseChangeTensor (Λ := Λ) f P
        (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f r * s) p :=
  constIsocrystalBaseChangeLinearEquiv_tmul f P s r p

/-- Constantness is preserved by coefficient base change. -/
lemma IsConstant.baseChange
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (hM : M.IsConstant) :
    IsConstant.{u, max u v} (Novikov.baseChange f M) := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  refine ⟨P.baseChange f, ⟨?_⟩⟩
  exact (baseChangeFunctor f).mapIso e ≪≫
    (constIsocrystalBaseChangeIso (Λ := Λ) f).app P

end NovikovIsocrystal

end Novikov
