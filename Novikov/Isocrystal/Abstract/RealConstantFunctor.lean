import Novikov.Isocrystal.Abstract.RealConstant
import Novikov.Isocrystal.Abstract.ConstantFullFaithful

/-!
# Constant-functor comparison for real Novikov series

This file upgrades the objectwise concrete/generic constant comparison to a
natural isomorphism and transfers the generic fixed-ring full-faithfulness
theorem back to the existing concrete constant-isocrystal functor.

## Main definitions

* `realNovikovConstantSemilinearModuleFunctorFullyFaithful`: generic constant
  full faithfulness specialized to real Novikov series.
* `NovikovIsocrystal.vectToNovIsocToSemilinearModuleIso`: the natural constant
  comparison.
* `NovikovIsocrystal.vectToNovIsoc.fullyFaithfulViaSemilinear`: concrete full
  faithfulness recovered from the generic theorem, identified with the existing
  proof-owning structure by
  `NovikovIsocrystal.vectToNovIsoc_fullyFaithfulViaSemilinear_eq`.
-/

open CategoryTheory TensorProduct

namespace Novikov

open Miscellany

universe u v

namespace Isocrystal.Abstract

/-- The generic constant semilinear-module functor for real Novikov series is
fully faithful. -/
noncomputable def realNovikovConstantSemilinearModuleFunctorFullyFaithful
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    (constantSemilinearModuleFunctor
      (realNovikovExtendedRingWithAut (Λ := Λ) A) :
        FiniteProjectiveModule.{u, v} A ⥤
          SemilinearModule.{u, max u v}
            (realNovikovRingWithAut (Λ := Λ) A)).FullyFaithful :=
  constantSemilinearModuleFunctor.fullyFaithful
    (realNovikovExtendedRingWithAut (Λ := Λ) A)
    (realNovikovExtendedRingWithAut_isFixedRing A)

end Isocrystal.Abstract

open Isocrystal.Abstract

namespace NovikovIsocrystal

/-- The concrete and generic constant functors agree under the comparison
from Novikov isocrystals to abstract semilinear modules. -/
noncomputable def vectToNovIsocToSemilinearModuleIso
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    vectToNovIsoc.{u, v} (Λ := Λ) (A := A) ⋙
        toSemilinearModuleFunctor (Λ := Λ) A ≅
      Isocrystal.Abstract.constantSemilinearModuleFunctor
        (realNovikovExtendedRingWithAut (Λ := Λ) A) :=
  NatIso.ofComponents
    (fun P => constIsocrystalToSemilinearModuleIso P)
    (fun {P Q} f => by
      let C := realNovikovRingWithAut (Λ := Λ) A
      let NP := Isocrystal.Abstract.constantSemilinearModule
        (realNovikovExtendedRingWithAut (Λ := Λ) A) P
      let NQ := Isocrystal.Abstract.constantSemilinearModule
        (realNovikovExtendedRingWithAut (Λ := Λ) A) Q
      letI : Module C.R NP.M := NP.instModule
      letI : Module C.R NQ.M := NQ.instModule
      let eP := constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) P
      let eQ := constIsocrystalToSemilinearModuleLinearEquiv (Λ := Λ) Q
      let b := LinearMap.baseChange (RealNovikovSeries A)
        (show P.M →ₗ[A] Q.M from f)
      let g := Isocrystal.Abstract.constantSemilinearModuleMap
        (realNovikovExtendedRingWithAut (Λ := Λ) A) f
      let lhs : (RealNovikovSeries A ⊗[A] P.M) →ₗ[RealNovikovSeries A] NQ.M := by
        change (ConstIsocrystal (Λ := Λ) P).M →ₗ[RealNovikovSeries A] NQ.M
        exact eQ.toLinearMap.comp b
      let rhs : (RealNovikovSeries A ⊗[A] P.M) →ₗ[RealNovikovSeries A] NQ.M := by
        change (ConstIsocrystal (Λ := Λ) P).M →ₗ[RealNovikovSeries A] NQ.M
        exact g.toLinearMap.comp eP.toLinearMap
      apply Isocrystal.Abstract.SemilinearModule.Hom.ext
      intro x
      change lhs x = rhs x
      induction x using TensorProduct.induction_on with
      | zero => exact lhs.map_zero.trans rhs.map_zero.symm
      | add x y hx hy => rw [lhs.map_add, rhs.map_add, hx, hy]
      | tmul r p =>
          change eQ (b (r ⊗ₜ[A] p)) = g (eP (r ⊗ₜ[A] p))
          rw [LinearMap.baseChange_tmul,
            constIsocrystalToSemilinearModuleLinearEquiv_tmul,
            constIsocrystalToSemilinearModuleLinearEquiv_tmul,
            Isocrystal.Abstract.constantSemilinearModuleMap_realNovikovConstantTensor])

@[simp]
lemma vectToNovIsocToSemilinearModuleIso_hom_app
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A) :
    (vectToNovIsocToSemilinearModuleIso (Λ := Λ) A).hom.app P =
      (constIsocrystalToSemilinearModuleIso (Λ := Λ) P).hom :=
  rfl

@[simp]
lemma vectToNovIsocToSemilinearModuleIso_inv_app
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A]
    (P : FiniteProjectiveModule.{u, v} A) :
    (vectToNovIsocToSemilinearModuleIso (Λ := Λ) A).inv.app P =
      (constIsocrystalToSemilinearModuleIso (Λ := Λ) P).inv :=
  rfl

/-- The generic fixed-ring theorem recovers full faithfulness of the concrete
constant-isocrystal functor through the comparison equivalence. -/
noncomputable def vectToNovIsoc.fullyFaithfulViaSemilinear
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A] :
    (vectToNovIsoc.{u, v} (Λ := Λ) (A := A)).FullyFaithful := by
  let T := toSemilinearModuleFunctor.{u, max u v} (Λ := Λ) A
  have hcomp :
      (vectToNovIsoc.{u, v} (Λ := Λ) (A := A) ⋙ T).FullyFaithful :=
    (Isocrystal.Abstract.realNovikovConstantSemilinearModuleFunctorFullyFaithful.{u, v}
      (Λ := Λ) A).ofIso
        (vectToNovIsocToSemilinearModuleIso.{u, v} (Λ := Λ) A).symm
  letI : T.Faithful :=
    (semilinearModuleEquivalence.{u, max u v}
      (Λ := Λ) A).fullyFaithfulFunctor.faithful
  exact hcomp.ofCompFaithful

/-- The full-faithfulness structure recovered from the generic semilinear
comparison is the existing proof-owning concrete structure. -/
theorem vectToNovIsoc_fullyFaithfulViaSemilinear_eq
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A] :
    vectToNovIsoc.fullyFaithfulViaSemilinear.{u, v}
        (Λ := Λ) (A := A) = vectToNovIsoc.fullyFaithful :=
  Subsingleton.elim _ _

end NovikovIsocrystal

end Novikov
