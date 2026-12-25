module

public import Novikov.Isocrystal.Abstract.RealConstant
public import Novikov.Isocrystal.Abstract.ConstantFullFaithful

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

@[expose] public section

open CategoryTheory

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
    (fun f => constIsocrystalToSemilinearModuleIso_hom_naturality f)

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
