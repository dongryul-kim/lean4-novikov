module

public import Novikov.Isocrystal.Abstract.BaseChange -- shake: keep (abstract functor)
public import Novikov.Isocrystal.Abstract.RealFixedRing
public import Novikov.Isocrystal.Abstract.Dual -- shake: keep (abstract dual and internal Hom)
public import Novikov.Isocrystal.BaseChange
public import Novikov.Isocrystal.Basic -- shake: keep (concrete specialization)

/-!
# Real Novikov series as abstract semilinear coefficients

The concrete category is the specialization of semilinear modules to real Novikov
series with Frobenius. The conversion functors below are identities; their names
remain available for statements comparing the two presentations.

## Main definitions

* `realNovikovRingWithAut`: real Novikov series with Frobenius.
* `realNovikovExtendedRingWithAut`: the extension from the coefficient ring.
* `realNovikovRingWithAutHom`: the map induced by a coefficient homomorphism.
* `NovikovIsocrystal.toSemilinearModuleFunctor`: conversion to abstract
  semilinear modules.
* `SemilinearModule.toNovikovIsocrystalFunctor`: conversion back to concrete
  Novikov isocrystals.
* `NovikovIsocrystal.semilinearModuleEquivalence`: the resulting equivalence.
-/

@[expose] public section

open CategoryTheory

namespace Novikov

open LinearAlgebra

universe u v w

open Isocrystal.Abstract

namespace NovikovIsocrystal

/-- Regard a concrete Novikov isocrystal as an abstract semilinear module. -/
def toSemilinearModule
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) := M

end NovikovIsocrystal

/-- Regard a concrete isocrystal morphism as an abstract semilinear-module
morphism. -/
def Isocrystal.Abstract.SemilinearModule.Hom.toSemilinearModule
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    {M N : NovikovIsocrystal.{u, v} (Λ := Λ) A} (f : M ⟶ N) :
    M.toSemilinearModule ⟶ N.toSemilinearModule := f

namespace NovikovIsocrystal

namespace Hom

export SemilinearModule.Hom (toSemilinearModule)

end Hom

/-- Conversion from concrete Novikov isocrystals to abstract semilinear
modules. -/
noncomputable def toSemilinearModuleFunctor
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    NovikovIsocrystal.{u, v} (Λ := Λ) A ⥤
      SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) := 𝟭 _

@[simp]
lemma toSemilinearModuleFunctor_obj
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A]
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    (toSemilinearModuleFunctor (Λ := Λ) A).obj M = M.toSemilinearModule :=
  rfl

@[simp]
lemma toSemilinearModuleFunctor_map
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A]
    {M N : NovikovIsocrystal.{u, v} (Λ := Λ) A} (f : M ⟶ N) :
    (toSemilinearModuleFunctor (Λ := Λ) A).map f = f.toSemilinearModule :=
  rfl

end NovikovIsocrystal

namespace Isocrystal.Abstract.SemilinearModule

/-- Regard an abstract semilinear module over real Novikov series as a concrete
Novikov isocrystal. -/
def toNovikovIsocrystal
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M : SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)) :
    NovikovIsocrystal.{u, v} (Λ := Λ) A := M

/-- Regard an abstract semilinear morphism over real Novikov series as a
concrete isocrystal morphism. -/
def Hom.toNovikovIsocrystal
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    {M N : SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)}
    (f : M ⟶ N) : M.toNovikovIsocrystal ⟶ N.toNovikovIsocrystal := f

/-- Conversion from abstract semilinear modules over real Novikov series to
concrete Novikov isocrystals. -/
noncomputable def toNovikovIsocrystalFunctor
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) ⥤
      NovikovIsocrystal.{u, v} (Λ := Λ) A := 𝟭 _

@[simp]
lemma toNovikovIsocrystalFunctor_obj
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A]
    (M : SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)) :
    (toNovikovIsocrystalFunctor (Λ := Λ) A).obj M = M.toNovikovIsocrystal :=
  rfl

@[simp]
lemma toNovikovIsocrystalFunctor_map
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A]
    {M N : SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)}
    (f : M ⟶ N) :
    (toNovikovIsocrystalFunctor (Λ := Λ) A).map f = f.toNovikovIsocrystal :=
  rfl

@[simp]
lemma toNovikovIsocrystal_toSemilinearModule
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M : SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)) :
    M.toNovikovIsocrystal.toSemilinearModule = M :=
  rfl

end Isocrystal.Abstract.SemilinearModule

namespace NovikovIsocrystal

/-- Concrete Novikov isocrystals and abstract semilinear modules over real
Novikov series are equivalent categories. -/
noncomputable def semilinearModuleEquivalence
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    NovikovIsocrystal.{u, v} (Λ := Λ) A ≌
      SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) :=
  CategoryTheory.Equivalence.refl

@[simp]
lemma toSemilinearModule_toNovikovIsocrystal
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    M.toSemilinearModule.toNovikovIsocrystal = M :=
  rfl

/-- Conversion to abstract semilinear modules preserves internal Hom. -/
lemma toSemilinearModule_internalHom
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    (M.internalHom N).toSemilinearModule =
      Isocrystal.Abstract.SemilinearModule.internalHom
        M.toSemilinearModule N.toSemilinearModule :=
  rfl

/-- Conversion to abstract semilinear modules preserves duals. -/
lemma toSemilinearModule_dual
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    M.dual.toSemilinearModule =
      Isocrystal.Abstract.SemilinearModule.dual M.toSemilinearModule :=
  rfl

/-- Conversion to abstract semilinear modules preserves coefficient base
change on objects. -/
lemma toSemilinearModule_baseChange
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B)
    (M : NovikovIsocrystal.{u, w} (Λ := Λ) A) :
    (baseChange f M).toSemilinearModule =
      Isocrystal.Abstract.SemilinearModule.baseChange
        (Isocrystal.Abstract.realNovikovRingWithAutHom (Λ := Λ) f)
        M.toSemilinearModule :=
  rfl

/-- Conversion to abstract semilinear modules preserves coefficient base
change on morphisms. -/
lemma Hom.toSemilinearModule_baseChange
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B)
    {M N : NovikovIsocrystal.{u, w} (Λ := Λ) A} (g : M ⟶ N) :
    (baseChangeMap f g).toSemilinearModule =
      Isocrystal.Abstract.SemilinearModule.Hom.baseChange
        (Isocrystal.Abstract.realNovikovRingWithAutHom (Λ := Λ) f)
        g.toSemilinearModule :=
  rfl

/-- Concrete and abstract coefficient base change agree under conversion. -/
noncomputable def baseChangeToSemilinearModuleIso
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    baseChangeFunctor (Λ := Λ) f ⋙
        toSemilinearModuleFunctor (Λ := Λ) B ≅
      toSemilinearModuleFunctor (Λ := Λ) A ⋙
        Isocrystal.Abstract.SemilinearModule.baseChangeFunctor
          (Isocrystal.Abstract.realNovikovRingWithAutHom (Λ := Λ) f) :=
  NatIso.ofComponents (fun _ => Iso.refl _)

end NovikovIsocrystal

end Novikov
