module

public import Novikov.Isocrystal.Abstract.BaseChange
public import Novikov.Isocrystal.Abstract.Constant
public import Novikov.Isocrystal.Abstract.Dual
public import Novikov.Isocrystal.BaseChange

/-!
# Real Novikov series as abstract semilinear coefficients

This file specializes rings with automorphism and abstract semilinear modules to
real Novikov series with Frobenius. It compares the abstract category with the
existing `NovikovIsocrystal` category without changing the concrete
representation or its `M` and `frobeniusEquiv` projections.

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

open Miscellany

universe u v w

namespace Isocrystal.Abstract

/-- Real Novikov series with Frobenius as a ring with automorphism. The
specialization is reducible so coefficient and module instances remain
source-compatible with the existing concrete isocrystal API. -/
@[reducible]
noncomputable def realNovikovRingWithAut
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] : RingWithAut.{u} where
  R := RealNovikovSeries A
  σ := frobeniusRingEquiv (Λ := Λ) (A := A)

/-- Real Novikov series as an extended ring with automorphism over its
coefficient ring. -/
@[reducible]
noncomputable def realNovikovExtendedRingWithAut
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    ExtendedRingWithAut.{u, u} where
  toRingWithAut := realNovikovRingWithAut (Λ := Λ) A
  R₀ := A
  ι := algebraMap A (RealNovikovSeries A)
  fixes := ⟨by
    apply RingHom.ext
    intro a
    exact frobenius_algebraMap (Λ := Λ) a⟩

/-- The coefficient ring is exactly the Frobenius-fixed subring of real Novikov
series. -/
theorem realNovikovExtendedRingWithAut_isFixedRing
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    (realNovikovExtendedRingWithAut (Λ := Λ) A).IsFixedRing := by
  constructor
  · intro a b hab
    apply Novikov.algebraMapNovikov_injective
      (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit)
    exact congrArg Subtype.val hab
  · rintro ⟨r, hr⟩
    change frobenius Λ r = r at hr
    rcases (Novikov.frobenius_fixed_points r).mp hr with ⟨a, ha⟩
    refine ⟨a, Subtype.ext ?_⟩
    exact ha.symm

/-- A coefficient map induces a compatible map of real-Novikov rings with
Frobenius. -/
@[reducible]
noncomputable def realNovikovRingWithAutHom
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    RingWithAut.Hom (realNovikovRingWithAut (Λ := Λ) A)
      (realNovikovRingWithAut (Λ := Λ) B) where
  toRingHom := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f
  intertwines := ⟨frobeniusRingHom_comp_baseChange (Λ := Λ) f⟩

@[simp]
lemma realNovikovRingWithAutHom_toRingHom
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realNovikovRingWithAutHom (Λ := Λ) f).toRingHom =
      mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f :=
  rfl

end Isocrystal.Abstract

open Isocrystal.Abstract

namespace NovikovIsocrystal

/-- Regard a concrete Novikov isocrystal as an abstract semilinear module. -/
@[reducible]
def toSemilinearModule
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) where
  M := M.M
  instAddCommGroup := M.instAddCommGroup
  instModule := M.instModule
  instFinite := M.instFinite
  instProjective := M.instProjective
  semilinearAut := M.frobeniusEquiv

/-- Regard a concrete isocrystal morphism as an abstract semilinear-module
morphism. -/
def Hom.toSemilinearModule
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    {M N : NovikovIsocrystal.{u, v} (Λ := Λ) A} (f : M ⟶ N) :
    M.toSemilinearModule ⟶ N.toSemilinearModule where
  toLinearMap := f.toLinearMap
  commute := f.commute_frobenius

/-- Conversion from concrete Novikov isocrystals to abstract semilinear
modules. -/
noncomputable def toSemilinearModuleFunctor
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    NovikovIsocrystal.{u, v} (Λ := Λ) A ⥤
      SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) where
  obj := toSemilinearModule
  map := Hom.toSemilinearModule
  map_id _ := rfl
  map_comp _ _ := rfl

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
@[reducible]
def toNovikovIsocrystal
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    (M : SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)) :
    NovikovIsocrystal.{u, v} (Λ := Λ) A where
  M := M.M
  instAddCommGroup := M.instAddCommGroup
  instModule := M.instModule
  instFinite := M.instFinite
  instProjective := M.instProjective
  frobeniusEquiv := M.semilinearAut

/-- Regard an abstract semilinear morphism over real Novikov series as a
concrete isocrystal morphism. -/
def Hom.toNovikovIsocrystal
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]
    {M N : SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)}
    (f : M ⟶ N) : M.toNovikovIsocrystal ⟶ N.toNovikovIsocrystal where
  toLinearMap := f.toLinearMap
  commute_frobenius := f.commute

/-- Conversion from abstract semilinear modules over real Novikov series to
concrete Novikov isocrystals. -/
noncomputable def toNovikovIsocrystalFunctor
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) ⥤
      NovikovIsocrystal.{u, v} (Λ := Λ) A where
  obj := toNovikovIsocrystal
  map := Hom.toNovikovIsocrystal
  map_id _ := rfl
  map_comp _ _ := rfl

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
  CategoryTheory.Equivalence.mk
    (toSemilinearModuleFunctor (Λ := Λ) A)
    (Isocrystal.Abstract.SemilinearModule.toNovikovIsocrystalFunctor
      (Λ := Λ) A)
    (NatIso.ofComponents (fun M => Iso.refl M))
    (NatIso.ofComponents (fun M => Iso.refl M))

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
