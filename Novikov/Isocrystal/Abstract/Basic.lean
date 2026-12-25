module

public import Novikov.LinearAlgebra.Projective
public import Novikov.LinearAlgebra.Semilinear

/-!
# Abstract isocrystal coefficients

This file defines commutative rings with a distinguished ring automorphism and
compatible morphisms between them. They are the coefficient objects and maps
for abstract semilinear modules.
-/

@[expose] public section

namespace Novikov.Isocrystal.Abstract

open Novikov.LinearAlgebra

universe u v w x

/-- A commutative ring equipped with a distinguished automorphism. -/
structure RingWithAut where
  /-- The underlying commutative ring. -/
  R : Type u
  /-- The commutative-ring structure on the underlying type. -/
  [instCommRing : CommRing R]
  /-- The distinguished ring automorphism. -/
  σ : R ≃+* R

attribute [instance] RingWithAut.instCommRing

namespace RingWithAut

/-- A commutative ring equipped with the identity automorphism. -/
def trivial (R : Type u) [CommRing R] : RingWithAut.{u} where
  R := R
  σ := RingEquiv.refl R

/-- A ring homomorphism intertwining the distinguished automorphisms. -/
@[ext]
structure Hom (C : RingWithAut.{u}) (D : RingWithAut.{v}) where
  /-- The underlying ring homomorphism. -/
  toRingHom : C.R →+* D.R
  /-- Compatibility with the distinguished automorphisms. -/
  intertwines : RingEquivIntertwines C.σ D.σ toRingHom

namespace Hom

/-- The identity morphism of a ring with automorphism. -/
def id (C : RingWithAut.{u}) : Hom C C where
  toRingHom := RingHom.id C.R
  intertwines := RingEquivIntertwines.id C.σ

/-- Composition of morphisms of rings with automorphism. -/
def comp {C : RingWithAut.{u}} {D : RingWithAut.{v}} {E : RingWithAut.{w}}
    (G : Hom D E) (F : Hom C D) : Hom C E where
  toRingHom := G.toRingHom.comp F.toRingHom
  intertwines := G.intertwines.comp F.intertwines

@[simp]
lemma id_toRingHom (C : RingWithAut.{u}) : (id C).toRingHom = RingHom.id C.R := rfl

@[simp]
lemma comp_toRingHom {C : RingWithAut.{u}} {D : RingWithAut.{v}}
    {E : RingWithAut.{w}} (G : Hom D E) (F : Hom C D) :
    (G.comp F).toRingHom = G.toRingHom.comp F.toRingHom := rfl

/-- Pointwise compatibility of a morphism with the distinguished automorphisms. -/
lemma intertwines_apply {C : RingWithAut.{u}} {D : RingWithAut.{v}}
    (F : Hom C D) (r : C.R) :
    D.σ (F.toRingHom r) = F.toRingHom (C.σ r) :=
  F.intertwines.apply r

@[simp]
lemma id_comp {C : RingWithAut.{u}} {D : RingWithAut.{v}} (F : Hom C D) :
    (id D).comp F = F := by
  ext
  rfl

@[simp]
lemma comp_id {C : RingWithAut.{u}} {D : RingWithAut.{v}} (F : Hom C D) :
    F.comp (id C) = F := by
  ext
  rfl

lemma comp_assoc {C : RingWithAut.{u}} {D : RingWithAut.{v}}
    {E : RingWithAut.{w}} {X : RingWithAut.{x}}
    (H : Hom E X) (G : Hom D E) (F : Hom C D) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  ext
  rfl

end Hom
end RingWithAut

/-- A finite-projective module equipped with a semilinear automorphism. -/
structure SemilinearModule (C : RingWithAut.{u}) where
  /-- The underlying module. -/
  M : Type v
  [instAddCommGroup : AddCommGroup M]
  [instModule : Module C.R M]
  [instFinite : Module.Finite C.R M]
  [instProjective : Module.Projective C.R M]
  /-- The distinguished semilinear automorphism. -/
  semilinearAut : M ≃ₛₗ[C.σ.toRingHom] M

attribute [instance] SemilinearModule.instAddCommGroup SemilinearModule.instModule
  SemilinearModule.instFinite SemilinearModule.instProjective

/-- A morphism of semilinear modules is a linear map commuting with the
semilinear automorphisms. -/
structure SemilinearModule.Hom {C : RingWithAut.{u}}
    (M N : SemilinearModule.{u, v} C) where
  /-- The underlying linear map. -/
  toLinearMap : M.M →ₗ[C.R] N.M
  /-- Compatibility with the semilinear automorphisms. -/
  commute : ∀ x : M.M,
    N.semilinearAut (toLinearMap x) = toLinearMap (M.semilinearAut x)

namespace SemilinearModule

variable {C : RingWithAut.{u}}

/-- The finite-projective module underlying a semilinear module. -/
def toFiniteProjectiveModule (M : SemilinearModule.{u, v} C) :
    FiniteProjectiveModule.{u, v} C.R where
  M := M.M

@[simp]
lemma toFiniteProjectiveModule_M (M : SemilinearModule.{u, v} C) :
    M.toFiniteProjectiveModule.M = M.M :=
  rfl

/-- Semilinear-module morphisms are equal when their underlying linear maps are equal. -/
@[ext]
lemma hom_ext {M N : SemilinearModule.{u, v} C} (f g : Hom M N)
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f
  cases g
  congr

namespace Hom

/-- Raw semilinear-module morphisms act on their underlying modules. -/
noncomputable instance funLike (M N : SemilinearModule.{u, v} C) :
    FunLike (Hom M N) M.M N.M where
  coe f := f.toLinearMap
  coe_injective f g h := by
    apply hom_ext
    apply LinearMap.ext
    intro x
    exact congrFun h x

/-- Two raw semilinear-module morphisms are equal when they agree pointwise. -/
lemma ext {M N : SemilinearModule.{u, v} C} {f g : Hom M N}
    (h : ∀ x, f x = g x) : f = g := by
  apply hom_ext
  apply LinearMap.ext
  exact h

/-- Pointwise compatibility with the semilinear automorphisms. -/
lemma commute_apply {M N : SemilinearModule.{u, v} C}
    (f : Hom M N) (x : M.M) :
    N.semilinearAut (f x) = f (M.semilinearAut x) :=
  f.commute x

end Hom


end SemilinearModule
end Novikov.Isocrystal.Abstract
