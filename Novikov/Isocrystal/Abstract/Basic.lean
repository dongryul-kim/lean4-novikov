module

public import Novikov.LinearAlgebra.Projective
public import Novikov.LinearAlgebra.Semilinear
import Mathlib.Tactic.Simps.Basic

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
@[simps toRingHom]
def id (C : RingWithAut.{u}) : Hom C C where
  toRingHom := RingHom.id C.R
  intertwines := RingEquivIntertwines.id C.σ

/-- Composition of morphisms of rings with automorphism. -/
@[simps toRingHom]
def comp {C : RingWithAut.{u}} {D : RingWithAut.{v}} {E : RingWithAut.{w}}
    (G : Hom D E) (F : Hom C D) : Hom C E where
  toRingHom := G.toRingHom.comp F.toRingHom
  intertwines := G.intertwines.comp F.intertwines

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
structure SemilinearModule (C : RingWithAut.{u}) extends FiniteProjectiveModule.{u, v} C.R where
  /-- The distinguished semilinear automorphism. -/
  semilinearAut : M ≃ₛₗ[C.σ.toRingHom] M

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
    exact hom_ext f g (LinearMap.ext (congrFun h))

/-- Two raw semilinear-module morphisms are equal when they agree pointwise. -/
lemma ext {M N : SemilinearModule.{u, v} C} {f g : Hom M N}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

instance {M N : SemilinearModule.{u, v} C} : LinearMapClass (Hom M N) C.R M.M N.M where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Pointwise compatibility with the semilinear automorphisms. -/
lemma commute_apply {M N : SemilinearModule.{u, v} C}
    (f : Hom M N) (x : M.M) :
    N.semilinearAut (f x) = f (M.semilinearAut x) :=
  f.commute x

/-- Equivariance also holds for the inverse automorphisms. -/
lemma commute_symm_apply {M N : SemilinearModule.{u, v} C} (f : Hom M N) (x : M.M) :
    N.semilinearAut.symm (f x) = f (M.semilinearAut.symm x) := by
  apply N.semilinearAut.injective
  rw [N.semilinearAut.apply_symm_apply, f.commute_apply, M.semilinearAut.apply_symm_apply]

end Hom

end SemilinearModule
end Novikov.Isocrystal.Abstract
