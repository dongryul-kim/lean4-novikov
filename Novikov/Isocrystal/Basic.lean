module

public import Novikov.Series.Frobenius
public import Novikov.Series.Ring -- shake: keep (direct API dependency)
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Novikov.Miscellany.Projective

/-!
# Novikov isocrystals

This file defines the notion of a Novikov isocrystal and proves basic facts.
A Novikov isocrystal over a ring `A` is a finite projective module over
`RealNovikovSeries A` together with a Frobenius-semilinear bijection.

## Main definitions

* `NovikovIsocrystal (Λ := Λ) A`: the type of Novikov isocrystals over `A`.
* `NovikovIsocrystal.Hom M N`: morphisms commuting with Frobenius.
* `NovikovIsocrystal.toFiniteProjectiveModule`: the underlying finite-projective
  module.
* `NovikovIsocrystal.dual`: the dual isocrystal.
* `NovikovIsocrystal.internalHom`: the internal Hom isocrystal.

## Main results

* `NovikovIsocrystal.hom_ext` and `NovikovIsocrystal.Hom.ext`: linear-map and
  pointwise extensionality for isocrystal morphisms.
* `NovikovIsocrystal.frobenius_fixed_points`: morphisms are the Frobenius-fixed
  points of the internal Hom.
-/

@[expose] public section

open CategoryTheory
open TensorProduct

namespace Novikov
variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]

section Isocrystal
variable {A : Type*} [CommRing A]

/-- A Novikov isocrystal over a ring `A` is a finite projective module over
    `RealNovikovSeries A` together with a Frobenius-semilinear bijection. -/
structure NovikovIsocrystal (A : Type*) [CommRing A] where
  /-- The underlying finite projective module over `RealNovikovSeries A`. -/
  M : Type*
  [instAddCommGroup : AddCommGroup M]
  [instModule : Module (RealNovikovSeries A) M]
  [instFinite : Module.Finite (RealNovikovSeries A) M]
  [instProjective : Module.Projective (RealNovikovSeries A) M]
  /-- The Frobenius-semilinear automorphism of `M`. -/
  frobeniusEquiv : M ≃ₛₗ[@Novikov.frobeniusRingHom Λ hΛ A _] M

attribute [instance] NovikovIsocrystal.instAddCommGroup NovikovIsocrystal.instModule
  NovikovIsocrystal.instFinite NovikovIsocrystal.instProjective

/-- A morphism between Novikov isocrystals is an $A((t))$-linear map that
    commutes with the Frobenius. -/
structure NovikovIsocrystal.Hom (M N : NovikovIsocrystal (Λ := Λ) A) where
  /-- The underlying `RealNovikovSeries A`-linear map. -/
  toLinearMap : M.M →ₗ[RealNovikovSeries A] N.M
  commute_frobenius : ∀ x : M.M, N.frobeniusEquiv (toLinearMap x) = toLinearMap (M.frobeniusEquiv x)

namespace NovikovIsocrystal

/-- The underlying finite-projective module of a Novikov isocrystal. -/
def toFiniteProjectiveModule (M : NovikovIsocrystal (Λ := Λ) A) :
    Novikov.Miscellany.FiniteProjectiveModule (RealNovikovSeries A) where
  M := M.M

@[simp]
lemma toFiniteProjectiveModule_M (M : NovikovIsocrystal (Λ := Λ) A) :
    M.toFiniteProjectiveModule.M = M.M :=
  rfl

/-- Helper to show equality of morphisms. -/
@[ext]
lemma hom_ext {M N : NovikovIsocrystal (Λ := Λ) A} (f g : Hom M N)
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; congr

namespace Hom

/-- Isocrystal morphisms act on their underlying modules. -/
noncomputable instance funLike (M N : NovikovIsocrystal (Λ := Λ) A) :
    FunLike (Hom M N) M.M N.M where
  coe f := f.toLinearMap
  coe_injective f g h := by
    apply hom_ext
    apply LinearMap.ext
    intro x
    exact congrFun h x

/-- Two isocrystal morphisms are equal if they agree pointwise. -/
lemma ext {M N : NovikovIsocrystal (Λ := Λ) A} {f g : Hom M N}
    (h : ∀ x, f x = g x) : f = g := by
  apply hom_ext
  apply LinearMap.ext
  exact h

/-- Pointwise Frobenius compatibility for an isocrystal morphism. -/
@[simp]
lemma commute_frobenius_apply {M N : NovikovIsocrystal (Λ := Λ) A}
    (f : Hom M N) (x : M.M) :
    N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x) :=
  f.commute_frobenius x

end Hom

/-- Category instance for Novikov isocrystals. -/
noncomputable instance : Category (NovikovIsocrystal (Λ := Λ) A) where
  Hom := Hom
  id M := {
    toLinearMap := LinearMap.id
    commute_frobenius := fun _ => rfl
  }
  comp f g := {
    toLinearMap := g.toLinearMap.comp f.toLinearMap
    commute_frobenius := by
      intro x
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [g.commute_frobenius, f.commute_frobenius]
  }
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc f g h := by ext; rfl

/-- Categorical isocrystal morphisms act on their underlying modules without
requiring category-Hom reduction during typeclass search. -/
noncomputable instance homFunLike (M N : NovikovIsocrystal (Λ := Λ) A) :
    FunLike (M ⟶ N) M.M N.M where
  coe f := f.toLinearMap
  coe_injective f g h := by
    apply hom_ext
    apply LinearMap.ext
    intro x
    exact congrFun h x

@[simp]
lemma id_toLinearMap (M : NovikovIsocrystal (Λ := Λ) A) :
    (𝟙 M : Hom M M).toLinearMap = LinearMap.id :=
  rfl

@[simp]
lemma comp_toLinearMap {M N P : NovikovIsocrystal (Λ := Λ) A}
    (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

noncomputable instance (M N : NovikovIsocrystal (Λ := Λ) A) : Zero (M ⟶ N) where
  zero :=
    { toLinearMap := 0,
      commute_frobenius := by
        intro x; simp only [LinearMap.zero_apply, map_zero] }

noncomputable instance (M N : NovikovIsocrystal (Λ := Λ) A) : Add (M ⟶ N) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap,
      commute_frobenius := by
        intro x; simp only [LinearMap.add_apply, map_add,
          f.commute_frobenius, g.commute_frobenius] }

noncomputable instance (M N : NovikovIsocrystal (Λ := Λ) A) : Neg (M ⟶ N) where
  neg f :=
    { toLinearMap := -f.toLinearMap,
      commute_frobenius := by
        intro x; simp only [LinearMap.neg_apply, map_neg, f.commute_frobenius] }

noncomputable instance (M N : NovikovIsocrystal (Λ := Λ) A) : Sub (M ⟶ N) where
  sub f g :=
    { toLinearMap := f.toLinearMap - g.toLinearMap,
      commute_frobenius := by
        intro x; simp only [LinearMap.sub_apply, map_sub,
          f.commute_frobenius, g.commute_frobenius] }

noncomputable instance (M N : NovikovIsocrystal (Λ := Λ) A) : SMul ℕ (M ⟶ N) where
  smul n f :=
    { toLinearMap := n • f.toLinearMap,
      commute_frobenius := by
        intro x; simp only [LinearMap.smul_apply, map_nsmul, f.commute_frobenius] }

noncomputable instance (M N : NovikovIsocrystal (Λ := Λ) A) : SMul ℤ (M ⟶ N) where
  smul n f :=
    { toLinearMap := n • f.toLinearMap,
      commute_frobenius := by
        intro x; simp only [LinearMap.smul_apply, map_zsmul, f.commute_frobenius] }

@[simp]
lemma zero_toLinearMap (M N : NovikovIsocrystal (Λ := Λ) A) :
    (0 : M ⟶ N).toLinearMap = 0 :=
  rfl

@[simp]
lemma add_toLinearMap {M N : NovikovIsocrystal (Λ := Λ) A} (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  rfl

@[simp]
lemma neg_toLinearMap {M N : NovikovIsocrystal (Λ := Λ) A} (f : M ⟶ N) :
    (-f).toLinearMap = -f.toLinearMap :=
  rfl

@[simp]
lemma sub_toLinearMap {M N : NovikovIsocrystal (Λ := Λ) A} (f g : M ⟶ N) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap :=
  rfl

@[simp]
lemma nsmul_toLinearMap {M N : NovikovIsocrystal (Λ := Λ) A}
    (n : ℕ) (f : M ⟶ N) :
    (n • f).toLinearMap = n • f.toLinearMap :=
  rfl

@[simp]
lemma zsmul_toLinearMap {M N : NovikovIsocrystal (Λ := Λ) A}
    (n : ℤ) (f : M ⟶ N) :
    (n • f).toLinearMap = n • f.toLinearMap :=
  rfl

noncomputable instance homGroup (M N : NovikovIsocrystal (Λ := Λ) A) : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f => f.toLinearMap) (fun f g h => by apply hom_ext; exact h)
    (rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Preadditive instance for the category of Novikov isocrystals. -/
noncomputable instance : Preadditive (NovikovIsocrystal (Λ := Λ) A) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ f g h := by apply hom_ext; exact LinearMap.comp_add _ _ _
  comp_add _ _ _ f g h := by apply hom_ext; exact LinearMap.add_comp _ _ _

/-- The dual of a Novikov isocrystal. -/
noncomputable def dual (M : NovikovIsocrystal (Λ := Λ) A) : NovikovIsocrystal (Λ := Λ) A :=
  letI : AddCommGroup M.M := M.instAddCommGroup
  letI : Module (RealNovikovSeries A) M.M := M.instModule
  letI : Module.Finite (RealNovikovSeries A) M.M := M.instFinite
  letI : Module.Projective (RealNovikovSeries A) M.M := M.instProjective
  { M := Module.Dual (RealNovikovSeries A) M.M
    instFinite := inferInstance
    instProjective := inferInstance
    frobeniusEquiv := {
      toFun := fun f => {
        toFun := fun x => (frobeniusRingHom (Λ := Λ) (A := A)) (f (M.frobeniusEquiv.symm x))
        map_add' := by intro x y; rw [map_add, map_add, map_add]
        map_smul' := by
          intro r x
          dsimp
          rw [LinearEquiv.map_smulₛₗ, LinearMap.map_smul]
          simp only [smul_eq_mul, RingHom.map_mul, RingHomInvPair.comp_apply_eq₂]
      }
      invFun := fun g => {
        toFun := fun x => (frobeniusRingHomInv (Λ := Λ) (A := A)) (g (M.frobeniusEquiv x))
        map_add' := by intro x y; rw [map_add, map_add, map_add]
        map_smul' := by
          intro r x
          dsimp
          rw [LinearEquiv.map_smulₛₗ, LinearMap.map_smul]
          simp only [smul_eq_mul, RingHom.map_mul, RingHomInvPair.comp_apply_eq]
      }
      left_inv := by
        intro f; ext x; dsimp
        simp only [LinearEquiv.symm_apply_apply, RingHomInvPair.comp_apply_eq]
      right_inv := by
        intro g; ext x; dsimp
        simp only [LinearEquiv.apply_symm_apply, RingHomInvPair.comp_apply_eq₂]
      map_add' := by
        intro f g; ext x; dsimp
        simp only [map_add]
        rfl
      map_smul' := by
        intro r f; ext x; dsimp
        simp only [map_mul]
        rfl
    }
  }

/-- The internal Hom of two Novikov isocrystals. -/
noncomputable def internalHom (M N : NovikovIsocrystal (Λ := Λ) A) : NovikovIsocrystal (Λ := Λ) A :=
  let R := RealNovikovSeries A
  letI : AddCommGroup M.M := M.instAddCommGroup
  letI : Module R M.M := M.instModule
  letI : Module.Finite R M.M := M.instFinite
  letI : Module.Projective R M.M := M.instProjective
  letI : AddCommGroup N.M := N.instAddCommGroup
  letI : Module R N.M := N.instModule
  letI : Module.Finite R N.M := N.instFinite
  letI : Module.Projective R N.M := N.instProjective
  letI : Module.Finite R (M.M →ₗ[R] N.M) :=
    Novikov.Miscellany.linearMap_finite_projective (R := R) (M := M.M) (N := N.M)
  letI : Module.Projective R (M.M →ₗ[R] N.M) :=
    Novikov.Miscellany.linearMap_projective_projective (R := R) (M := M.M) (N := N.M)
  { M := M.M →ₗ[R] N.M
    instFinite := inferInstance
    instProjective := inferInstance
    frobeniusEquiv := {
      toFun := fun f => {
        toFun := fun x => N.frobeniusEquiv (f (M.frobeniusEquiv.symm x))
        map_add' := by intro x y; simp only [map_add]
        map_smul' := by
          intro r x
          dsimp
          rw [M.frobeniusEquiv.symm.map_smulₛₗ, f.map_smul, N.frobeniusEquiv.map_smulₛₗ]
          simp only [RingHomInvPair.comp_apply_eq₂]
      }
      invFun := fun g => {
        toFun := fun x => N.frobeniusEquiv.symm (g (M.frobeniusEquiv x))
        map_add' := by intro x y; simp only [map_add]
        map_smul' := by
          intro r x
          dsimp
          rw [M.frobeniusEquiv.map_smulₛₗ, g.map_smul, N.frobeniusEquiv.symm.map_smulₛₗ]
          simp only [RingHomInvPair.comp_apply_eq]
      }
      left_inv := by
        intro f; ext x; dsimp
        simp only [LinearEquiv.symm_apply_apply]
      right_inv := by
        intro g; ext x; dsimp
        simp only [LinearEquiv.apply_symm_apply]
      map_add' := by
        intro f g; ext x; dsimp
        simp only [map_add]
      map_smul' := by
        intro r f; ext x; dsimp
        simp only [N.frobeniusEquiv.map_smulₛₗ]
    }
  }

/-- A map between Novikov isocrystals commutes with Frobenius if and only if it is a
    Frobenius fixed point of the internal Hom isocrystal. -/
lemma frobenius_fixed_points (M N : NovikovIsocrystal (Λ := Λ) A)
    (f : M.M →ₗ[RealNovikovSeries A] N.M) :
    (∀ x, N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x)) ↔
      (internalHom M N).frobeniusEquiv f = f := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have h1 := h (M.frobeniusEquiv.symm x)
    rw [LinearEquiv.apply_symm_apply] at h1
    change N.frobeniusEquiv (f (M.frobeniusEquiv.symm x)) = f x
    exact h1
  · intro h x
    have h' := LinearMap.ext_iff.mp h (M.frobeniusEquiv x)
    change N.frobeniusEquiv (f (M.frobeniusEquiv.symm (M.frobeniusEquiv x))) =
        f (M.frobeniusEquiv x) at h'
    rw [LinearEquiv.symm_apply_apply] at h'
    exact h'


end NovikovIsocrystal

end Isocrystal

end Novikov
