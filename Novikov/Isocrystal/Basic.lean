module

public import Novikov.Isocrystal.Abstract.Basic -- shake: keep (coefficient and module API)
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (category and preadditivity)
public import Novikov.Isocrystal.Abstract.Dual
public import Novikov.Series.Frobenius
public import Novikov.Series.Ring -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)

/-!
# Novikov isocrystals

A Novikov isocrystal is a finite projective semilinear module over real Novikov series
with Frobenius. The category, its additive structure, duals and internal Homs are all
specializations of `Isocrystal.Abstract.SemilinearModule`.

The names `frobeniusEquiv` and `commute_frobenius` express the abstract automorphism and
its naturality in the concrete notation. Use `semilinearAut` and `commute` in structure
literals.
-/

@[expose] public section

open CategoryTheory

namespace Novikov

open Isocrystal.Abstract

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]

/-- Real Novikov series with Frobenius as a ring with automorphism. -/
@[reducible]
noncomputable def Isocrystal.Abstract.realNovikovRingWithAut (A : Type u) [CommRing A] :
    RingWithAut.{u} where
  R := RealNovikovSeries A
  σ := frobeniusRingEquiv (Λ := Λ) (A := A)

/-- A finite projective module over `RealNovikovSeries A` with semilinear Frobenius. -/
abbrev NovikovIsocrystal (A : Type u) [CommRing A] :=
  SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)

namespace NovikovIsocrystal

/-- The module underlying a Novikov isocrystal. -/
abbrev M (P : NovikovIsocrystal (Λ := Λ) A) : Type _ := SemilinearModule.M P

/-- Bundle a finite projective module with a Frobenius-semilinear automorphism. -/
abbrev mk (M : Type v) [AddCommGroup M] [Module (RealNovikovSeries A) M]
    [Module.Finite (RealNovikovSeries A) M] [Module.Projective (RealNovikovSeries A) M]
    (frobeniusEquiv : M ≃ₛₗ[frobeniusRingHom (Λ := Λ) (A := A)] M) :
    NovikovIsocrystal (Λ := Λ) A := ⟨M, frobeniusEquiv⟩

variable (M N : NovikovIsocrystal (Λ := Λ) A)

/-- The additive group supplied by the underlying semilinear module. -/
abbrev instAddCommGroup : AddCommGroup M.M := SemilinearModule.instAddCommGroup M

-- The generic instances are indexed by `C.R`. Expose the same instances at the
-- concrete ring head so that typeclass search need not recover `C` from its projection.
instance instModule : Module (RealNovikovSeries A) M.M :=
  SemilinearModule.instModule M

instance instFinite : Module.Finite (RealNovikovSeries A) M.M :=
  SemilinearModule.instFinite M

instance instProjective : Module.Projective (RealNovikovSeries A) M.M :=
  SemilinearModule.instProjective M

/-- The distinguished semilinear automorphism, written over the concrete Frobenius map. -/
abbrev frobeniusEquiv : M.M ≃ₛₗ[frobeniusRingHom (Λ := Λ) (A := A)] M.M :=
  M.semilinearAut

/-- Isocrystal morphisms are the linear maps commuting with Frobenius. -/
abbrev Hom := SemilinearModule.Hom M N

export SemilinearModule (instCategory instPreadditive hom_ext homFunLike
  id_toLinearMap comp_toLinearMap zero_toLinearMap add_toLinearMap neg_toLinearMap
  sub_toLinearMap nsmul_toLinearMap zsmul_toLinearMap homGroup)

/-- The underlying finite-projective module of a Novikov isocrystal. -/
noncomputable def toFiniteProjectiveModule :
    LinearAlgebra.FiniteProjectiveModule (RealNovikovSeries A) :=
  SemilinearModule.toFiniteProjectiveModule M

@[simp]
lemma toFiniteProjectiveModule_M : M.toFiniteProjectiveModule.M = M.M := rfl

/-- The dual of a Novikov isocrystal. -/
noncomputable def dual : NovikovIsocrystal (Λ := Λ) A := SemilinearModule.dual M

/-- The internal Hom with Frobenius acting by conjugation. -/
noncomputable def internalHom : NovikovIsocrystal (Λ := Λ) A :=
  SemilinearModule.internalHom M N

/-- A linear map commutes with Frobenius precisely when it is fixed in the internal Hom. -/
lemma frobenius_fixed_points (f : M.M →ₗ[RealNovikovSeries A] N.M) :
    (∀ x, N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x)) ↔
      (internalHom M N).frobeniusEquiv f = f := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have h1 := h (M.frobeniusEquiv.symm x)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1
  · intro h x
    have h' := LinearMap.ext_iff.mp h (M.frobeniusEquiv x)
    change N.frobeniusEquiv (f (M.frobeniusEquiv.symm (M.frobeniusEquiv x))) =
        f (M.frobeniusEquiv x) at h'
    rw [LinearEquiv.symm_apply_apply] at h'
    exact h'

end NovikovIsocrystal

namespace Isocrystal.Abstract.SemilinearModule.Hom

variable {M N : NovikovIsocrystal (Λ := Λ) A}

/-- The compatibility of an isocrystal morphism with the concrete Frobenius. -/
lemma commute_frobenius (f : Hom M N) (x : M.M) :
    N.frobeniusEquiv (f.toLinearMap x) = f.toLinearMap (M.frobeniusEquiv x) :=
  f.commute x

/-- Pointwise Frobenius compatibility for a categorical isocrystal morphism. -/
@[simp]
lemma commute_frobenius_apply (f : M ⟶ N) (x : M.M) :
    N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x) := f.commute x

end Isocrystal.Abstract.SemilinearModule.Hom

namespace NovikovIsocrystal.Hom

export SemilinearModule.Hom (funLike ext)

variable {M N : NovikovIsocrystal (Λ := Λ) A}

/-- Bundle a Frobenius-compatible linear map as an isocrystal morphism. -/
abbrev mk (toLinearMap : M.M →ₗ[RealNovikovSeries A] N.M)
    (commute_frobenius : ∀ x, N.frobeniusEquiv (toLinearMap x) = toLinearMap (M.frobeniusEquiv x)) :
    Hom M N := ⟨toLinearMap, commute_frobenius⟩

/-- The underlying linear map, over the concrete coefficient ring. -/
abbrev toLinearMap (f : Hom M N) : M.M →ₗ[RealNovikovSeries A] N.M :=
  SemilinearModule.Hom.toLinearMap f

lemma commute_frobenius (f : Hom M N) (x : M.M) :
    N.frobeniusEquiv (f.toLinearMap x) = f.toLinearMap (M.frobeniusEquiv x) := f.commute x

/-- Pointwise Frobenius compatibility for a raw isocrystal morphism. -/
@[simp]
lemma commute_frobenius_apply (f : Hom M N) (x : M.M) :
    N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x) := f.commute x

end NovikovIsocrystal.Hom

end Novikov
