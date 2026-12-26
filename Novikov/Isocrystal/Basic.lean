module

public import Novikov.Isocrystal.Abstract.Basic -- shake: keep (coefficient and module API)
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (morphisms and isomorphisms)
public import Novikov.Isocrystal.Abstract.Dual
public import Novikov.Series.Frobenius
public import Novikov.Series.Ring -- shake: keep (coefficient action)
public import Novikov.LinearAlgebra.Projective -- shake: keep (underlying module)
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Novikov isocrystals

A Novikov isocrystal is a finite projective semilinear module over real Novikov series
with Frobenius. Use the `SemilinearModule` category, duality and internal Hom APIs directly:
no conversion is needed. The formulas here express the action in Frobenius notation.
-/

@[expose] public section

open CategoryTheory

namespace Novikov

open Isocrystal.Abstract

universe u v w

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]

/-- Real Novikov series with Frobenius as a ring with automorphism. -/
noncomputable abbrev Isocrystal.Abstract.realNovikovRingWithAut (A : Type u) [CommRing A] :
    RingWithAut.{u} where
  R := RealNovikovSeries A
  σ := frobeniusRingEquiv (Λ := Λ) (A := A)

/-- A finite projective module over `RealNovikovSeries A` with semilinear Frobenius. -/
abbrev NovikovIsocrystal (A : Type u) [CommRing A] :=
  SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A)

namespace NovikovIsocrystal

/-- The module underlying a Novikov isocrystal. -/
abbrev M (P : NovikovIsocrystal (Λ := Λ) A) : Type _ := P.toFiniteProjectiveModule.M

/-- Bundle a finite projective module with a Frobenius-semilinear automorphism. -/
abbrev mk (M : Type v) [AddCommGroup M] [Module (RealNovikovSeries A) M]
    [Module.Finite (RealNovikovSeries A) M] [Module.Projective (RealNovikovSeries A) M]
    (frobeniusEquiv : M ≃ₛₗ[frobeniusRingHom (Λ := Λ) (A := A)] M) :
    NovikovIsocrystal (Λ := Λ) A where
  M := M
  semilinearAut := frobeniusEquiv

variable (M : NovikovIsocrystal.{u, v} (Λ := Λ) A) (N : NovikovIsocrystal.{u, w} (Λ := Λ) A)

-- Expose the inherited instances at the concrete coefficient ring.
instance instModule : Module (RealNovikovSeries A) M.M :=
  M.toFiniteProjectiveModule.instModule

instance instFinite : Module.Finite (RealNovikovSeries A) M.M :=
  M.toFiniteProjectiveModule.instFinite

instance instProjective : Module.Projective (RealNovikovSeries A) M.M :=
  M.toFiniteProjectiveModule.instProjective

/-- The distinguished semilinear automorphism, written over the concrete Frobenius map. -/
abbrev frobeniusEquiv : M.M ≃ₛₗ[frobeniusRingHom (Λ := Λ) (A := A)] M.M :=
  M.semilinearAut

export SemilinearModule (hom_ext isoOfLinearEquiv isoToLinearEquiv)

/-- Morphisms of isocrystals are the linear maps commuting with Frobenius. -/
abbrev Hom (M N : NovikovIsocrystal (Λ := Λ) A) := SemilinearModule.Hom M N

-- Retain the concrete result type for field notation such as `M.dual.frobeniusEquiv`.
/-- The dual isocrystal. -/
noncomputable abbrev dual : NovikovIsocrystal (Λ := Λ) A := SemilinearModule.dual M

/-- The internal Hom, with Frobenius acting by conjugation. -/
noncomputable abbrev internalHom : NovikovIsocrystal (Λ := Λ) A := SemilinearModule.internalHom M N

/-- A linear map intertwines Frobenius exactly when it is fixed in the internal Hom. -/
lemma commute_frobenius_iff (f : M.M →ₗ[RealNovikovSeries A] N.M) :
    (∀ x, N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x)) ↔
      (M.internalHom N).frobeniusEquiv f = f :=
  (SemilinearModule.internalHom_semilinearAut_eq_self_iff M N f).symm

lemma dual_frobeniusEquiv_apply (f : Module.Dual (RealNovikovSeries A) M.M) (x : M.M) :
    (show Module.Dual (RealNovikovSeries A) M.M from M.dual.frobeniusEquiv f) x =
      frobeniusRingHom (Λ := Λ) (f (M.frobeniusEquiv.symm x)) := rfl

lemma dual_frobeniusEquiv_symm_apply (f : Module.Dual (RealNovikovSeries A) M.M) (x : M.M) :
    (show Module.Dual (RealNovikovSeries A) M.M from M.dual.frobeniusEquiv.symm f) x =
      frobeniusRingHomInv (Λ := Λ) (f (M.frobeniusEquiv x)) := rfl

lemma internalHom_frobeniusEquiv_apply (f : M.M →ₗ[RealNovikovSeries A] N.M) (x : M.M) :
    (show M.M →ₗ[RealNovikovSeries A] N.M from (M.internalHom N).frobeniusEquiv f) x =
      N.frobeniusEquiv (f (M.frobeniusEquiv.symm x)) := rfl

lemma internalHom_frobeniusEquiv_symm_apply (f : M.M →ₗ[RealNovikovSeries A] N.M) (x : M.M) :
    (show M.M →ₗ[RealNovikovSeries A] N.M from (M.internalHom N).frobeniusEquiv.symm f) x =
      N.frobeniusEquiv.symm (f (M.frobeniusEquiv x)) := rfl

/-- The rank-one isocrystal with Frobenius `x ↦ c • F(x)`. -/
noncomputable def rankOneTwist (c : Aˣ) : NovikovIsocrystal (Λ := Λ) A :=
  mk (RealNovikovSeries A) <|
    (frobeniusRingEquiv (Λ := Λ) (A := A)).toSemilinearEquiv.trans
      (LinearEquiv.smulOfUnit (Units.map (algebraMap A (RealNovikovSeries A)) c))

@[simp]
lemma rankOneTwist_frobeniusEquiv_apply (c : Aˣ) (x : RealNovikovSeries A) :
    (rankOneTwist (Λ := Λ) c).frobeniusEquiv x =
      algebraMap A (RealNovikovSeries A) (c : A) * frobeniusRingHom (Λ := Λ) x := rfl

end NovikovIsocrystal

namespace Isocrystal.Abstract.SemilinearModule.Hom

variable {M N : NovikovIsocrystal (Λ := Λ) A}

lemma commute_frobenius (f : Hom M N) (x : M.M) :
    N.frobeniusEquiv (f.toLinearMap x) = f.toLinearMap (M.frobeniusEquiv x) := f.commute x

@[simp]
lemma commute_frobenius_apply (f : M ⟶ N) (x : M.M) :
    N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x) := f.commute x

end Isocrystal.Abstract.SemilinearModule.Hom

end Novikov
