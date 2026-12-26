module

public import Novikov.Descent.Abstract.RightAction -- shake: keep (descended functor)
public import Novikov.Descent.Isocrystal.DescendedFrobenius
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (effectiveness)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (right action)
public import Novikov.Isocrystal.Basic
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension)

/-!
# From Novikov descent data to Novikov isocrystals

Specialize the descended-action functor to the coordinate Frobenius on real Novikov series.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]

lemma baseChangeMap_π₂_oneTmulπ₂ {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) (m : M.M) :
    baseChangeMap (realC A).π₂ f.toLinearMap (oneTmulπ₂ (A := A) M.M m) =
      oneTmulπ₂ (A := A) N.M (f.toLinearMap m) :=
  baseChangeMap_π₂_oneTmulπ₂_linear A f.toLinearMap m

lemma descentHom_baseChangeMap_π₂_FM2 {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) (x : π₂s (realC A) M.M) :
    baseChangeMap (realC A).π₂ f.toLinearMap (FM2 (Λ := Λ) A M x) =
      FM2 (Λ := Λ) A N (baseChangeMap (realC A).π₂ f.toLinearMap x) :=
  (realFrobeniusRightAction (Λ := Λ) A).action₂_naturality f x

/-- The isocrystal carried by a real Novikov descent datum. -/
noncomputable def descentToIsocrystalObj (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    NovikovIsocrystal (Λ := Λ) A :=
  ((realFrobeniusRightAction (Λ := Λ) A).descendedActionFunctor
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)).obj M

/-- A descent morphism intertwines the descended Frobenii. -/
noncomputable def descentToIsocrystalMap {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) : descentToIsocrystalObj (Λ := Λ) A M ⟶ descentToIsocrystalObj (Λ := Λ) A N :=
  ((realFrobeniusRightAction (Λ := Λ) A).descendedActionFunctor
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)).map f

/-- Functor from Novikov descent data to Novikov isocrystals. -/
noncomputable def descentToIsocrystal :
    NovikovDescentDatum (⊤ : AddSubgroup ℝ) A ⥤ NovikovIsocrystal (Λ := Λ) A :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedActionFunctor
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)

end Novikov.Descent
