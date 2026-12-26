module

public import Novikov.Descent.Abstract.ExtendedRightAction -- shake: keep (action comparison)
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (scalar extension)
public import Novikov.Descent.Basic -- shake: keep (real descent data)
public import Novikov.Descent.CoefficientMap
public import Novikov.Descent.Isocrystal
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (effectiveness)
public import Novikov.Descent.Isocrystal.DescendedFrobenius -- shake: keep (descended action)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (extended action)
public import Novikov.Isocrystal.BaseChange
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (underlying tensor product)
import Novikov.Series.Basic -- shake: keep (coefficient extensionality)

/-!
# Coefficient base change for descended isocrystals

The coordinate automorphisms commute with coefficient maps, so the abstract base-change
comparison for the descended action applies.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

universe u

variable {Λ : ℝ} [Fact (Λ > 1)] {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- Coefficient extension intertwines the extended action at all three levels. -/
theorem realFrobeniusExtendedRightActionHom :
    ExtendedCosimplicialRing.RightAction.Hom
      (realFrobeniusExtendedRightAction (Λ := Λ) A)
      (realFrobeniusExtendedRightAction (Λ := Λ) B)
      (realExtendedCoeffHom f) where
  σ₁_intertwines_f₁ :=
    (Novikov.Isocrystal.Abstract.realNovikovRingWithAutHom (Λ := Λ) f).intertwines
  σ₂_intertwines_f₂ := ⟨RingHom.ext fun _ => NovikovSeries.ext fun _ => rfl⟩
  σ₃_intertwines_f₃ := ⟨RingHom.ext fun _ => NovikovSeries.ext fun _ => rfl⟩

/-- On the common tensor product, the descended Frobenius after coefficient extension is
Frobenius on the base-changed isocrystal. -/
lemma descentFrobenius_baseChange (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : baseChangeAlong (realCCoeffHom f).f₁ M.M) :
    descentFrobenius (Λ := Λ) B (M.baseChange (realCCoeffHom f)) x =
      (((descentToIsocrystal (Λ := Λ) A).obj M).baseChange f).frobeniusEquiv x :=
  (realFrobeniusExtendedRightActionHom (Λ := Λ) f).descendedAction_baseChange
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B) M x

/-- Formation of the isocrystal commutes naturally with extension of coefficients. -/
noncomputable def descentToIsocrystalBaseChangeNatIso :
    descentToIsocrystal (Λ := Λ) A ⋙ NovikovIsocrystal.baseChangeFunctor f ≅
      baseChangeFunctor (realCCoeffHom f) ⋙ descentToIsocrystal (Λ := Λ) B :=
  ((realFrobeniusExtendedRightActionHom (Λ := Λ) f).descendedActionBaseChangeNatIso
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B)).symm

/-- Objectwise comparison of the two orders of descent and extension of coefficients. -/
noncomputable def descentToIsocrystalBaseChangeIso
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A) :
    ((descentToIsocrystal (Λ := Λ) A).obj M).baseChange f ≅
      (descentToIsocrystal (Λ := Λ) B).obj (M.baseChange (realCCoeffHom f)) :=
  (descentToIsocrystalBaseChangeNatIso (Λ := Λ) f).app M

end Novikov.Descent
