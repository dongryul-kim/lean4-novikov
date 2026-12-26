module

public import Novikov.Descent.Abstract.RightAction -- shake: keep (descended functor)
public import Novikov.Descent.Basic -- shake: keep (real descent data)
public import Novikov.Descent.Isocrystal.DescendedFrobenius -- shake: keep (descended Frobenius)
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (effectiveness)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (right action)
public import Novikov.Isocrystal.Basic

/-!
# From Novikov descent data to Novikov isocrystals

Specialize the descended-action functor to the coordinate Frobenius on real Novikov series.
-/

@[expose] public section

open CategoryTheory

namespace Novikov.Descent

/-- Functor from Novikov descent data to Novikov isocrystals. -/
noncomputable def descentToIsocrystal {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A] :
    NovikovDescentDatum (⊤ : AddSubgroup ℝ) A ⥤ NovikovIsocrystal (Λ := Λ) A :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedActionFunctor
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)

end Novikov.Descent
