module

public import Novikov.Descent.Isocrystal.PullbackFrobenius
public import Novikov.Descent.Abstract.Effectiveness -- shake: keep (second-face unit)
public import Novikov.Descent.Abstract.RightAction -- shake: keep (descended action)
public import Novikov.Descent.Basic -- shake: keep (real cosimplicial ring)
public import Novikov.Descent.Isocrystal.FaceEqualizer
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (inverse pairs)

/-!
# Frobenius descended to real Novikov descent modules

The split second-face equalizer identifies the original module with the submodule
preserved by the level-two action.
-/

@[expose] public section

open scoped Novikov.LinearAlgebra

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]
  (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)

/-- Frobenius on the underlying module, descended through the second-face equalizer. -/
noncomputable def descentFrobenius :
    M.M ≃ₛₗ[(realFrobeniusRightAction (Λ := Λ) A).σ₁.toRingHom] M.M :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedAction
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M

lemma descentFrobenius_spec (m : M.M) :
    FM2 (Λ := Λ) A M ((realC A).secondFaceUnit M.M m) =
      (realC A).secondFaceUnit M.M (descentFrobenius (Λ := Λ) A M m) :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedAction_spec
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m

lemma descentFrobenius_symm_spec (m : M.M) :
    (FM2 (Λ := Λ) A M).symm ((realC A).secondFaceUnit M.M m) =
      (realC A).secondFaceUnit M.M ((descentFrobenius (Λ := Λ) A M).symm m) :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedAction_symm_spec
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m

end Novikov.Descent
