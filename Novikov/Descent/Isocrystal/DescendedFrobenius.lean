module

public import Novikov.Descent.Isocrystal.PullbackFrobenius
public import Novikov.Descent.Abstract.RightAction -- shake: keep (direct API dependency)
public import Novikov.Descent.Basic -- shake: keep (direct API dependency)
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (direct API dependency)
public import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)

/-!
# Frobenius descended to real Novikov descent modules

The second-face unit is injective, and its image on flat modules is the equalizer of the
last two faces. These two facts allow us to specialize the abstract descended right action
to the coordinate Frobenius on real Novikov series.
-/

@[expose] public section

open Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- The canonical second-face unit map for the real Novikov cosimplicial ring is injective. -/
theorem realEffectiveSecondFace (A : Type*) [CommRing A] :
    CosimplicialRing.EffectiveSecondFace (realC A) :=
  ⟨fun M _ _ => oneTmulπ₂_injective (A := A) M⟩

/-- On flat modules the second-face unit identifies the module with the face equalizer. -/
theorem realEffectiveSecondFaceEqualizer (A : Type*) [CommRing A] :
    CosimplicialRing.EffectiveSecondFaceEqualizer (realC A) (realEffectiveSecondFace A) :=
  ⟨fun M _ _ _ x h => pi2_module_equalizer_oneTmul_natExt (A := A) M x h⟩

/-- Frobenius on the underlying module, descended through the second-face equalizer. -/
noncomputable def descentFrobenius (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    letI : Module (RealNovikovSeries A) M.M := by
      dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
      exact M.instModule
    M.M ≃ₛₗ[frobeniusRingHom (Λ := Λ) (A := A)] M.M :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedAction
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M

/-- The forward map of the descended Frobenius. -/
noncomputable def descentFrobeniusToFun (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) : M.M :=
  descentFrobenius (Λ := Λ) A M m

lemma descentFrobeniusToFun_spec (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m) =
      oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M m) :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedAction_spec
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m

/-- The inverse map of the descended Frobenius. -/
noncomputable def descentFrobeniusInvFun (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) : M.M :=
  (descentFrobenius (Λ := Λ) A M).symm m

lemma descentFrobeniusInvFun_spec (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    (FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m) =
      oneTmulπ₂ (A := A) M.M (descentFrobeniusInvFun (Λ := Λ) A M m) :=
  (realFrobeniusRightAction (Λ := Λ) A).descendedAction_symm_spec
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m

/-- The abstract descended action specializes to the forward Frobenius map. -/
theorem descendedAction_apply_eq_descentFrobeniusToFun
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    (realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m =
      descentFrobeniusToFun (Λ := Λ) A M m := rfl

/-- The abstract inverse action specializes to the inverse Frobenius map. -/
theorem descendedAction_symm_apply_eq_descentFrobeniusInvFun
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    ((realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M).symm m =
      descentFrobeniusInvFun (Λ := Λ) A M m := rfl

/-- The abstract descended action specializes to the descended Frobenius equivalence. -/
theorem descendedAction_eq_descentFrobenius
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M =
      descentFrobenius (Λ := Λ) A M := rfl

end Novikov.Descent
