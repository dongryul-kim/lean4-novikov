module

public import Novikov.Descent.Isocrystal.PullbackFrobenius

/-!
# Frobenius descended to real Novikov descent modules

This file uses the second-face equalizer to descend pullback Frobenius to a
semilinear automorphism of the underlying module of a real Novikov descent
datum.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract

namespace Novikov.Descent

section DescentFrobenius

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

/-- The descended Frobenius sends `m` to the unique element whose image under `oneTmulπ₂`
is the result of applying `FM2` to `1 ⊗ m`. -/
noncomputable def descentFrobeniusToFun (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) : M.M :=
  Classical.choose <| pi2_module_equalizer_oneTmul (A := A) M.M
    (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m))
    (FM2_oneTmulπ₂_mem_equalizer (Λ := Λ) A M m)

lemma descentFrobeniusToFun_spec (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m) =
      oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M m) :=
  Classical.choose_spec <| pi2_module_equalizer_oneTmul (A := A) M.M
    (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m))
    (FM2_oneTmulπ₂_mem_equalizer (Λ := Λ) A M m)

/-- The inverse of the descended Frobenius, obtained by descending the inverse of `FM2`
through the second-face equalizer. -/
noncomputable def descentFrobeniusInvFun (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) : M.M :=
  Classical.choose <| pi2_module_equalizer_oneTmul (A := A) M.M
    ((FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m))
    (FM2_symm_oneTmulπ₂_mem_equalizer (Λ := Λ) A M m)

lemma descentFrobeniusInvFun_spec (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    (FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m) =
      oneTmulπ₂ (A := A) M.M (descentFrobeniusInvFun (Λ := Λ) A M m) :=
  Classical.choose_spec <| pi2_module_equalizer_oneTmul (A := A) M.M
    ((FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m))
    (FM2_symm_oneTmulπ₂_mem_equalizer (Λ := Λ) A M m)

private lemma F2_π₂_apply (r : (realC A).R₁) :
    F2 (Λ := Λ) A ((realC A).π₂ r) =
      (realC A).π₂ (frobeniusRingHom (Λ := Λ) (A := A) r) := by
  exact congrFun (congrArg DFunLike.coe (F2_comp_π₂_eq (Λ := Λ) A)) r

/-- The Frobenius `frobeniusEquiv : M.M → M.M` obtained from the equalizer.

Construction:
- For `m : M.M`, consider `(1 : R₂) ⊗ m` in `π₂s M`.
- Apply `FM2` to get an element of `π₂s M`.
- By `face13_FM2` and `face23_FM2`, this element is in the equalizer of `π₁₃^*` and `π₂₃^*`.
- `pi2_module_equalizer_oneTmul` gives a unique preimage in `M.M` — that's `frobeniusEquiv(m)`.
- Prove `frobeniusEquiv` is a `frobeniusRingHom`-semilinear bijection.

The key semilinearity calculation: `frobeniusEquiv (r • m) =
    frobeniusRingHom(r) • frobeniusEquiv(m)`
follows from `FM2` being `F2`-semilinear and `F2_comp_π₂` commuting with the
one-variable Frobenius. -/
noncomputable def descentFrobenius (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    letI : Module (RealNovikovSeries A) M.M := by
      dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
      exact M.instModule
    M.M ≃ₛₗ[frobeniusRingHom (Λ := Λ) (A := A)] M.M := by
  letI : Module (RealNovikovSeries A) M.M := by
    dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
    exact M.instModule
  refine
    { toFun := descentFrobeniusToFun (Λ := Λ) A M
      map_add' := ?_
      map_smul' := ?_
      invFun := descentFrobeniusInvFun (Λ := Λ) A M
      left_inv := ?_
      right_inv := ?_ }
  · -- additivity
    intro m n
    apply oneTmulπ₂_injective (A := A) M.M
    calc
      oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M (m + n)) =
          FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M (m + n)) := by
            rw [← descentFrobeniusToFun_spec]
      _ = FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m + oneTmulπ₂ (A := A) M.M n) := by
            rw [map_add]
      _ = FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m) +
          FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M n) := by
            rw [map_add]
      _ = oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M m) +
          oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M n) := by
            rw [descentFrobeniusToFun_spec, descentFrobeniusToFun_spec]
      _ = oneTmulπ₂ (A := A) M.M
          (descentFrobeniusToFun (Λ := Λ) A M m + descentFrobeniusToFun (Λ := Λ) A M n) := by
            rw [map_add]
  · -- Frobenius semilinearity
    intro r m
    change descentFrobeniusToFun (Λ := Λ) A M ((r : (realC A).R₁) • m) =
      frobeniusRingHom (Λ := Λ) (A := A) (r : (realC A).R₁) •
        descentFrobeniusToFun (Λ := Λ) A M m
    apply oneTmulπ₂_injective (A := A) M.M
    calc
      oneTmulπ₂ (A := A) M.M
          (descentFrobeniusToFun (Λ := Λ) A M ((r : (realC A).R₁) • m)) =
          FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M ((r : (realC A).R₁) • m)) := by
            rw [← descentFrobeniusToFun_spec]
      _ = FM2 (Λ := Λ) A M ((realC A).π₂ (r : (realC A).R₁) • oneTmulπ₂ (A := A) M.M m) := by
            exact congrArg (FM2 (Λ := Λ) A M)
              (oneTmulπ₂_smul (A := A) M.M (r : (realC A).R₁) m)
      _ = F2 (Λ := Λ) A ((realC A).π₂ (r : (realC A).R₁)) •
          FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m) := by
            rw [map_smulₛₗ]
      _ = (realC A).π₂ (frobeniusRingHom (Λ := Λ) (A := A) (r : (realC A).R₁)) •
          oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M m) := by
            erw [F2_π₂_apply (Λ := Λ) A r, descentFrobeniusToFun_spec]
      _ = oneTmulπ₂ (A := A) M.M
          (frobeniusRingHom (Λ := Λ) (A := A) (r : (realC A).R₁) •
            descentFrobeniusToFun (Λ := Λ) A M m) := by
            exact (oneTmulπ₂_smul (A := A) M.M
              (frobeniusRingHom (Λ := Λ) (A := A) (r : (realC A).R₁))
              (descentFrobeniusToFun (Λ := Λ) A M m)).symm
  · -- left inverse
    intro m
    apply oneTmulπ₂_injective (A := A) M.M
    calc
      oneTmulπ₂ (A := A) M.M
          (descentFrobeniusInvFun (Λ := Λ) A M (descentFrobeniusToFun (Λ := Λ) A M m)) =
          (FM2 (Λ := Λ) A M).symm
            (oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M m)) := by
            rw [← descentFrobeniusInvFun_spec]
      _ = (FM2 (Λ := Λ) A M).symm
            (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m)) := by
            rw [← descentFrobeniusToFun_spec]
      _ = oneTmulπ₂ (A := A) M.M m := by simp only [LinearEquiv.symm_apply_apply]
  · -- right inverse
    intro m
    apply oneTmulπ₂_injective (A := A) M.M
    calc
      oneTmulπ₂ (A := A) M.M
          (descentFrobeniusToFun (Λ := Λ) A M (descentFrobeniusInvFun (Λ := Λ) A M m)) =
          FM2 (Λ := Λ) A M
            (oneTmulπ₂ (A := A) M.M (descentFrobeniusInvFun (Λ := Λ) A M m)) := by
            rw [← descentFrobeniusToFun_spec]
      _ = FM2 (Λ := Λ) A M
            ((FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m)) := by
            rw [← descentFrobeniusInvFun_spec]
      _ = oneTmulπ₂ (A := A) M.M m := by simp only [LinearEquiv.apply_symm_apply]

end DescentFrobenius

section EffectiveSecondFace

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

/-- The canonical second-face unit map for the real Novikov
cosimplicial ring is injective. -/
theorem realEffectiveSecondFace (A : Type*) [CommRing A] :
    Abstract.CosimplicialRing.EffectiveSecondFace (realC A) :=
  ⟨by
    intro M _ _
    change Function.Injective (oneTmulπ₂ (A := A) M)
    exact oneTmulπ₂_injective (A := A) M⟩

/-- The flat-module equalizer half of the real Novikov second-face
effectiveness, packaged separately from unit-map injectivity: its
`Module.Flat` binder is the surviving measured kernel boundary, and the split
keeps the production check bounded and the equalizer proof opaque. -/
theorem realEffectiveSecondFaceEqualizer (A : Type*) [CommRing A] :
    Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer (realC A)
      (realEffectiveSecondFace A) :=
  ⟨by
    intro M _ _ _ x h
    exact pi2_module_equalizer_oneTmul_natExt (A := A) M x h⟩

/-- The concrete descended action agrees pointwise with the Frobenius obtained
from the real second-face equalizer. -/
theorem descendedAction_apply_eq_descentFrobeniusToFun
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    (realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m =
      descentFrobeniusToFun (Λ := Λ) A M m := by
  apply oneTmulπ₂_injective (A := A) M.M
  have hspec := (realFrobeniusRightAction (Λ := Λ) A).descendedAction_spec
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m
  change (realFrobeniusRightAction (Λ := Λ) A).action₂ M
      (oneTmulπ₂ (A := A) M.M m) =
    oneTmulπ₂ (A := A) M.M
      ((realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m) at hspec
  calc
    oneTmulπ₂ (A := A) M.M
        ((realFrobeniusRightAction (Λ := Λ) A).descendedAction
          (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m) =
      (realFrobeniusRightAction (Λ := Λ) A).action₂ M
        (oneTmulπ₂ (A := A) M.M m) := hspec.symm
    _ = FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m) := by rfl
    _ = oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M m) :=
      descentFrobeniusToFun_spec (Λ := Λ) A M m

/-- The inverse concrete descended action agrees pointwise with the inverse
Frobenius obtained from the real second-face equalizer. -/
theorem descendedAction_symm_apply_eq_descentFrobeniusInvFun
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    ((realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M).symm m =
      descentFrobeniusInvFun (Λ := Λ) A M m := by
  apply oneTmulπ₂_injective (A := A) M.M
  have hspec := (realFrobeniusRightAction (Λ := Λ) A).descendedAction_symm_spec
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m
  change ((realFrobeniusRightAction (Λ := Λ) A).action₂ M).symm
      (oneTmulπ₂ (A := A) M.M m) =
    oneTmulπ₂ (A := A) M.M
      (((realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M).symm m) at hspec
  calc
    oneTmulπ₂ (A := A) M.M
        (((realFrobeniusRightAction (Λ := Λ) A).descendedAction
          (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M).symm m) =
      ((realFrobeniusRightAction (Λ := Λ) A).action₂ M).symm
        (oneTmulπ₂ (A := A) M.M m) := hspec.symm
    _ = (FM2 (Λ := Λ) A M).symm
        (oneTmulπ₂ (A := A) M.M m) := by rfl
    _ = oneTmulπ₂ (A := A) M.M (descentFrobeniusInvFun (Λ := Λ) A M m) :=
      descentFrobeniusInvFun_spec (Λ := Λ) A M m

/-- The generic descended action at the concrete real Novikov action is the
existing descended Frobenius equivalence. -/
theorem descendedAction_eq_descentFrobenius
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).descendedAction
        (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M =
      descentFrobenius (Λ := Λ) A M := by
  apply LinearEquiv.ext
  intro m
  change (realFrobeniusRightAction (Λ := Λ) A).descendedAction
      (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) M m =
    descentFrobeniusToFun (Λ := Λ) A M m
  exact descendedAction_apply_eq_descentFrobeniusToFun A M m

end EffectiveSecondFace

end Novikov.Descent
