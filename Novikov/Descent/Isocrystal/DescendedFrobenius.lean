import Novikov.Descent.Isocrystal.PullbackFrobenius

/-!
# Frobenius descended to real Novikov descent modules

This file uses the second-face equalizer to descend pullback Frobenius to a
semilinear automorphism of the underlying module of a real Novikov descent
datum.
-/

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract

namespace Novikov.Descent

section DescentFrobenius

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂_1 instAlgebraR₁RealCR₃_1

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

/-- The Frobenius `F_M : M.M → M.M` obtained from the equalizer.

Construction:
- For `m : M.M`, consider `(1 : R₂) ⊗ m` in `π₂s M`.
- Apply `FM2` to get an element of `π₂s M`.
- By `face13_FM2` and `face23_FM2`, this element is in the equalizer of `π₁₃^*` and `π₂₃^*`.
- `pi2_module_equalizer_oneTmul` gives a unique preimage in `M.M` — that's `F_M(m)`.
- Prove `F_M` is a `frobeniusRingHom`-semilinear bijection.

The key semilinearity calculation: `F_M (r • m) = frobeniusRingHom(r) • F_M(m)`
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
            rw [F2_π₂_apply, descentFrobeniusToFun_spec]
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

end Novikov.Descent
