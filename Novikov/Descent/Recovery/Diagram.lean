module

public import Novikov.Descent.Recovery.ModuleEqualizer
public import Novikov.Descent.Abstract.Descent.Basic -- shake: keep (generators)
public import Novikov.Descent.Abstract.Semilinear -- shake: keep (bottom inclusion)
public import Novikov.Descent.Abstract.Descent.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (Frobenius maps)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (units of scalar extension)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (split injections)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (action on coefficients)

/-!
# The recovery diagram

The horizontal inclusions `M.delta` and `M.recoverBottomMap` are semilinear along `π₁`
and `π₁₂`. The left square commutes by the cocycle condition, independently of Frobenius.
For real Novikov descent data, both rows identify the source with the fixed points.
-/

public section

open Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]
variable (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)

lemma delta_injective : Function.Injective M.delta :=
  M.φ.injective.comp (baseChangeUnit_injective_of_comp_eq_id (π₂Retract_comp_π₁ A) M.M)

lemma recoverBottomMap_injective : Function.Injective M.recoverBottomMap :=
  (pullbackMap₂₃ (realC A) M.M M.φ).injective.comp (π₁₂Star_injective A M.M)

/-- The top inclusion takes values in the `FM2`-fixed points. -/
lemma FM2_delta (m : M.M) : FM2 (Λ := Λ) A M (M.delta m) = M.delta m := by
  rw [DescentDatum.delta_apply, FM2_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, baseChangeSemilinearSelfEquiv_tmul, map_one]

/-- Each `FM2`-fixed point has a unique preimage under `delta`. -/
theorem existsUnique_delta_eq_of_fixed (x : π₂s (realC A) M.M) (hx : FM2 (Λ := Λ) A M x = x) :
    ∃! m : M.M, M.delta m = x := by
  rw [FM2_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply] at hx
  obtain ⟨m, hm⟩ := exists_baseChangeUnit_eq_of_fixed (Λ := Λ) A M.M (M.φ.symm x)
    (M.φ.eq_symm_apply.mpr hx)
  exact (delta_injective A M).existsUnique_iff_exists.mpr ⟨m, M.φ.eq_symm_apply.mp hm⟩

/-- The bottom inclusion takes values in the `FM3`-fixed points. -/
lemma FM3_recoverBottomMap (x : π₂s (realC A) M.M) :
    FM3 (Λ := Λ) A M (M.recoverBottomMap x) = M.recoverBottomMap x := by
  rw [FM3, FM3_13_eq_FM3_23, FM3_23_apply]
  exact M.conj_recoverBottomMap (F3Equiv (Λ := Λ) A) (F3Equiv_fixes_π₁₂ (Λ := Λ) A)
    (F3Equiv_fixes_ρ₂ (Λ := Λ) A) x

/-- Each `FM3`-fixed point has a unique preimage under the bottom inclusion. -/
theorem existsUnique_recoverBottomMap_eq_of_fixed (y : ρ₃s (realC A) M.M)
    (hy : FM3 (Λ := Λ) A M y = y) : ∃! x : π₂s (realC A) M.M, M.recoverBottomMap x = y := by
  change DescentDatum (realC A) at M
  let e := pullbackMap₂₃ (realC A) M.M M.φ
  rw [FM3, FM3_13_eq_FM3_23, FM3_23_apply] at hy
  obtain ⟨x, hx⟩ := exists_π₁₂Star_eq_of_fixed (Λ := Λ) A M.M (e.symm y)
    (e.eq_symm_apply.mpr hy)
  exact (recoverBottomMap_injective A M).existsUnique_iff_exists.mpr ⟨x, e.eq_symm_apply.mp hx⟩

/-- The two squares commute and the rows are equalizers of Frobenius and the identity. -/
structure RecoveryDiagram : Prop where
  /-- The left square commutes. -/
  leftSquare : ∀ m : M.M, (realC A).π₁₃Star M.M (M.delta m) = M.recoverBottomMap (M.delta m)
  /-- The right square commutes. -/
  rightSquare : ∀ x : π₂s (realC A) M.M,
    (realC A).π₁₃Star M.M (FM2 (Λ := Λ) A M x) = FM3 (Λ := Λ) A M ((realC A).π₁₃Star M.M x)
  /-- The top inclusion lands in the equalizer. -/
  topMem : ∀ m : M.M, FM2 (Λ := Λ) A M (M.delta m) = M.delta m
  /-- The top inclusion identifies its source with the equalizer. -/
  topEqualizer : ∀ x : π₂s (realC A) M.M, FM2 (Λ := Λ) A M x = x → ∃! m : M.M, M.delta m = x
  /-- The bottom inclusion lands in the equalizer. -/
  bottomMem : ∀ x : π₂s (realC A) M.M,
    FM3 (Λ := Λ) A M (M.recoverBottomMap x) = M.recoverBottomMap x
  /-- The bottom inclusion identifies its source with the equalizer. -/
  bottomEqualizer : ∀ y : ρ₃s (realC A) M.M, FM3 (Λ := Λ) A M y = y →
    ∃! x : π₂s (realC A) M.M, M.recoverBottomMap x = y

/-- **Lemma 4.1.** The recovery diagram of a real Novikov descent datum. -/
theorem recoveryDiagram : RecoveryDiagram (Λ := Λ) A M where
  leftSquare := M.π₁₃Star_delta
  rightSquare := π₁₃Star_FM2 A M
  topMem := FM2_delta A M
  topEqualizer := existsUnique_delta_eq_of_fixed A M
  bottomMem := FM3_recoverBottomMap A M
  bottomEqualizer := existsUnique_recoverBottomMap_eq_of_fixed A M

end Novikov.Descent
