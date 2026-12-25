module

import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Frobenius
public import Novikov.Series.Substitute
import Mathlib.Tactic.FieldSimp

/-!
# Compatibility of coordinate Frobenius with substitution

This file proves the two generic ways coordinate Frobenius interacts with a
change of variable set. A coordinate omitted by the variable map is fixed after
substitution, while a coordinate in the image of an injective variable map can
be scaled before or after substitution.
-/

public section

namespace Novikov

variable {Λ : ℝ} [Fact (Λ > 0)]
variable (A : Type*) [CommRing A]

/-- If `j` is outside the image of `φ`, scaling the `j`-th coordinate does not
change whether an exponent is the pushforward of an exponent along `φ`. -/
lemma pushExponents_eq_scaleCoordinate_iff_of_not_mem {ι ι' : Type*} [Fintype ι]
    [DecidableEq ι'] {φ : ι → ι'} (j : ι') (hj : ∀ i, φ i ≠ j)
    (g : ι → ↥(⊤ : AddSubgroup ℝ)) (d : ι' → ↥(⊤ : AddSubgroup ℝ)) :
    pushExponents φ g = scaleCoordinate (Λ := Λ) j d ↔ pushExponents φ g = d := by
  constructor
  · intro h
    ext k
    by_cases hk : k = j
    · subst k
      have hpush : pushExponents φ g j = 0 :=
        pushExponents_eq_zero_of_not_mem g j hj
      have hcoord := congr_fun h j
      rw [hpush] at hcoord
      have hreal : (d j : ℝ) / Λ = 0 := by
        simpa [scaleCoordinate] using congrArg Subtype.val hcoord.symm
      have hΛpos' : 0 < Λ := Fact.out
      field_simp [hΛpos'.ne'] at hreal
      have hd0 : (d j : ℝ) = 0 := by simpa using hreal
      rw [hpush]
      exact hd0.symm
    · simpa [scaleCoordinate, hk] using congr_fun h k
  · intro h
    ext k
    by_cases hk : k = j
    · subst k
      have hpush : pushExponents φ g j = 0 :=
        pushExponents_eq_zero_of_not_mem g j hj
      have hdzero : (d j : ℝ) = 0 := by
        rw [← congr_fun h j]
        simp [hpush]
      rw [hpush]
      simp [scaleCoordinate, hdzero]
    · simpa [scaleCoordinate, hk] using congr_fun h k

/-- Coordinate Frobenius in a coordinate omitted by `φ` acts trivially after
substitution along `φ`. -/
lemma coordinateFrobenius_comp_substitute_of_not_mem {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] [DecidableEq ι'] {φ : ι → ι'} (j : ι') (hj : ∀ i, φ i ≠ j) :
    (coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := ι') j).comp
        (substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) φ) =
      substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) φ := by
  apply RingHom.ext
  intro f
  apply NovikovSeries.ext
  intro d
  change (substitute φ f).coeff (scaleCoordinate (Λ := Λ) j d) = (substitute φ f).coeff d
  simp only [substitute, substituteFun]
  apply Finset.sum_congr
  · ext g
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [pushExponents_eq_scaleCoordinate_iff_of_not_mem (Λ := Λ) j hj g d]
  · intro g _
    rfl

/-- For an injective variable map, coordinate Frobenius commutes with
substitution after transporting the chosen coordinate along the map. -/
lemma coordinateFrobenius_comp_substitute_of_injective {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {φ : ι → ι'}
    (hφ : Function.Injective φ) (i : ι) :
    (coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := ι') (φ i)).comp
        (substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) φ) =
      (substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) φ).comp
        (coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := ι) i) := by
  apply RingHom.ext
  intro f
  apply NovikovSeries.ext
  intro d
  change (substitute φ f).coeff (scaleCoordinate (Λ := Λ) (φ i) d) =
    (substitute φ (coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := ι) i f)).coeff d
  rw [substitute_apply_of_injective (A := A) (φ := φ) (hφ := hφ) f
      (scaleCoordinate (Λ := Λ) (φ i) d),
    substitute_apply_of_injective (A := A) (φ := φ) (hφ := hφ)
      (coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := ι) i f) d]
  have hcond :
      (∀ j, (∀ k, φ k ≠ j) → scaleCoordinate (Λ := Λ) (φ i) d j = 0) ↔
        (∀ j, (∀ k, φ k ≠ j) → d j = 0) := by
    constructor
    · intro h j hj
      have hne : j ≠ φ i := fun hji => hj i hji.symm
      simpa [scaleCoordinate, hne] using h j hj
    · intro h j hj
      have hne : j ≠ φ i := fun hji => hj i hji.symm
      simpa [scaleCoordinate, hne] using h j hj
  by_cases hd : ∀ j, (∀ k, φ k ≠ j) → d j = 0
  · have hs : ∀ j, (∀ k, φ k ≠ j) → scaleCoordinate (Λ := Λ) (φ i) d j = 0 :=
      hcond.mpr hd
    rw [ite_eq_left hs, ite_eq_left hd]
    have harg : (fun k => scaleCoordinate (Λ := Λ) (φ i) d (φ k)) =
        scaleCoordinate (Λ := Λ) i (fun k => d (φ k)) := by
      ext k
      by_cases hk : k = i
      · subst k
        simp [scaleCoordinate]
      · have hne : φ k ≠ φ i := fun h => hk (hφ h)
        simp [scaleCoordinate, hk, hne]
    simp [coordinateFrobeniusRingHom_apply, harg]
  · have hs : ¬ ∀ j, (∀ k, φ k ≠ j) → scaleCoordinate (Λ := Λ) (φ i) d j = 0 :=
      fun hs => hd (hcond.mp hs)
    rw [ite_eq_right hs, ite_eq_right hd]

end Novikov
