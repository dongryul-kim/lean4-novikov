module

import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Frobenius.Coordinate
public import Novikov.Series.Substitute -- shake: keep (substitution coefficients)
import Novikov.Series.Restrict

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
variable (A : Type*) [Semiring A]

/-- If `j` is outside the image of `φ`, scaling the `j`-th coordinate does not
change whether an exponent is the pushforward of an exponent along `φ`. -/
lemma pushExponents_eq_scaleCoordinate_iff_of_not_mem {ι ι' : Type*} [Fintype ι]
    [DecidableEq ι'] {φ : ι → ι'} (j : ι') (hj : ∀ i, φ i ≠ j)
    (g : ι → ↥(⊤ : AddSubgroup ℝ)) (d : ι' → ↥(⊤ : AddSubgroup ℝ)) :
    pushExponents φ g = scaleCoordinate (Λ := Λ) j d ↔ pushExponents φ g = d := by
  let e := scaleCoordinateAddEquiv (Λ := Λ) j
  have hfix : e (pushExponents φ g) = pushExponents φ g := by
    change scaleCoordinate (Λ := Λ) j (pushExponents φ g) = _
    ext k
    by_cases hk : k = j
    · subst k
      simp [scaleCoordinate, pushExponents_eq_zero_of_not_mem g j hj]
    · simp [scaleCoordinate, hk]
  change pushExponents φ g = e d ↔ _
  symm
  rw [← e.injective.eq_iff, hfix]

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

/-- For `Λ > 1`, the fixed points of coordinate Frobenius are exactly the series obtained
by omitting that coordinate. Here `φ` enumerates the remaining coordinates. -/
theorem coordinateFrobenius_eq_self_iff_mem_range_substitute {Λ : ℝ} [Fact (Λ > 1)]
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι'] {φ : ι → ι'}
    (hφ : Function.Injective φ) (k : ι') (hk : ∀ j, (∀ i, φ i ≠ j) ↔ j = k)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι' A) :
    coordinateFrobeniusRingHom (Λ := Λ) k x = x ↔ x ∈ Set.range (substitute φ) := by
  constructor
  · intro hx
    let e : ι ↪ ι' := ⟨φ, hφ⟩
    refine ⟨restrictVariables e x, ?_⟩
    ext d
    by_cases hd : d k = 0
    · apply substitute_restrictVariables_apply e x d
      intro j hj
      rw [(hk j).mp hj, hd]
    · rw [substitute_apply_singleton_compl hφ k hk, ite_eq_right hd]
      exact (coordinateFrobenius_fixed_vanish (Λ := Λ) k x.isNovikovSeries
        (DFunLike.congr_fun hx) hd).symm
  · rintro ⟨y, rfl⟩
    exact RingHom.congr_fun
      (coordinateFrobenius_comp_substitute_of_not_mem (Λ := Λ) A k ((hk k).mpr rfl)) y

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
  change substitute φ f (scaleCoordinate (Λ := Λ) (φ i) d) =
    substitute φ (coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := ι) i f) d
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
      funext k
      simp [scaleCoordinate, hφ.eq_iff]
    exact congrArg f.coeff harg
  · have hs : ¬ ∀ j, (∀ k, φ k ≠ j) → scaleCoordinate (Λ := Λ) (φ i) d j = 0 :=
      fun hs => hd (hcond.mp hs)
    rw [ite_eq_right hs, ite_eq_right hd]

end Novikov
