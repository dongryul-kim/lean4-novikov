module

public import Novikov.Descent.Basic -- shake: keep (face maps)
public import Novikov.Descent.Isocrystal.FaceFrobenius
import Novikov.Series.Frobenius.Substitute -- shake: keep (fixed-coordinate criterion)

/-!
# Frobenius equalizers on the rings of the recovery diagram

Both rows omit the variable scaled by Frobenius. The general fixed-coordinate criterion
identifies their fixed points with the image of the corresponding substitution.
-/

public section

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]

/-- Fixed points of the second-coordinate Frobenius are exactly first-variable series. -/
theorem F2_eq_self_iff_mem_range_π₁ (x : (realC A).R₂) :
    F2 (Λ := Λ) A x = x ↔ x ∈ Set.range (realC A).π₁ :=
  coordinateFrobenius_eq_self_iff_mem_range_substitute (Λ := Λ) A
    (φ := fun _ : Unit => (0 : Fin 2)) (Function.injective_of_subsingleton _) 1 (by decide) x

/-- Fixed points of the third-coordinate Frobenius are exactly series in the first two
variables. -/
theorem F3_eq_self_iff_mem_range_π₁₂ (x : (realC A).R₃) :
    F3 (Λ := Λ) A x = x ↔ x ∈ Set.range (realC A).π₁₂ :=
  coordinateFrobenius_eq_self_iff_mem_range_substitute (Λ := Λ) A
    (Fin.castSucc_injective 2) 2 (by decide) x

end Novikov.Descent
