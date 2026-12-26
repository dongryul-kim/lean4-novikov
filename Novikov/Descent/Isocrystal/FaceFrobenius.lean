module

public import Novikov.Descent.Basic
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (compatibility laws)
public import Novikov.Series.Frobenius
public import Novikov.Series.Frobenius.Coordinate -- shake: keep (coordinate equivalences)
public import Novikov.Series.Frobenius.Substitute
public import Novikov.Series.Substitute -- shake: keep (face substitutions)

/-!
# Frobenius on the real Novikov face rings

The last-coordinate automorphisms fix faces omitting the last variable and intertwine
Frobenius on the other faces.
-/

@[expose] public section

open Novikov.LinearAlgebra

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]

/-- Frobenius on the second variable of the double overlap. -/
noncomputable def F2Equiv : (realC A).R₂ ≃+* (realC A).R₂ :=
  coordinateFrobeniusRingEquiv (Λ := Λ) (R := A) (1 : Fin 2)

/-- Frobenius on the third variable of the triple overlap. -/
noncomputable def F3Equiv : (realC A).R₃ ≃+* (realC A).R₃ :=
  coordinateFrobeniusRingEquiv (Λ := Λ) (R := A) (2 : Fin 3)

/-- The forward ring map of `F2Equiv`. -/
noncomputable abbrev F2 : (realC A).R₂ →+* (realC A).R₂ :=
  (F2Equiv (Λ := Λ) A).toRingHom

/-- The forward ring map of `F3Equiv`. -/
noncomputable abbrev F3 : (realC A).R₃ →+* (realC A).R₃ :=
  (F3Equiv (Λ := Λ) A).toRingHom

lemma F2Equiv_fixes_π₁ : RingEquivFixes (F2Equiv (Λ := Λ) A) (realC A).π₁ :=
  ⟨coordinateFrobenius_comp_substitute_of_not_mem (Λ := Λ) A
    (φ := fun _ : Unit => (0 : Fin 2)) 1 (by decide)⟩

lemma F2Equiv_intertwines_π₂ :
    RingEquivIntertwines (frobeniusRingEquiv (Λ := Λ) (A := A))
      (F2Equiv (Λ := Λ) A) (realC A).π₂ := by
  have h := coordinateFrobenius_comp_substitute_of_injective (Λ := Λ) A
    (φ := fun _ : Unit => (1 : Fin 2)) (Function.injective_of_subsingleton _) ()
  rw [coordinateFrobeniusRingHom_unit_eq] at h
  exact ⟨h⟩

lemma F3Equiv_fixes_π₁₂ : RingEquivFixes (F3Equiv (Λ := Λ) A) (realC A).π₁₂ :=
  ⟨coordinateFrobenius_comp_substitute_of_not_mem (Λ := Λ) A
    (φ := Fin.castSucc) (2 : Fin 3) (by decide)⟩

lemma F3Equiv_fixes_ρ₂ : RingEquivFixes (F3Equiv (Λ := Λ) A) (realC A).ρ₂ :=
  (realC A).ρ₂_eq_π₁₂_π₂.symm ▸ (F3Equiv_fixes_π₁₂ (Λ := Λ) A).comp (realC A).π₂

lemma F3Equiv_intertwines_π₁₃ :
    RingEquivIntertwines (F2Equiv (Λ := Λ) A) (F3Equiv (Λ := Λ) A) (realC A).π₁₃ :=
  ⟨coordinateFrobenius_comp_substitute_of_injective (Λ := Λ) A
    (φ := Fin.succAbove 1) Fin.succAbove_right_injective (1 : Fin 2)⟩

lemma F3Equiv_intertwines_π₂₃ :
    RingEquivIntertwines (F2Equiv (Λ := Λ) A) (F3Equiv (Λ := Λ) A) (realC A).π₂₃ :=
  ⟨coordinateFrobenius_comp_substitute_of_injective (Λ := Λ) A (Fin.succ_injective 2) 1⟩

end Novikov.Descent
