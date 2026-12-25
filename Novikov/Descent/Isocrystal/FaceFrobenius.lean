module

public import Novikov.Descent.Basic
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (direct API dependency)
public import Novikov.Series.FrobeniusSubstitute

/-!
# Frobenius on the real Novikov face rings

This file defines the coordinate Frobenius equivalences on the two- and
three-variable real Novikov face rings and records their compatibility with the
cosimplicial structure maps.
-/

@[expose] public section

open Novikov.Miscellany

namespace Novikov.Descent

section FaceFrobenius

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

/-- Frobenius on the second variable of `A((t))((u))`, bundled with its
inverse as a ring equivalence. -/
noncomputable def F2Equiv : (realC A).R₂ ≃+* (realC A).R₂ :=
  coordinateFrobeniusRingEquiv (Λ := Λ) (R := A) (ι := Fin 2) (1 : Fin 2)

/-- Frobenius on the third variable of `A((t))((u))((v))`, bundled with its
inverse as a ring equivalence. -/
noncomputable def F3Equiv : (realC A).R₃ ≃+* (realC A).R₃ :=
  coordinateFrobeniusRingEquiv (Λ := Λ) (R := A) (ι := Fin 3) (2 : Fin 3)

/-- Frobenius on the second variable, as the forward projection of `F2Equiv`. -/
noncomputable abbrev F2 : (realC A).R₂ →+* (realC A).R₂ :=
  (F2Equiv (Λ := Λ) A).toRingHom

/-- Frobenius on the third variable, as the forward projection of `F3Equiv`. -/
noncomputable abbrev F3 : (realC A).R₃ →+* (realC A).R₃ :=
  (F3Equiv (Λ := Λ) A).toRingHom

/-- Inverse to `F2`, as the inverse projection of `F2Equiv`. -/
noncomputable abbrev F2Inv : (realC A).R₂ →+* (realC A).R₂ :=
  (F2Equiv (Λ := Λ) A).symm.toRingHom

/-- Inverse to `F3`, as the inverse projection of `F3Equiv`. -/
noncomputable abbrev F3Inv : (realC A).R₃ →+* (realC A).R₃ :=
  (F3Equiv (Λ := Λ) A).symm.toRingHom

noncomputable instance F2_invPair :
    RingHomInvPair (F2 (Λ := Λ) A) (F2Inv (Λ := Λ) A) := by
  let e := F2Equiv (Λ := Λ) A
  change RingHomInvPair e.toRingHom e.symm.toRingHom
  exact RingHomInvPair.of_ringEquiv e

noncomputable instance F2_invPair_symm :
    RingHomInvPair (F2Inv (Λ := Λ) A) (F2 (Λ := Λ) A) := by
  let e := F2Equiv (Λ := Λ) A
  change RingHomInvPair e.symm.toRingHom e.toRingHom
  exact RingHomInvPair.of_ringEquiv_symm e

noncomputable instance F3_invPair :
    RingHomInvPair (F3 (Λ := Λ) A) (F3Inv (Λ := Λ) A) := by
  let e := F3Equiv (Λ := Λ) A
  change RingHomInvPair e.toRingHom e.symm.toRingHom
  exact RingHomInvPair.of_ringEquiv e

noncomputable instance F3_invPair_symm :
    RingHomInvPair (F3Inv (Λ := Λ) A) (F3 (Λ := Λ) A) := by
  let e := F3Equiv (Λ := Λ) A
  change RingHomInvPair e.symm.toRingHom e.toRingHom
  exact RingHomInvPair.of_ringEquiv_symm e

/-- Compatibility alias for the series-level Frobenius/substitution lemma. -/
alias pushExponents_eq_scaleCoordinate_iff_of_not_mem :=
  Novikov.pushExponents_eq_scaleCoordinate_iff_of_not_mem

/-- Compatibility alias for coordinate Frobenius outside the image of a substitution. -/
alias coordinateFrobenius_comp_substitute_of_not_mem :=
  Novikov.coordinateFrobenius_comp_substitute_of_not_mem

/-- Compatibility alias for coordinate Frobenius along an injective substitution. -/
alias coordinateFrobenius_comp_substitute_of_injective :=
  Novikov.coordinateFrobenius_comp_substitute_of_injective

lemma ρ₁_eq_substitute : (realC A).ρ₁ =
    substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) (fun _ : Unit => (0 : Fin 3)) :=
  RingHom.ext fun f => novikovCosimplicialRing_ρ₁_eq_substitute (⊤ : AddSubgroup ℝ) f

lemma ρ₂_eq_substitute : (realC A).ρ₂ =
    substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) (fun _ : Unit => (1 : Fin 3)) :=
  RingHom.ext fun f => novikovCosimplicialRing_ρ₂_eq_substitute (⊤ : AddSubgroup ℝ) f

lemma π₁_eq_substitute : (realC A).π₁ =
    substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) (fun _ : Unit => (0 : Fin 2)) := by
  rfl

/-- Compatibility: `F2` commutes with `π₁` because coordinate 1 is not hit
by the substitution `Unit → Fin 2` sending `()` to `0`. -/
lemma F2_comp_π₁_eq : (F2 (Λ := Λ) A).comp (realC A).π₁ = (realC A).π₁ := by
  rw [π₁_eq_substitute A]
  have h := coordinateFrobenius_comp_substitute_of_not_mem (Λ := Λ) (A := A)
    (j := (1 : Fin 2)) (hj := by intro i; fin_cases i; decide)
    (φ := fun _ : Unit => (0 : Fin 2))
  change (coordinateFrobeniusRingHom (Λ := Λ) (R := A) (1 : Fin 2)).comp
      (substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) (fun _ : Unit => (0 : Fin 2))) =
    substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) (fun _ : Unit => (0 : Fin 2))
  exact h

lemma F2_comp_π₂_eq :
    (F2 (Λ := Λ) A).comp (realC A).π₂ =
      (realC A).π₂.comp (frobeniusRingHom (Λ := Λ) (A := A)) := by
  have h := coordinateFrobenius_comp_substitute_of_injective (Λ := Λ) (A := A)
    (φ := fun _ : Unit => (1 : Fin 2))
    (hφ := by intro x y _; cases x; cases y; rfl) ()
  rw [Novikov.coordinateFrobeniusRingHom_unit_eq (Λ := Λ) (A := A)] at h
  apply RingHom.ext
  intro f
  exact DFunLike.congr_fun h f

lemma F3_comp_ρ₁_eq : (F3 (Λ := Λ) A).comp (realC A).ρ₁ = (realC A).ρ₁ := by
  rw [ρ₁_eq_substitute A]
  have h := coordinateFrobenius_comp_substitute_of_not_mem (Λ := Λ) (A := A)
    (j := (2 : Fin 3)) (hj := by intro i; fin_cases i; decide)
    (φ := fun _ : Unit => (0 : Fin 3))
  apply RingHom.ext
  intro f
  exact DFunLike.congr_fun h f

lemma F3_comp_ρ₂_eq : (F3 (Λ := Λ) A).comp (realC A).ρ₂ = (realC A).ρ₂ := by
  rw [ρ₂_eq_substitute A]
  have h := coordinateFrobenius_comp_substitute_of_not_mem (Λ := Λ) (A := A)
    (j := (2 : Fin 3)) (hj := by intro i; fin_cases i; decide)
    (φ := fun _ : Unit => (1 : Fin 3))
  apply RingHom.ext
  intro f
  exact DFunLike.congr_fun h f

lemma F3_comp_π₁₂_eq : (F3 (Λ := Λ) A).comp (realC A).π₁₂ = (realC A).π₁₂ := by
  have h := coordinateFrobenius_comp_substitute_of_not_mem (Λ := Λ) (A := A)
    (j := (2 : Fin 3)) (hj := fun i => by fin_cases i <;> decide)
    (φ := Fin.castSucc)
  apply RingHom.ext
  intro f
  exact DFunLike.congr_fun h f

lemma F3_comp_π₁₃_eq :
    (F3 (Λ := Λ) A).comp (realC A).π₁₃ =
      (realC A).π₁₃.comp (F2 (Λ := Λ) A) := by
  have h := coordinateFrobenius_comp_substitute_of_injective (Λ := Λ) (A := A)
    (φ := Fin.succAbove 1) (hφ := Fin.succAbove_right_injective) (1 : Fin 2)
  apply RingHom.ext
  intro f
  exact DFunLike.congr_fun h f

lemma F3_comp_π₂₃_eq :
    (F3 (Λ := Λ) A).comp (realC A).π₂₃ =
      (realC A).π₂₃.comp (F2 (Λ := Λ) A) := by
  have h := coordinateFrobenius_comp_substitute_of_injective (Λ := Λ) (A := A)
    (φ := Fin.succ) (hφ := fun _ _ h => Fin.succ_injective _ h) (1 : Fin 2)
  apply RingHom.ext
  intro f
  exact DFunLike.congr_fun h f

lemma F2Equiv_fixes_π₁ : RingEquivFixes (F2Equiv (Λ := Λ) A) (realC A).π₁ :=
  ⟨F2_comp_π₁_eq (Λ := Λ) A⟩

lemma F2Equiv_intertwines_π₂ :
    RingEquivIntertwines (frobeniusRingEquiv (Λ := Λ) (A := A))
      (F2Equiv (Λ := Λ) A) (realC A).π₂ :=
  ⟨F2_comp_π₂_eq (Λ := Λ) A⟩

lemma F3Equiv_fixes_ρ₁ : RingEquivFixes (F3Equiv (Λ := Λ) A) (realC A).ρ₁ :=
  ⟨F3_comp_ρ₁_eq (Λ := Λ) A⟩

lemma F3Equiv_fixes_ρ₂ : RingEquivFixes (F3Equiv (Λ := Λ) A) (realC A).ρ₂ :=
  ⟨F3_comp_ρ₂_eq (Λ := Λ) A⟩

lemma F3Equiv_fixes_π₁₂ : RingEquivFixes (F3Equiv (Λ := Λ) A) (realC A).π₁₂ :=
  ⟨F3_comp_π₁₂_eq (Λ := Λ) A⟩

lemma F3Equiv_intertwines_π₁₃ :
    RingEquivIntertwines (F2Equiv (Λ := Λ) A) (F3Equiv (Λ := Λ) A) (realC A).π₁₃ :=
  ⟨F3_comp_π₁₃_eq (Λ := Λ) A⟩

lemma F3Equiv_intertwines_π₂₃ :
    RingEquivIntertwines (F2Equiv (Λ := Λ) A) (F3Equiv (Λ := Λ) A) (realC A).π₂₃ :=
  ⟨F3_comp_π₂₃_eq (Λ := Λ) A⟩

lemma F3Inv_comp_π₁₂_eq : (F3Inv (Λ := Λ) A).comp (realC A).π₁₂ = (realC A).π₁₂ :=
  (F3Equiv_fixes_π₁₂ (Λ := Λ) A).symm_comp_eq

lemma F2Inv_comp_π₁_eq : (F2Inv (Λ := Λ) A).comp (realC A).π₁ = (realC A).π₁ :=
  (F2Equiv_fixes_π₁ (Λ := Λ) A).symm_comp_eq

lemma F3Inv_comp_ρ₁_eq : (F3Inv (Λ := Λ) A).comp (realC A).ρ₁ = (realC A).ρ₁ :=
  (F3Equiv_fixes_ρ₁ (Λ := Λ) A).symm_comp_eq

lemma F3Inv_comp_ρ₂_eq : (F3Inv (Λ := Λ) A).comp (realC A).ρ₂ = (realC A).ρ₂ :=
  (F3Equiv_fixes_ρ₂ (Λ := Λ) A).symm_comp_eq

end FaceFrobenius

end Novikov.Descent
