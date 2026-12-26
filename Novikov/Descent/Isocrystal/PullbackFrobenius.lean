module

public import Novikov.Descent.Abstract.ExtendedRightAction
public import Novikov.Descent.Abstract.RightAction -- shake: keep (right action)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Basic -- shake: keep (real cosimplicial ring)
public import Novikov.Descent.Isocrystal.FaceFrobenius
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (fixed coefficients)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (action on coefficients)
public import Novikov.Series.Frobenius -- shake: keep (one-variable Frobenius)

/-!
# Frobenius on the pullbacks of a real Novikov descent datum

The three coordinate automorphisms form a right action. Its level-three action can be
computed through either the `13` or the `23` face by the abstract cocycle identity.
-/

@[expose] public section

open Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]

/-- The right action scaling the last coordinate at each level. -/
noncomputable def realFrobeniusRightAction : (realC A).RightAction where
  σ₁ := frobeniusRingEquiv (Λ := Λ) (A := A)
  σ₂ := F2Equiv (Λ := Λ) A
  σ₃ := F3Equiv (Λ := Λ) A
  σ₂_fixes_π₁ := F2Equiv_fixes_π₁ (Λ := Λ) A
  σ₂_intertwines_π₂ := F2Equiv_intertwines_π₂ (Λ := Λ) A
  σ₃_fixes_π₁₂ := F3Equiv_fixes_π₁₂ (Λ := Λ) A
  σ₃_intertwines_π₁₃ := F3Equiv_intertwines_π₁₃ (Λ := Λ) A
  σ₃_intertwines_π₂₃ := F3Equiv_intertwines_π₂₃ (Λ := Λ) A

/-- The one-variable Frobenius fixes the coefficient embedding. -/
theorem realFrobeniusRightAction_σ₁_fixes_π₀ :
    RingEquivFixes (realFrobeniusRightAction (Λ := Λ) A).σ₁
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).π₀ :=
  ⟨RingHom.ext fun r => frobenius_algebraMap (Λ := Λ) r⟩

/-- The right action extended to level zero. -/
noncomputable def realFrobeniusExtendedRightAction :
    (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).RightAction where
  toRightAction := realFrobeniusRightAction (Λ := Λ) A
  σ₁_fixes_π₀ := realFrobeniusRightAction_σ₁_fixes_π₀ (Λ := Λ) A

variable (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)

/-- Frobenius on the double overlap. -/
noncomputable def FM2 : π₂s (realC A) M.M ≃ₛₗ[F2 (Λ := Λ) A] π₂s (realC A) M.M :=
  (realFrobeniusRightAction (Λ := Λ) A).action₂ M

lemma FM2_apply (x : π₂s (realC A) M.M) :
    FM2 (Λ := Λ) A M x = M.φ (baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M (M.φ.symm x)) := rfl

/-- Frobenius on the triple overlap, defined through the `13` face. -/
noncomputable def FM3 : ρ₃s (realC A) M.M ≃ₛₗ[F3 (Λ := Λ) A] ρ₃s (realC A) M.M :=
  (realFrobeniusRightAction (Λ := Λ) A).action₃ M

/-- The cocycle lets us compute the same Frobenius through the `23` face. -/
lemma FM3_apply (y : ρ₃s (realC A) M.M) :
    FM3 (Λ := Λ) A M y = pullbackMap₂₃ (realC A) M.M M.φ
      (baseChangeSemilinearSelfEquiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
        (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M.M ((pullbackMap₂₃ (realC A) M.M M.φ).symm y)) :=
  LinearEquiv.congr_fun ((realFrobeniusRightAction (Λ := Λ) A).action₃₁₃_eq_action₃₂₃ M) y

/-- Extension along `π₁₃` intertwines the level-two and level-three Frobenii. -/
lemma π₁₃Star_FM2 (x : π₂s (realC A) M.M) :
    (realC A).π₁₃Star M.M (FM2 (Λ := Λ) A M x) =
      FM3 (Λ := Λ) A M ((realC A).π₁₃Star M.M x) :=
  (realFrobeniusRightAction (Λ := Λ) A).π₁₃Star_action₂ M x

/-- Extension along `π₂₃` intertwines the level-two and level-three Frobenii. -/
lemma π₂₃Star_FM2 (x : π₂s (realC A) M.M) :
    (realC A).π₂₃Star M.M (FM2 (Λ := Λ) A M x) =
      FM3 (Λ := Λ) A M ((realC A).π₂₃Star M.M x) :=
  (realFrobeniusRightAction (Λ := Λ) A).π₂₃Star_action₂ M x

end Novikov.Descent
