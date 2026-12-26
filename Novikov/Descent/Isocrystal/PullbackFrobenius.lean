module

public import Novikov.Descent.Abstract.ExtendedRightAction
public import Novikov.Descent.Abstract.RightAction -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.Descent.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Basic -- shake: keep (real cosimplicial ring)
public import Novikov.Descent.Isocrystal.FaceFrobenius
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (fixed coefficients)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (action on coefficients)

/-!
# Frobenius on pullbacks of real Novikov descent data

This file constructs Frobenius on the level-two and level-three pullbacks of a
real Novikov descent datum and proves compatibility with both level-three face
maps. Both face compatibilities specialize the abstract right-action construction.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

section FrobeniusRightAction

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- The coordinate Frobenius automorphisms form one right action on `realC A`:
`σ₁` is the one-variable Frobenius, `σ₂ := F2Equiv`, and `σ₃ := F3Equiv`, with
the five last-vertex face laws supplied by the `F2Equiv`/`F3Equiv` face
compatibility lemmas. -/
noncomputable def realFrobeniusRightAction :
    Novikov.Descent.Abstract.CosimplicialRing.RightAction (realC A) where
  σ₁ := frobeniusRingEquiv (Λ := Λ) (A := A)
  σ₂ := F2Equiv (Λ := Λ) A
  σ₃ := F3Equiv (Λ := Λ) A
  σ₂_fixes_π₁ := F2Equiv_fixes_π₁ (Λ := Λ) A
  σ₂_intertwines_π₂ := F2Equiv_intertwines_π₂ (Λ := Λ) A
  σ₃_fixes_π₁₂ := F3Equiv_fixes_π₁₂ (Λ := Λ) A
  σ₃_intertwines_π₁₃ := F3Equiv_intertwines_π₁₃ (Λ := Λ) A
  σ₃_intertwines_π₂₃ := F3Equiv_intertwines_π₂₃ (Λ := Λ) A

/-- Frobenius on `π₂^* M` (conjugate `id ⊗ F₂` on `π₁^* M` by the descent
cocycle). -/
noncomputable def FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    π₂s (realC A) M.M ≃ₛₗ[F2 (Λ := Λ) (A := A)] π₂s (realC A) M.M :=
  (realFrobeniusRightAction (Λ := Λ) A).action₂ M

/-- Pointwise form of `FM2`. -/
lemma FM2_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    FM2 (Λ := Λ) A M x =
      (((M.φ.symm.trans
        (baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
          (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M)).trans M.φ) x) :=
  rfl

/-- Frobenius on `ρ₃^* M` constructed via `pullbackMap₁₃`. -/
noncomputable def fm3Face13 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    ρ₃s (realC A) M.M ≃ₛₗ[F3 (Λ := Λ) (A := A)] ρ₃s (realC A) M.M :=
  (realFrobeniusRightAction (Λ := Λ) A).action₃₁₃ M

/-- Pointwise form of `fm3Face13`. -/
lemma FM3_13_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (y : ρ₃s (realC A) M.M) :
    fm3Face13 (Λ := Λ) A M y =
      pullbackMap₁₃ (realC A) M.M M.φ
        (baseChangeSemilinearSelfEquiv (realC A).ρ₁ (F3Equiv (Λ := Λ) A)
          (F3Equiv_fixes_ρ₁ (Λ := Λ) A) M.M
          ((pullbackMap₁₃ (realC A) M.M M.φ).symm y)) :=
  (realFrobeniusRightAction (Λ := Λ) A).action₃₁₃_apply M y

/-- Frobenius on `ρ₃^* M` constructed via `pullbackMap₂₃`. -/
noncomputable def fm3Face23 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    ρ₃s (realC A) M.M ≃ₛₗ[F3 (Λ := Λ) (A := A)] ρ₃s (realC A) M.M :=
  (realFrobeniusRightAction (Λ := Λ) A).action₃₂₃ M

/-- Pointwise form of `fm3Face23`. -/
lemma FM3_23_apply (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (y : ρ₃s (realC A) M.M) :
    fm3Face23 (Λ := Λ) A M y =
      pullbackMap₂₃ (realC A) M.M M.φ
        (baseChangeSemilinearSelfEquiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
          (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M.M
          ((pullbackMap₂₃ (realC A) M.M M.φ).symm y)) :=
  (realFrobeniusRightAction (Λ := Λ) A).action₃₂₃_apply M y

lemma FM3_13_eq_FM3_23 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    fm3Face13 (Λ := Λ) A M = fm3Face23 (Λ := Λ) A M :=
  (realFrobeniusRightAction (Λ := Λ) A).action₃₁₃_eq_action₃₂₃ M

/-- Frobenius on `ρ₃^* M`, computed using either level-three face. -/
noncomputable def FM3 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    ρ₃s (realC A) M.M ≃ₛₗ[F3 (Λ := Λ) (A := A)] ρ₃s (realC A) M.M :=
  fm3Face13 (Λ := Λ) A M

/-- The level-one Frobenius in `realFrobeniusRightAction` fixes the
augmentation from the coefficient ring. -/
theorem realFrobeniusRightAction_σ₁_fixes_π₀ :
    RingEquivFixes
      (realFrobeniusRightAction (Λ := Λ) A).σ₁
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).π₀ := by
  change RingEquivFixes (frobeniusRingEquiv (Λ := Λ) (A := A))
    (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A).π₀
  constructor
  apply RingHom.ext
  intro r
  change frobeniusRingEquiv (Λ := Λ) (A := A)
      (algebraMapNovikov (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) r) =
    algebraMapNovikov (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) r
  exact frobenius_algebraMap (Λ := Λ) r

/-- The coordinate Frobenius automorphisms form an extended right action on
`novikovExtendedCosimplicialRing`, with `σ₁` fixing its coefficient embedding. -/
noncomputable def realFrobeniusExtendedRightAction :
    ExtendedCosimplicialRing.RightAction
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A) :=
  { toRightAction := realFrobeniusRightAction (Λ := Λ) A
    σ₁_fixes_π₀ := realFrobeniusRightAction_σ₁_fixes_π₀ (Λ := Λ) A }

/-- The generic level-two action at `realFrobeniusRightAction` is exactly
`FM2`, definitionally. -/
lemma action₂_eq_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₂ M = FM2 (Λ := Λ) A M :=
  rfl

/-- The generic `13` level-three action at `realFrobeniusRightAction` is
exactly `fm3Face13`, definitionally. -/
lemma action₃₁₃_eq_FM3_13 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₃₁₃ M = fm3Face13 (Λ := Λ) A M :=
  rfl

/-- The generic `23` level-three action at `realFrobeniusRightAction` is
exactly `fm3Face23`, definitionally. -/
lemma action₃₂₃_eq_FM3_23 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₃₂₃ M = fm3Face23 (Λ := Λ) A M :=
  rfl

/-- The common level-three action is exactly `FM3`, definitionally. -/
lemma action₃_eq_FM3 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    (realFrobeniusRightAction (Λ := Λ) A).action₃ M = FM3 (Λ := Λ) A M :=
  rfl

/-- Extension along `π₁₃` intertwines the level-two and level-three Frobenii. -/
lemma π₁₃Star_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (x : π₂s (realC A) M.M) :
    (realC A).π₁₃Star M.M (FM2 (Λ := Λ) A M x) =
      FM3 (Λ := Λ) A M ((realC A).π₁₃Star M.M x) :=
  (realFrobeniusRightAction (Λ := Λ) A).π₁₃Star_action₂ M x

/-- Extension along `π₂₃` intertwines the level-two and level-three Frobenii. -/
lemma π₂₃Star_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (x : π₂s (realC A) M.M) :
    (realC A).π₂₃Star M.M (FM2 (Λ := Λ) A M x) =
      FM3 (Λ := Λ) A M ((realC A).π₂₃Star M.M x) :=
  (realFrobeniusRightAction (Λ := Λ) A).π₂₃Star_action₂ M x

end FrobeniusRightAction

end Novikov.Descent
