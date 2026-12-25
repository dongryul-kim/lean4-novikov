module

public import Novikov.Descent.Abstract.ExtendedRightAction
public import Novikov.Descent.Abstract.RightAction -- shake: keep (direct API dependency)
public import Novikov.Descent.Isocrystal.FaceEqualizer
public import Novikov.Descent.Isocrystal.FaceFrobenius

/-!
# Frobenius on pullbacks of real Novikov descent data

This file constructs Frobenius on the level-two and level-three pullbacks of a
real Novikov descent datum and proves compatibility with both level-three face
maps. Both face compatibilities specialize the abstract right-action construction.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract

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
  rfl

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
  rfl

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

end FrobeniusRightAction

section DescentFrobenius

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

/-- `π₁₃^*` as a linear map `π₂s M → ρ₃s M`, using the algebra structures
from `π₂` and `ρ₃`. -/
noncomputable def π₁₃star (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₂s (realC A) M →ₗ[(realC A).R₁] ρ₃s (realC A) M :=
  (π₁₃Linear (A := A)).rTensor M

/-- `π₂₃^*` as a linear map `π₂s M → ρ₃s M`. -/
noncomputable def π₂₃star (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₂s (realC A) M →ₗ[(realC A).R₁] ρ₃s (realC A) M :=
  (π₂₃Linear (A := A)).rTensor M

/-- `π₁₃^*` is the scalar extension `natExt` along `π₁₃`. -/
lemma π₁₃star_eq_natExt (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₁₃star A M = natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M := by
  apply LinearMap.ext
  intro w
  exact (natExt_eq_rTensor (realC A).π₂ (realC A).π₁₃
    (realC A).ρ₃_eq_π₁₃_π₂.symm M (π₁₃Linear (A := A)) (fun _ => rfl) w).symm

/-- `π₂₃^*` is the scalar extension `natExt` along `π₂₃`. -/
lemma π₂₃star_eq_natExt (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    π₂₃star A M = natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M := by
  apply LinearMap.ext
  intro w
  exact (natExt_eq_rTensor (realC A).π₂ (realC A).π₂₃
    (realC A).ρ₃_eq_π₂₃_π₂.symm M (π₂₃Linear (A := A)) (fun _ => rfl) w).symm

/-- The element `1 ⊗ m` in `π₂^* M` has equal `π₁₃`- and `π₂₃`-pullbacks. -/
lemma oneTmulπ₂_faces (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] (m : M) :
    (π₁₃star A M) (oneTmulπ₂ (A := A) M m) =
      (π₂₃star A M) (oneTmulπ₂ (A := A) M m) := by
  rw [π₁₃star_eq_natExt, π₂₃star_eq_natExt, oneTmulπ₂_apply]
  simp only [natExt_tmul, map_one]

/-- The unit map lands in the `13`/`23` equalizer, in natural-extension form,
matching the generic `EffectiveSecondFace` interface. -/
lemma oneTmulπ₂_eq_faces_natExt (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    (m : M) :
    natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M
        (oneTmulπ₂ (A := A) M m) =
      natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M
        (oneTmulπ₂ (A := A) M m) := by
  rw [← π₁₃star_eq_natExt, ← π₂₃star_eq_natExt]
  exact oneTmulπ₂_faces (A := A) M m

/-- Base change along `π₁₃` intertwines the level-two and level-three Frobenii. -/
lemma face13_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    (π₁₃star A M.M) (FM2 (Λ := Λ) A M x) =
    FM3 (Λ := Λ) A M ((π₁₃star A M.M) x) := by
  rw [π₁₃star_eq_natExt]
  exact (realFrobeniusRightAction (Λ := Λ) A).face13_action₂_common M x

/-- Base change along `π₂₃` intertwines the level-two and level-three Frobenii. -/
lemma face23_FM2 (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC A) M.M) :
    (π₂₃star A M.M) (FM2 (Λ := Λ) A M x) =
    FM3 (Λ := Λ) A M ((π₂₃star A M.M) x) := by
  rw [π₂₃star_eq_natExt]
  exact (realFrobeniusRightAction (Λ := Λ) A).face23_action₂_common M x

lemma FM2_oneTmulπ₂_mem_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    (π₁₃star A M.M) (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m)) =
      (π₂₃star A M.M) (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M m)) := by
  rw [face13_FM2, face23_FM2, oneTmulπ₂_faces]

lemma FM2_symm_oneTmulπ₂_mem_equalizer (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    (π₁₃star A M.M) ((FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m)) =
      (π₂₃star A M.M) ((FM2 (Λ := Λ) A M).symm (oneTmulπ₂ (A := A) M.M m)) := by
  apply (FM3 (Λ := Λ) A M).injective
  rw [← face13_FM2, ← face23_FM2]
  simp only [LinearEquiv.apply_symm_apply]
  exact oneTmulπ₂_faces A M.M m

end DescentFrobenius

end Novikov.Descent
