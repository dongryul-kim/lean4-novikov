module

public import Novikov.Descent.Abstract.Effectiveness
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Basic
public import Novikov.Series.Substitute -- shake: keep (merging variables)
import Mathlib.Tactic.FinCases

/-!
# Splitting the second-face equalizer

Merging the last two variables splits the face diagram in every exponent monoid. In
particular, the unit identifies *any* module with the equalizer after scalar extension.
-/

@[expose] public section

open Novikov.Descent.Abstract

namespace Novikov.Descent

section

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S) (A : Type*) [CommRing A]

local notation "mergeLast" => (![0, 1, 1] : Fin 3 → Fin 2)

/-- Substituting `(t,t)` and `(t,u,u)` gives compatible retractions of `π₂` and `π₁₃`. -/
noncomputable def novikovSplitSecondFace : (novikovCosimplicialRing Γ A).SplitSecondFace where
  r := substituteRingHom (fun _ : Fin 2 => ())
  s := substituteRingHom mergeLast
  r_comp_π₂ := RingHom.ext fun f => (substitute_comp _ _ f).symm.trans (substitute_id f)
  s_comp_π₁₃ := by
    have he : mergeLast ∘ Fin.succAbove 1 = id := by funext i; fin_cases i <;> rfl
    refine RingHom.ext fun f => (substitute_comp (Fin.succAbove 1) mergeLast f).symm.trans ?_
    rw [he]
    exact substitute_id f
  s_comp_π₂₃ := by
    have he : mergeLast ∘ Fin.succ = (fun _ : Unit => (1 : Fin 2)) ∘ (fun _ : Fin 2 => ()) := by
      funext i; fin_cases i <;> rfl
    refine RingHom.ext fun f => (substitute_comp Fin.succ mergeLast f).symm.trans ?_
    rw [he]
    exact substitute_comp _ _ f

/-- Merging both variables also retracts the first face. -/
@[simp]
lemma novikovSplitSecondFace_r_comp_π₁ :
    (novikovSplitSecondFace Γ A).r.comp (novikovCosimplicialRing Γ A).π₁ = RingHom.id _ :=
  RingHom.ext fun f => (substitute_comp _ _ f).symm.trans (substitute_id f)

/-- Merging the last two variables also retracts `π₁₂`. -/
@[simp]
lemma novikovSplitSecondFace_s_comp_π₁₂ :
    (novikovSplitSecondFace Γ A).s.comp (novikovCosimplicialRing Γ A).π₁₂ = RingHom.id _ := by
  have he : mergeLast ∘ Fin.castSucc = id := by funext i; fin_cases i <;> rfl
  refine RingHom.ext fun f => (substitute_comp Fin.castSucc mergeLast f).symm.trans ?_
  rw [he]
  exact substitute_id f

/-- An element of the second pullback comes from the original module exactly when its
extensions to the last vertex agree. -/
theorem mem_range_secondFaceUnit_iff (M : Type*) [AddCommGroup M]
    [Module (novikovCosimplicialRing Γ A).R₁ M] (x : π₂s (novikovCosimplicialRing Γ A) M) :
    x ∈ Set.range ((novikovCosimplicialRing Γ A).secondFaceUnit M) ↔
      (novikovCosimplicialRing Γ A).π₁₃Star M x = (novikovCosimplicialRing Γ A).π₂₃Star M x := by
  constructor
  · rintro ⟨m, rfl⟩
    exact (novikovCosimplicialRing Γ A).secondFaceUnit_eq_faces M m
  · intro hx
    obtain ⟨m, hm⟩ := (novikovSplitSecondFace Γ A).equalizer M x hx
    exact ⟨m, hm.symm⟩

end

variable (A : Type*) [CommRing A]

/-- The second-face unit for real exponents is split injective. -/
theorem realEffectiveSecondFace : (realC A).EffectiveSecondFace :=
  (novikovSplitSecondFace (⊤ : AddSubgroup ℝ) A).effectiveSecondFace

/-- The real splitting supplies the equalizer required for descending the action. -/
theorem realEffectiveSecondFaceEqualizer :
    (realC A).EffectiveSecondFaceEqualizer (realEffectiveSecondFace A) :=
  (novikovSplitSecondFace (⊤ : AddSubgroup ℝ) A).effectiveSecondFaceEqualizer

end Novikov.Descent
