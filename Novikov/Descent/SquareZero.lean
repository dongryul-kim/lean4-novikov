module

public import Novikov.Descent.Normalization.EndBaseChange
public import Novikov.LinearAlgebra.Projective -- shake: keep (coefficient modules)
public import Novikov.Series.Basic -- shake: keep (coefficients)
public import Novikov.Series.Module.Compatibility -- shake: keep (coefficient base change)
public import Novikov.Series.Restrict
public import Novikov.Series.Substitute -- shake: keep (face substitutions)
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Additive cocycles for Novikov descent

Taking the coefficient of the last variable at zero contracts the additive Čech cocycle.
The same contraction works for endomorphisms and commutes with coefficient reduction.
-/

@[expose] public section

namespace Novikov.Descent

open Novikov.LinearAlgebra

/-- An additive Čech cocycle is the coboundary of its first-axis restriction. -/
theorem additive_cocycle_eq_coboundary {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
    {Γ : S} {H : Type*} [AddCommGroup H] (x : NovikovSeries Γ (Fin 2) H)
    (hx : substitute (Fin.succAbove 1) x = substitute Fin.succ x + substitute Fin.castSucc x) :
    x = substitute (fun _ : Unit => (0 : Fin 2)) (restrictFirstAxis x) -
      substitute (fun _ : Unit => (1 : Fin 2)) (restrictFirstAxis x) := by
  rw [eq_sub_iff_add_eq']
  ext e
  -- At (a,b,0) the three terms of the cocycle are exactly the desired coefficients.
  let d : Fin 3 → Γ := Fin.snoc e 0
  have h : substitute (Fin.succAbove 1) x d =
      substitute Fin.succ x d + substitute Fin.castSucc x d := DFunLike.congr_fun hx d
  rw [substitute_apply_singleton_compl Fin.succAbove_right_injective 1 (by decide),
    substitute_apply_singleton_compl (Fin.succ_injective 2) 0 (by decide),
    substitute_apply_singleton_compl (Fin.castSucc_injective 2) 2 (by decide),
    ite_eq_left (show d 2 = 0 by rfl), show (fun i : Fin 2 => d i.castSucc) = e by
      funext i; exact Fin.snoc_castSucc _ _ i] at h
  rw [show (fun i : Fin 2 => d (Fin.succAbove 1 i)) =
        (fun i => if i = 0 then e 0 else 0) by funext i; fin_cases i <;> rfl,
    show (fun i : Fin 2 => d i.succ) =
        (fun i => if i = 0 then e 1 else 0) by funext i; fin_cases i <;> rfl] at h
  change substitute (fun _ : Unit => (1 : Fin 2)) (restrictFirstAxis x) e + x e =
    substitute (fun _ : Unit => (0 : Fin 2)) (restrictFirstAxis x) e
  rw [substitute_apply_singleton_compl (Function.injective_of_subsingleton _) 0 (by decide),
    substitute_apply_singleton_compl (Function.injective_of_subsingleton _) 1 (by decide),
    restrictFirstAxis_apply, restrictFirstAxis_apply]
  exact h.symm

variable {A B : Type*} [CommRing A] [CommRing B] (P : FiniteProjectiveModule A)

/-- The first-axis restriction in endomorphism coordinates. -/
noncomputable def firstAxisEnd : NormalizedEnd P (Fin 2) →+ NormalizedEnd P Unit :=
  (normalizedEndSeriesEquiv P Unit).symm.toAddEquiv.toAddMonoidHom.comp
    (restrictFirstAxis.comp (normalizedEndSeriesEquiv P (Fin 2)).toAddEquiv.toAddMonoidHom)

@[simp]
lemma normalizedEndSeriesEquiv_firstAxisEnd (δ : NormalizedEnd P (Fin 2)) :
    normalizedEndSeriesEquiv P Unit (firstAxisEnd P δ) =
      restrictFirstAxis (normalizedEndSeriesEquiv P (Fin 2) δ) :=
  (normalizedEndSeriesEquiv P Unit).apply_symm_apply _

/-- The first-axis primitive commutes with coefficient base change. -/
lemma coefficientEndBaseChange_firstAxisEnd (q : A →+* B) (δ : NormalizedEnd P (Fin 2)) :
    coefficientEndBaseChange q P (firstAxisEnd P δ) =
      firstAxisEnd (P.baseChange q) (coefficientEndBaseChange q P δ) := by
  apply (normalizedEndSeriesEquiv (P.baseChange q) Unit).injective
  simp only [normalizedEndSeriesEquiv_firstAxisEnd,
    normalizedEndSeriesEquiv_coefficientEndBaseChange, restrictFirstAxis_map]

/-- In endomorphism coordinates the first-axis primitive still splits additive cocycles. -/
lemma eq_sub_firstAxisEnd_of_is_add_cocycle (δ : NormalizedEnd P (Fin 2))
    (hδ : π₁₃End P δ = π₂₃End P δ + π₁₂End P δ) :
    δ = π₁End P (firstAxisEnd P δ) - π₂End P (firstAxisEnd P δ) := by
  have hx := congrArg (normalizedEndSeriesEquiv P (Fin 3)) hδ
  simp only [π₁₃End, π₂₃End, π₁₂End, map_add, normalizedEndSeriesEquiv_substitute] at hx
  apply (normalizedEndSeriesEquiv P (Fin 2)).injective
  simp only [map_sub, π₁End, π₂End, normalizedEndSeriesEquiv_substitute,
    normalizedEndSeriesEquiv_firstAxisEnd]
  exact additive_cocycle_eq_coboundary _ hx

end Novikov.Descent
