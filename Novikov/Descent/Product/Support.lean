module

public import Novikov.Descent.CoefficientMap
public import Novikov.Descent.Basic -- shake: keep (coefficients of the face maps)
import Novikov.Descent.Transition
public import Novikov.Series.Product -- shake: keep (coefficientwise image criterion)
import Novikov.Series.Basic -- shake: keep (supports)
import Novikov.Series.Finite -- shake: keep (weighted bounds)
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Uniform support from a single transition equation

For each factor we have a finite vector of one-variable series `g`. Suppose `π₁ g = a π₂ g`,
where `a` is a matrix of two-variable series defined over the product ring. Then the union
of the supports of each coordinate is Novikov-finite. The same equation gives both the
lower bound and finiteness below each cutoff; the matrix need not be invertible.
-/

@[expose] public section

namespace Novikov.Descent

variable {S : Type*} [SetLike S ℝ] {Γ : S}

variable {J : Type*} [Fintype J]

/-- The transition coefficients have a common weighted lower bound `C`. At a minimum
`x` of one fiber, the transition equation gives `C ≤ 2x - y ≤ x`. -/
private lemma transition_lower_bound {T : Set (Fin 2 → Γ)} {U : Set (Unit → Γ)}
    (hU : IsNovikovFinite U) {C : ℝ} (hC : ∀ p ∈ T, C ≤ 2 * (p 0 : ℝ) + (p 1 : ℝ))
    (h : ∀ d ∈ U, ∃ p ∈ T, ∃ e ∈ U, p 0 = d () ∧ (p 1 : ℝ) + (e () : ℝ) = 0) :
    ∀ d ∈ U, C ≤ (d () : ℝ) := by
  intro d hd
  obtain ⟨m, hm, hmin⟩ := hU.exists_min_unit ⟨d, hd⟩
  obtain ⟨p, hp, e, he, hx, hy⟩ := h m hm
  have hb := hC p hp
  rw [hx] at hb
  linarith [hmin e he, hmin d hd]

variable [AddSubmonoidClass S ℝ] {I : Type*} (K : I → Type*) [∀ i, CommRing (K i)]

/-- A vector of series in each factor lifts coordinatewise if it satisfies one common
transition equation over the product. No field hypothesis on the factors is needed. -/
theorem mem_range_coeffwisePiRingHom_of_transition
    (a : J → J → NovikovSeries Γ (Fin 2) (∀ i, K i))
    (g : ∀ i, J → NovikovSeries Γ Unit (K i))
    (h : ∀ i j, (novikovCosimplicialRing Γ (K i)).π₁ (g i j) =
      ∑ k, (coefficientCHom Γ (Pi.evalRingHom K i)).f₂ (a j k) *
        (novikovCosimplicialRing Γ (K i)).π₂ (g i k))
    (j : J) : (fun i => g i j) ∈ (coeffwisePiRingHom K).rangeS := by
  let T := ⋃ j, ⋃ k, (a j k).support
  let U := fun i => ⋃ k, (g i k).support
  have hT : IsNovikovFinite T := IsNovikovFinite.iUnion fun j =>
    IsNovikovFinite.iUnion fun k => (a j k).isNovikovSeries
  have hU (i : I) : IsNovikovFinite (U i) := IsNovikovFinite.iUnion fun k =>
    (g i k).isNovikovSeries
  have rel (i : I) : ∀ d ∈ U i, ∃ p ∈ T, ∃ e ∈ U i,
      p 0 = d () ∧ (p 1 : ℝ) + (e () : ℝ) = 0 := by
    intro d hd
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hd
    obtain ⟨k, p, e, hp, he, hx, hy⟩ := exists_transition_exponent (Γ := Γ) (A := K i)
      (g i) (fun k => (coefficientCHom Γ (Pi.evalRingHom K i)).f₂ (a l k)) (h i l) hl
    refine ⟨p, ?_, e, Set.mem_iUnion.mpr ⟨k, he⟩, hx, hy⟩
    exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨k, fun hz => hp (congrFun hz i)⟩⟩
  obtain ⟨C, hC⟩ := hT.exists_weighted_lower_bound (fun i => if i = 0 then 2 else 1)
    (by intro i; split <;> norm_num)
  norm_num [Fin.sum_univ_two] at hC
  refine (mem_range_coeffwisePiRingHom_iff K _).mpr (isNovikovFinite_unit_iff_finite_lt.mpr ?_)
  intro B
  -- If `x < B` and `y ≥ C`, then the same support point satisfies `x - y < B - C`.
  have fin := hT (fun _ => 1) (fun _ => zero_lt_one) (B - C)
  refine (fin.image (fun p (_ : Unit) => p 0)).subset ?_
  rintro d ⟨hd, hlt⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hd
  obtain ⟨p, hp, e, he, hx, hy⟩ := rel i d (Set.mem_iUnion.mpr ⟨j, hi⟩)
  refine ⟨p, ⟨hp, ?_⟩, funext fun _ => hx⟩
  rw [Fin.sum_univ_two, hx, one_mul, one_mul]
  linarith [transition_lower_bound (hU i) hC (rel i) e he]

end Novikov.Descent
