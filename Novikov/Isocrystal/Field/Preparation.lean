module

import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Field
import Novikov.Series.OneVar.Filtration -- shake: keep (filtration)
import Novikov.Series.OneVar.Basic -- shake: keep (least exponents and monomials)
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Preliminary lemmas for the Frobenius eigenvector theorem

Linear algebra and coefficient normalization steps used in the proof that
every nonzero Novikov isocrystal over an algebraically closed field admits
a Frobenius eigenvector.
-/

public section

open scoped BigOperators

namespace Novikov
variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]

section LinearRelation

variable (R : Type*) [Field R] (V : Type*) [AddCommGroup V] [Module R V]
  [Module.Finite R V]

/-- In a finite-dimensional vector space `V` over a field `R`, for any nonzero
vector `v : V` and any function `φ : V → V`, there exists `n ≥ 1` and
scalars `a₀,…,a_{n-1} : R` such that `v, φ v, …, φ^{n-1} v` are linearly
independent over `R`, while `φ^n v = ∑_{i=0}^{n-1} a_i · φ^i v`. -/
lemma exists_linear_relation_of_finite_module (φ : V → V) (v : V) (hv : v ≠ 0) :
    ∃ (n : ℕ) (_hn : 1 ≤ n) (a : Fin n → R),
      LinearIndependent R (fun (i : Fin n) => φ^[i] v) ∧
      φ^[n] v = ∑ i : Fin n, a i • φ^[i] v := by
  let d := Module.finrank R V
  -- Any Fin (d+1) independent family would exceed finrank
  have h_dep : ¬ LinearIndependent R (fun (i : Fin (d + 1)) => φ^[i] v) := by
    intro h_indep
    have h_le : Fintype.card (Fin (d + 1)) ≤ Module.finrank R V :=
      h_indep.fintype_card_le_finrank
    have h_card : Fintype.card (Fin (d + 1)) = d + 1 := by simp
    rw [h_card] at h_le
    omega
  -- Find minimal n where dependence occurs
  have h_ex : ∃ k : ℕ, ¬ LinearIndependent R (fun (i : Fin (k + 1)) => φ^[i] v) :=
    ⟨d, h_dep⟩
  classical
    let n := Nat.find h_ex
    have hn_dep : ¬ LinearIndependent R (fun (i : Fin (n + 1)) => φ^[i] v) :=
      Nat.find_spec h_ex
    have hn_min : ∀ k < n, LinearIndependent R (fun (i : Fin (k + 1)) => φ^[i] v) := by
      intro k hk
      by_contra hk_dep
      exact Nat.find_min h_ex hk hk_dep
    have hn_pos : 1 ≤ n := by
      by_contra! h
      have hn0 : n = 0 := by omega
      rw [hn0] at hn_dep
      have h_single_indep : LinearIndependent R (fun (_ : Fin 1) => v) :=
        LinearIndependent.of_subsingleton (0 : Fin 1) hv
      apply hn_dep
      simpa [Function.iterate_zero] using h_single_indep
    -- The first n vectors are linearly independent
    have h_indep_first : LinearIndependent R (fun (i : Fin n) => φ^[i] v) := by
      have h_lt : n - 1 < n := by omega
      have h_prev := hn_min (n - 1) h_lt
      have hn_eq : (n - 1) + 1 = n := by omega
      rw [hn_eq] at h_prev
      exact h_prev
    have h_span : φ^[n] v ∈ Submodule.span R (Set.range fun i : Fin n => φ^[i] v) := by
      by_contra h
      exact hn_dep (linearIndependent_finSucc'.mpr ⟨h_indep_first, h⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at h_span
    obtain ⟨a, ha⟩ := h_span
    exact ⟨n, hn_pos, a, h_indep_first, ha.symm⟩

end LinearRelation

section Normalize

variable {K : Type*} [Field K]

/-- Given coefficients `a_i : RealNovikovSeries K` (i=0,…,n-1) with at least one nonzero,
find `r : ℝ` such that multiplying each `a_i` by `t^{r(Λ^n - Λ^i)}` yields series
all lying in `k[[t]]` (the nonnegative-degree subring) and at least one has
nonzero constant term. -/
lemma normalize_coeffs_by_scaling {n : ℕ} (a : Fin n → RealNovikovSeries K)
    (h_nonzero : ∃ i, a i ≠ 0) :
    ∃ (r : ℝ) (a' : Fin n → RealNovikovSeries K),
      (∀ i, a' i ∈ filtration (⊤ : AddSubgroup ℝ) K 0) ∧
      (∃ i, a' i 0 ≠ 0) ∧
      (∀ i, a' i = NovikovSeries.monomial (1 : K)
        (fun _ : Unit => ⟨r * (Λ ^ n - Λ ^ (i.val : ℕ)), AddSubgroup.mem_top _⟩) * a i) := by
  classical
  have hΛgt1 : 1 < Λ := hΛ1.out
  let s (i : Fin n) : ℝ := Λ ^ n - Λ ^ (i.val : ℕ)
  have hs_pos (i : Fin n) : 0 < s i := by
    dsimp [s]
    have h_pow_lt : Λ ^ (i.val : ℕ) < Λ ^ n :=
      pow_lt_pow_right₀ hΛgt1 (i.is_lt)
    linarith
  let crit_r (i : Fin n) : ℝ := -((a i).minExponent : ℝ) / s i
  let nonzero : Finset (Fin n) := Finset.univ.filter (fun i => a i ≠ 0)
  have h_nonzero_ne : nonzero.Nonempty := by
    rcases h_nonzero with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := nonzero.exists_max_image crit_r h_nonzero_ne
  let r := crit_r j
  have hj_nonzero : a j ≠ 0 := (Finset.mem_filter.mp hj).2
  have h_r_plus_min_nonneg (i : Fin n) (hi : a i ≠ 0) :
      0 ≤ r * s i + ((a i).minExponent : ℝ) := by
    have h : crit_r i ≤ r := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact neg_le_iff_add_nonneg.mp ((div_le_iff₀ (hs_pos i)).mp h)
  let shift (i : Fin n) : (⊤ : AddSubgroup ℝ) := ⟨r * s i, AddSubgroup.mem_top _⟩
  let a' (i : Fin n) := OneVarNovikovSeries.monomial (1 : K) (shift i) * a i
  refine ⟨r, a', ?_, ?_, fun i => rfl⟩
  · intro i
    rw [OneVarNovikovSeries.mem_filtration]
    intro d hd
    dsimp only [a']
    rw [OneVarNovikovSeries.coefficient_monomial_mul, one_mul]
    by_cases hi : a i = 0
    · simp [hi]
    apply OneVarNovikovSeries.coefficient_eq_zero_of_lt_minExponent
    change (d : ℝ) - r * s i < ((a i).minExponent : ℝ)
    linarith [h_r_plus_min_nonneg i hi]
  · refine ⟨j, ?_⟩
    have h : 0 - shift j = (a j).minExponent := by
      apply Subtype.ext
      change (0 : ℝ) - r * s j = ((a j).minExponent : ℝ)
      simp [r, crit_r, div_mul_cancel₀ _ (hs_pos j).ne']
    change OneVarNovikovSeries.coefficient (a' j) 0 ≠ 0
    dsimp only [a']
    rw [OneVarNovikovSeries.coefficient_monomial_mul, one_mul, h]
    exact (a j).leadingCoeff_ne_zero hj_nonzero

open Polynomial in
/-- A nonzero family of coefficients over an algebraically closed field admits a unit `c`
satisfying the reciprocal polynomial equation `∑ i, c⁻¹ ^ (n - i) * a i = 1`. -/
lemma exists_unit_sum_inv_pow_mul_eq_one [IsAlgClosed K] {n : ℕ} (a : Fin n → K)
    (ha : ∃ i, a i ≠ 0) : ∃ c : Kˣ, ∑ i : Fin n, ((c : K)⁻¹) ^ (n - i.val) * a i = 1 := by
  let P : K[X] := ∑ j : Fin n, X ^ (n - j.val) * C (a j)
  obtain ⟨i, hi⟩ := ha
  have hcoeff : P.coeff (n - i.val) = a i := by
    dsimp only [P]
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · rw [mul_comm, coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hji
      have hij : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      have hilt := i.is_lt
      have hjlt := j.is_lt
      rw [mul_comm, coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · simp
  have hdegree : n - i.val ≤ P.natDegree := le_natDegree_of_ne_zero (hcoeff.symm ▸ hi)
  have hP : P.natDegree ≠ 0 := (lt_of_lt_of_le (Nat.sub_pos_of_lt i.is_lt) hdegree).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hP 1
  have hsum : ∑ j : Fin n, z ^ (n - j.val) * a j = 1 := by
    simpa only [P, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C] using hz
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp [zero_pow (Nat.sub_ne_zero_of_lt (Fin.is_lt _))] at hsum
  exact ⟨(Units.mk0 z hz₀)⁻¹, by simpa using hsum⟩

end Normalize

end Novikov
