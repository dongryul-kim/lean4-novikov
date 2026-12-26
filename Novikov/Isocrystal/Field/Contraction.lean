module

public import Novikov.Series.Frobenius
public import Novikov.Series.Field
import Novikov.Series.Basic -- shake: keep (coefficients and sums)
import Novikov.Series.OneVar -- shake: keep (filtration topology)
import Novikov.Series.OneVar.Basic -- shake: keep (coefficients and positivity)
public import Novikov.Series.OneVar.Filtration -- shake: keep (filtration depths)
import Novikov.Series.Ring -- shake: keep (formula for the algebra map)
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Algebra.Monoid

/-!
# A fixed point of the Frobenius contraction operator

The filtration estimate makes the iterates starting at `1` a Cauchy sequence.
Completeness gives a fixed point with constant coefficient `1`.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace Novikov

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable {K : Type*} [Field K]

/-- The Frobenius contraction operator associated to the coefficients `a` and the scalar `c`.
It sends `b` to the sum of `c⁻¹ ^ (n - i) * F^[n - i] b * F^[n - 1 - i] (a i)`. -/
noncomputable def contractionOperator (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K) : RealNovikovSeries K :=
  let F : RealNovikovSeries K → RealNovikovSeries K := frobeniusRingHom (Λ := Λ)
  ∑ i : Fin n,
    (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
      (F^[n - i.val] b) * (F^[n - 1 - i.val] (a i))

private lemma frobeniusRingHom_iterate_mem_filtration_zero {f : RealNovikovSeries K}
    (hf : f ∈ filtration (⊤ : AddSubgroup ℝ) K 0) (k : ℕ) :
    (frobeniusRingHom (Λ := Λ) (A := K))^[k] f ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
  simpa only [mul_zero] using frobeniusRingHom_iterate_filtration (Λ := Λ) f 0 hf k

private lemma algebraMap_mem_filtration_zero (a : K) :
    algebraMap K (RealNovikovSeries K) a ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
  intro d hd
  have hd₀ : d ≠ 0 := by rintro rfl; simp at hd
  exact (algebraMapNovikov_apply a d).trans (ite_eq_right hd₀)

private lemma algebraMap_pow_mem_filtration_zero (a : K) (k : ℕ) :
    (algebraMap K (RealNovikovSeries K) a) ^ k ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
  rw [← map_pow]
  exact algebraMap_mem_filtration_zero (a ^ k)

private lemma algebraMap_apply_zero (a : K) : (algebraMap K (RealNovikovSeries K) a) 0 = a := by
  exact (algebraMapNovikov_apply a 0).trans (ite_eq_left rfl)

/-- At `1`, the contraction operator lies in filtration zero and its constant coefficient is
obtained by replacing the series coefficients with their constant coefficients. -/
lemma contractionOperator_one_mem_filtration_and_apply_zero (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (ha : ∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0)
    (c : Kˣ) :
    let g := contractionOperator Λ K n a c
    g 1 ∈ filtration (⊤ : AddSubgroup ℝ) K 0 ∧
      (g 1) 0 = ∑ i : Fin n, ((c : K)⁻¹) ^ (n - i.val) * a i 0 := by
  let F := frobeniusRingHom (Λ := Λ) (A := K)
  simp only [contractionOperator, iterate_map_one (frobeniusRingHom (Λ := Λ) (A := K)), mul_one]
  have hF (i : Fin n) : F^[n - 1 - i.val] (a i) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
    frobeniusRingHom_iterate_mem_filtration_zero (Λ := Λ) (ha i) _
  have hc (i : Fin n) : (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) ∈
      filtration (⊤ : AddSubgroup ℝ) K 0 := algebraMap_pow_mem_filtration_zero _ _
  refine ⟨AddSubgroup.sum_mem _ fun i _ => mul_mem_filtration_zero (hc i) (hF i), ?_⟩
  rw [NovikovSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [filtration_zero_mul_val (hc i) (hF i), ← map_pow, algebraMap_apply_zero,
    frobeniusRingHom_iterate_apply_zero]

/-- If `x - y` lies in filtration `D ≥ 0` and the coefficients lie in filtration zero, then
`g(x) - g(y)` lies in filtration `Λ * D`. -/
lemma contractionOperator_estimate (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (ha : ∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0)
    (c : Kˣ) (x y : RealNovikovSeries K) (D : ℝ) (hD : 0 ≤ D)
    (hxy : x - y ∈ filtration (⊤ : AddSubgroup ℝ) K D) :
    contractionOperator Λ K n a c x - contractionOperator Λ K n a c y ∈
      filtration (⊤ : AddSubgroup ℝ) K (Λ * D) := by
  let F := frobeniusRingHom (Λ := Λ) (A := K)
  simp only [contractionOperator, ← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [← iterate_map_sub F (n - i.val) x y]
  have hi : 1 ≤ n - i.val := Nat.sub_pos_of_lt i.is_lt
  have hΛ : Λ ≤ Λ ^ (n - i.val) := by simpa using pow_le_pow_right₀ hΛ1.out.le hi
  apply filtration_antitone (mul_le_mul_of_nonneg_right hΛ hD)
  refine filtration_mul_mono (by rw [add_zero]) ?_
    (frobeniusRingHom_iterate_mem_filtration_zero (Λ := Λ) (ha i) _)
  exact filtration_mul_mono (by rw [zero_add]) (algebraMap_pow_mem_filtration_zero _ _)
    (frobeniusRingHom_iterate_filtration (Λ := Λ) _ D hxy _)

/-- If the coefficients and `g(1)` lie in filtration zero, and `g(1)` has constant coefficient
`1`, iterating the contraction from `1` converges to a fixed point with constant coefficient `1`.
-/
lemma contractionOperator_fixed (n : ℕ) (a : Fin n → RealNovikovSeries K)
    (ha : ∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0) (c : Kˣ) :
    let g := contractionOperator Λ K n a c
    g 1 ∈ filtration (⊤ : AddSubgroup ℝ) K 0 → (g 1) 0 = 1 →
    ∃ b : RealNovikovSeries K, g b = b ∧ b 0 = 1 := by
  intro g hg₁ hg₀
  have hpos : OneVarNovikovSeries.IsPositive (g 1 - 1) := by
    refine OneVarNovikovSeries.isPositive_iff.mpr
      ⟨(filtration _ _ _).sub_mem hg₁ one_mem_filtration_zero, ?_⟩
    change OneVarNovikovSeries.coefficient (g 1) 0 = 1 at hg₀
    simp [OneVarNovikovSeries.constantCoeff, hg₀]
  obtain ⟨ε, hε, hgε⟩ := OneVarNovikovSeries.isPositive_iff_exists_mem_filtration.mp hpos
  let u (j : ℕ) := g^[j] 1
  have hstep (j : ℕ) : u (j + 1) - u j ∈ filtration (⊤ : AddSubgroup ℝ) K (Λ ^ j * ε) := by
    induction j with
    | zero => simpa [u] using hgε
    | succ j ih =>
      have hD := mul_nonneg (pow_nonneg (zero_lt_one.trans hΛ1.out).le j) hε.le
      have h := contractionOperator_estimate Λ K n a ha c (u (j + 1)) (u j) _ hD ih
      simpa only [u, Function.iterate_succ_apply', pow_succ', mul_assoc] using h
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_succ_diff_filtration u fun D => ?_
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / ε) hΛ1.out
    refine ⟨N, fun j hj => filtration_antitone ?_ (hstep j)⟩
    exact (div_le_iff₀ hε).mp (hN.le.trans (pow_le_pow_right₀ hΛ1.out.le hj))
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont : Continuous g :=
    continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((frobenius_continuous (Λ := Λ) (A := K)).iterate _)).mul
        continuous_const
  refine ⟨b, isFixedPt_of_tendsto_iterate hb hcont.continuousAt, ?_⟩
  have hcoeff (j : ℕ) : (u j).coefficient 0 = 1 := by
    induction j with
    | zero => simp [u]
    | succ j ih =>
      have hdepth : (0 : ℝ) < Λ ^ j * ε := mul_pos (pow_pos (zero_lt_one.trans hΛ1.out) j) hε
      exact (OneVarNovikovSeries.coefficient_eq_of_sub_mem_filtration (hstep j) hdepth).trans ih
  obtain ⟨j, hj⟩ := ((OneVarNovikovSeries.tendsto_iff.mp hb) 1).exists
  exact (hj 0 zero_lt_one).symm.trans (hcoeff j)

end Novikov
