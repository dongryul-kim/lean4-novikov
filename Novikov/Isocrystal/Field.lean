module

public import Novikov.Isocrystal.Basic -- shake: keep (underlying module and Frobenius)
public import Novikov.Isocrystal.Field.Contraction -- shake: keep (fixed-point theorem)
public import Novikov.Isocrystal.Field.Eigenvector
public import Novikov.Isocrystal.Field.Preparation
import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Field -- shake: keep (direct API dependency)
import Novikov.Series.Frobenius -- shake: keep (Frobenius on monomials)
import Novikov.Series.Ring -- shake: keep (monomial multiplication)
public import Novikov.Series.OneVar.Filtration -- shake: keep (filtration at depth zero)
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# Frobenius eigenvectors over algebraically closed fields

Every nonzero Novikov isocrystal over an algebraically closed field has a nonzero
Frobenius eigenvector with constant eigenvalue (`NovikovIsocrystal.exists_eigenvector`).
-/

@[expose] public section

open scoped BigOperators

namespace Novikov

variable {Λ : ℝ} [hΛ : Fact (Λ > 1)] {K : Type*} [Field K]

/-- Scale a nonzero vector so that the coefficients of its first Frobenius relation
have nonnegative degrees and at least one has nonzero constant term. -/
private lemma exists_normalized_frobenius_relation (M : NovikovIsocrystal (Λ := Λ) K)
    (hM : Nontrivial M.M) :
    ∃ (m : M.M) (_ : m ≠ 0) (n : ℕ) (_ : 1 ≤ n) (a : Fin n → RealNovikovSeries K),
      (∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0) ∧
      (∃ i, a i 0 ≠ 0) ∧
      M.frobeniusEquiv^[n] m = ∑ i : Fin n, a i • (M.frobeniusEquiv^[i] m) ∧
      LinearIndependent (RealNovikovSeries K) (fun i : Fin n => M.frobeniusEquiv^[i] m) := by
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M.M)
  obtain ⟨n, hn, a, hindep, hrel⟩ :=
    exists_linear_relation_of_finite_module (RealNovikovSeries K) M.M M.frobeniusEquiv m₀ hm₀
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! h
    apply hm₀ (M.frobeniusEquiv.injective.iterate n ?_)
    rw [Function.iterate_fixed (map_zero M.frobeniusEquiv), hrel]
    simp only [h, zero_smul, Finset.sum_const_zero]
  obtain ⟨r, a', hfilt, hcoeff, hnorm⟩ := normalize_coeffs_by_scaling (Λ := Λ) a ha
  let t (d : ℝ) : RealNovikovSeries K :=
    NovikovSeries.monomial (1 : K) (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩)
  have ht (d : ℝ) : t d ≠ 0 := by simp [t]
  have hmul (d e : ℝ) : t d * t e = t (d + e) := by
    dsimp only [t]
    rw [NovikovSeries.monomial_mul_monomial, one_mul]
    rfl
  let F := frobeniusRingHom (Λ := Λ) (A := K)
  have : Fact (0 < Λ) := ⟨zero_lt_one.trans hΛ.out⟩
  have hFt (d : ℝ) (k : ℕ) : F^[k] (t d) = t (Λ ^ k * d) :=
    frobenius_iterate_monomial_one d k
  have hsmul (s : RealNovikovSeries K) (x : M.M) (k : ℕ) :
      M.frobeniusEquiv^[k] (s • x) = (F^[k] s) • (M.frobeniusEquiv^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_smulₛₗ]
  refine ⟨t r • m₀, smul_ne_zero (ht r) hm₀, n, hn, a', hfilt, hcoeff, ?_, ?_⟩
  · rw [hsmul, hFt, hrel, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : r * (Λ ^ n - Λ ^ i.val) + Λ ^ i.val * r = Λ ^ n * r := by ring
    have hi : a' i = t (r * (Λ ^ n - Λ ^ i.val)) * a i := hnorm i
    rw [hsmul, hFt, hi, smul_smul, smul_smul,
      mul_right_comm (t _) (a i), hmul, hd]
  · simp_rw [hsmul, hFt]
    exact hindep.smul_of_isRightRegular fun i => (isUnit_iff_ne_zero.mpr (ht _)).isRegular.right

/-- A nonzero Novikov isocrystal over an algebraically closed field admits a
nonzero Frobenius eigenvector with eigenvalue a constant scalar. -/
theorem NovikovIsocrystal.exists_eigenvector [IsAlgClosed K] (M : NovikovIsocrystal (Λ := Λ) K)
    (hM : Nontrivial M.M) :
    ∃ (m : M.M) (_ : m ≠ 0) (c : Kˣ),
      M.frobeniusEquiv m = (algebraMap K (RealNovikovSeries K) (c : K)) • m := by
  obtain ⟨m, hm, n, hn, a, hfilt, hcoeff, hrel, hindep⟩ := exists_normalized_frobenius_relation M hM
  obtain ⟨c, hc⟩ := exists_unit_sum_inv_pow_mul_eq_one (fun i => a i 0) hcoeff
  obtain ⟨hg₁, hg₀⟩ := contractionOperator_one_mem_filtration_and_apply_zero (Λ := Λ) n a hfilt c
  obtain ⟨b, hb, hb₀⟩ := contractionOperator_fixed (Λ := Λ) n a hfilt c hg₁ (hg₀.trans hc)
  have hb_ne : b ≠ 0 := by
    rintro rfl
    exact zero_ne_one hb₀
  obtain ⟨m', hm', h⟩ :=
    exists_frobenius_eigenvector_of_fixed_point Λ K M m hm n hn a c b hrel hindep hb hb_ne
  exact ⟨m', hm', c, h⟩

end Novikov
