module

public import Novikov.Isocrystal.Basic
public import Novikov.Isocrystal.Field.Contraction
public import Novikov.Series.Frobenius -- shake: keep (iterated Frobenius)
public import Novikov.Series.Field -- shake: keep (field structure)
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# From a fixed point to a Frobenius eigenvector

The auxiliary sequence `bSeq` expresses the coefficients of a linear combination
of successive Frobenius iterates. Its last coefficient is the prescribed fixed point.
-/

@[expose] public section

open scoped BigOperators

namespace Novikov

/-- Auxiliary sequence `b₀,…,b_{n-1}` built from `b` via the forward recurrence
`b₀ = c⁻¹·F(b)·a₀`, `b_{k+1} = c⁻¹·(F(b_k) + F(b)·a_{k+1})`. Out-of-range
indices return 0. -/
noncomputable def bSeq (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K) : ℕ → RealNovikovSeries K
  | 0 =>
    let F := frobeniusRingHom (Λ := Λ) (A := K)
    let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
    if h : 0 < n then cinv * F b * a ⟨0, h⟩ else 0
  | k + 1 =>
    let F := frobeniusRingHom (Λ := Λ) (A := K)
    let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
    if h : k + 1 < n then cinv * (F (bSeq Λ K n a c b k) + F b * a ⟨k + 1, h⟩) else 0

private lemma bSeq_zero (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (hn : 0 < n) : bSeq Λ K n a c b 0 =
    algebraMap K (RealNovikovSeries K) ((c : K)⁻¹) *
      frobeniusRingHom (Λ := Λ) b * a ⟨0, hn⟩ := by
  simp [bSeq, hn]

private lemma bSeq_succ (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (k : ℕ) (hk : k + 1 < n) : bSeq Λ K n a c b (k + 1) =
    let F := frobeniusRingHom (Λ := Λ) (A := K)
    algebraMap K (RealNovikovSeries K) ((c : K)⁻¹) *
      (F (bSeq Λ K n a c b k) + F b * a ⟨k + 1, hk⟩) := by
  simp [bSeq, hk]

private lemma bSeq_eq_formula (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K) (k : ℕ) (hk : k < n) :
    bSeq Λ K n a c b k =
    ∑ j : Fin (k + 1),
      (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (k + 1 - j.val) *
        (frobeniusRingHom (Λ := Λ) (A := K))^[k + 1 - j.val] b *
        (frobeniusRingHom (Λ := Λ) (A := K))^[k - j.val]
          (a ⟨j.val, j.is_lt.trans_le (Nat.succ_le_of_lt hk)⟩) := by
  let F := frobeniusRingHom (Λ := Λ) (A := K)
  let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
  have hF : F cinv = cinv := frobenius_algebraMap _
  induction k with
  | zero =>
    rw [bSeq_zero Λ K n a c b hk]
    simp
  | succ k ih =>
    rw [bSeq_succ Λ K n a c b k hk, ih (Nat.lt_of_succ_lt hk)]
    dsimp only
    rw [mul_add, map_sum, Finset.mul_sum]
    rw [Fin.sum_univ_castSucc (fun j : Fin (k + 2) =>
      cinv ^ (k + 2 - j.val) * (F^[k + 2 - j.val] b) *
        (F^[k + 1 - j.val] (a ⟨j.val, j.is_lt.trans_le (Nat.succ_le_of_lt hk)⟩)))]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Function.iterate_zero, id_eq]
    rw [show k + 2 - (k + 1) = 1 by omega, pow_one, Function.iterate_one,
      ← mul_assoc cinv (F b)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change cinv * F (cinv ^ (k + 1 - i.val) * (F^[k + 1 - i.val] b) * (F^[k - i.val] _)) = _
    rw [map_mul, map_mul, map_pow, hF, ← Function.iterate_succ_apply' F,
      ← Function.iterate_succ_apply' F, ← mul_assoc, ← mul_assoc, ← pow_succ']
    have hi := i.is_lt
    have h₁ : k + 1 - i.val + 1 = k + 2 - i.val := by omega
    have h₂ : (k - i.val).succ = k + 1 - i.val := by omega
    rw [h₁, show (k + 1 - i.val).succ = k + 2 - i.val from h₁, h₂]

/-- At the last index, the recurrence gives back the prescribed fixed point. -/
lemma bSeq_last_eq_contractionOperator (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K]
    (n : ℕ) (hn : 1 ≤ n) (a : Fin n → RealNovikovSeries K) (c : Kˣ)
    (b : RealNovikovSeries K) (hb : contractionOperator Λ K n a c b = b) :
    bSeq Λ K n a c b (n - 1) = b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (bSeq_eq_formula Λ K (k + 1) a c b k (Nat.lt_succ_self k)).trans hb

/-- The nonzero fixed point gives the last coefficient of a Frobenius eigenvector in the
independent family of iterates of `m`. -/
lemma exists_frobenius_eigenvector_of_fixed_point (Λ : ℝ) [Fact (Λ > 1)] (K : Type*)
    [Field K] (M : NovikovIsocrystal (Λ := Λ) K) (m : M.M) (_hm : m ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (hrel : M.frobeniusEquiv^[n] m = ∑ i : Fin n, a i • (M.frobeniusEquiv^[i] m))
    (hindep : LinearIndependent (RealNovikovSeries K)
      (fun i : Fin n => M.frobeniusEquiv^[i] m))
    (hgb : contractionOperator Λ K n a c b = b) (hb : b ≠ 0) :
    ∃ (m' : M.M) (_ : m' ≠ 0),
      M.frobeniusEquiv m' = (algebraMap K (RealNovikovSeries K) (c : K)) • m' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let F := frobeniusRingHom (Λ := Λ) (A := K)
  let Φ := M.frobeniusEquiv
  let C := algebraMap K (RealNovikovSeries K) (c : K)
  let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
  have hc : C * cinv = 1 := by simp [C, cinv]
  let β (i : Fin (k + 1)) := bSeq Λ K (k + 1) a c b i.val
  have hzero : C * β 0 = F b * a 0 := by
    change C * bSeq Λ K (k + 1) a c b 0 = _
    rw [bSeq_zero Λ K (k + 1) a c b (Nat.zero_lt_succ k)]
    change C * (cinv * F b * a 0) = _
    rw [← mul_assoc, ← mul_assoc, hc, one_mul]
  have hsucc (i : Fin k) : C * β i.succ = F (β i.castSucc) + F b * a i.succ := by
    change C * bSeq Λ K (k + 1) a c b (i.val + 1) = _
    rw [bSeq_succ Λ K (k + 1) a c b _ i.succ.is_lt]
    change C * (cinv * (F (β i.castSucc) + F b * a i.succ)) = _
    rw [← mul_assoc, hc, one_mul]
  have hlast : β (Fin.last k) = b :=
    bSeq_last_eq_contractionOperator Λ K (k + 1) hn a c b hgb
  let m' : M.M := ∑ i : Fin (k + 1), β i • (Φ^[i] m)
  refine ⟨m', fun h => hb (hlast.symm.trans ?_), ?_⟩
  · exact Fintype.linearIndependent_iff.mp hindep β h (Fin.last k)
  · change Φ (∑ i : Fin (k + 1), β i • (Φ^[i] m)) = C • ∑ i : Fin (k + 1), β i • (Φ^[i] m)
    simp only [map_sum, map_smulₛₗ, ← Function.iterate_succ_apply', Finset.smul_sum, smul_smul]
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin k, F (β i.castSucc) • (Φ^[i.succ.val] m)) +
      F (β (Fin.last k)) • (Φ^[k + 1] m) = _
    rw [hlast, hrel, Finset.smul_sum, Fin.sum_univ_succ (fun i => F b • (a i • (Φ^[i] m))),
      Fin.sum_univ_succ (fun i => (C * β i) • (Φ^[i] m))]
    simp only [smul_smul, hzero]
    rw [add_left_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, hsucc]

end Novikov
