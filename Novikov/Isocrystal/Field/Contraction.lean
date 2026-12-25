module

public import Novikov.Series.Frobenius
public import Novikov.Series.Field
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

section ContractionOperator

variable {K : Type*} [Field K]

/-- The contraction operator `g` from Step 5 of the proof of Proposition 2.16.

Given normalized coefficients `a_i ∈ K[[t]]` and a scalar `c ∈ K^×`, define

`g(b) = c^{-n}·F^n(b)·F^{n-1}(a₀) + c^{-n+1}·F^{n-1}(b)·F^{n-2}(a₁) + ... + c^{-1}·F(b)·a_{n-1}`

where `F` is the Frobenius endomorphism on `RealNovikovSeries K`. -/
noncomputable def contractionOperator (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ)
    (b : RealNovikovSeries K) : RealNovikovSeries K :=
  let F : RealNovikovSeries K → RealNovikovSeries K :=
    Novikov.frobeniusRingHom (Λ := Λ) (A := K)
  ∑ i : Fin n,
    ((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val)) *
    (F^[n - i.val] b) *
    (F^[n - 1 - i.val] (a i))

/-- Iterates of the Frobenius ring homomorphism preserve the 0-th filtration. -/
lemma frobeniusRingHom_iter_filt0 (f : RealNovikovSeries K)
    (hf : f ∈ filtration (⊤ : AddSubgroup ℝ) K 0) (k : ℕ) :
    (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[k] f ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
  have h := frobeniusRingHom_iterate_filtration (Λ := Λ) (A := K) f 0 hf k
  simpa [mul_zero] using h

/-- The `algebraMap` of any field element lies in the 0-th filtration. -/
lemma algMap_filt0 (a : K) : algebraMap K (RealNovikovSeries K) a ∈
    filtration (⊤ : AddSubgroup ℝ) K 0 := by
  intro d hd
  have hd_ne_zero : d ≠ 0 := by
    intro hzero; subst hzero; simp at hd
  change (algebraMapNovikov a : RealNovikovSeries K) d = 0
  rw [algebraMapNovikov_apply, ite_eq_right hd_ne_zero]

/-- Powers of `algebraMap` elements also lie in the 0-th filtration. -/
lemma algMap_pow_filt0 (a : K) (k : ℕ) :
    (algebraMap K (RealNovikovSeries K) a) ^ k ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
  induction k with
  | zero => simpa using algMap_filt0 (1 : K)
  | succ k ih =>
    rw [pow_succ]
    exact filtration_mul_mono (by norm_num) ih (algMap_filt0 a)

/-- `algebraMap` of a field element evaluates to that element at degree 0. -/
lemma algMap_val0 (a : K) : (algebraMap K (RealNovikovSeries K) a) 0 = a := by
  change (algebraMapNovikov a : RealNovikovSeries K) (0 : Unit → ↥(⊤ : AddSubgroup ℝ)) = a
  simp only [algebraMapNovikov_apply, ↓reduceIte]

/-- Powers of `algebraMap` evaluate as powers of the field element at degree 0. -/
lemma algMap_pow_val0 (a : K) (k : ℕ) :
    ((algebraMap K (RealNovikovSeries K) a) ^ k) 0 = a ^ k := by
  induction k with
  | zero => simpa [pow_zero] using algMap_val0 (1 : K)
  | succ k ih =>
    calc
      ((algebraMap K (RealNovikovSeries K) a) ^ (k + 1)) 0 =
          ((algebraMap K (RealNovikovSeries K) a) ^ 1 *
            (algebraMap K (RealNovikovSeries K) a) ^ k) 0 := by ring_nf
      _ = ((algebraMap K (RealNovikovSeries K) a) ^ 1) 0 *
          ((algebraMap K (RealNovikovSeries K) a) ^ k) 0 :=
        filtration_zero_mul_val (algMap_pow_filt0 a 1) (algMap_pow_filt0 a k)
      _ = (algebraMap K (RealNovikovSeries K) a) 0 * a ^ k := by
        simp [algMap_val0 a, ih, pow_one]
      _ = a * a ^ k := by rw [algMap_val0 a]
      _ = a ^ (k + 1) := by simp [pow_succ, mul_comm]

/-- Key estimate (Step 7 of Proposition 2.16): if `x - y` lies in the `D`-th
filtration with `D ≥ 0`, and each `aᵢ` lies in the `0`-th filtration (i.e. `k[[t]]`),
then `g(x) - g(y)` lies in the `(Λ * D)`-th filtration. Here `g` is the contraction
operator defined above. -/
lemma contractionOperator_estimate (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (ha : ∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0)
    (c : Kˣ) (x y : RealNovikovSeries K) (D : ℝ) (hDpos : 0 ≤ D)
    (hxy : x - y ∈ filtration (⊤ : AddSubgroup ℝ) K D) :
    contractionOperator Λ K n a c x - contractionOperator Λ K n a c y ∈
    filtration (⊤ : AddSubgroup ℝ) K (Λ * D) := by
  have hΛpos : 0 < Λ := by have := hΛ1.out; linarith
  let F : RealNovikovSeries K →+* RealNovikovSeries K :=
    Novikov.frobeniusRingHom (Λ := Λ) (A := K)
  -- Iterate of F subtracts:
  have hF_iter_sub (k : ℕ) (f g : RealNovikovSeries K) : F^[k] (f - g) = F^[k] f - F^[k] g := by
    induction k with
    | zero => rfl
    | succ k ih => simp
  let cinv : RealNovikovSeries K :=
    algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
  -- Frobenius and its iterates preserve the filtration, scaling the threshold by Λ
  have hF_filt (f : RealNovikovSeries K) (D' : ℝ)
      (hf : f ∈ filtration (⊤ : AddSubgroup ℝ) K D') :
      F f ∈ filtration (⊤ : AddSubgroup ℝ) K (Λ * D') := by
    intro d hd
    apply hf
    calc
      (d () : ℝ) / Λ < (Λ * D') / Λ := div_lt_div_of_pos_right hd hΛpos
      _ = D' := by field_simp [hΛpos.ne']
  have hF_iter_filt (f : RealNovikovSeries K) (D' : ℝ)
      (hf : f ∈ filtration (⊤ : AddSubgroup ℝ) K D') (k : ℕ) :
      F^[k] f ∈ filtration (⊤ : AddSubgroup ℝ) K (Λ ^ k * D') := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [Function.iterate_succ']
      have : F (F^[k] f) ∈ filtration (⊤ : AddSubgroup ℝ) K (Λ * (Λ ^ k * D')) :=
        hF_filt (F^[k] f) (Λ ^ k * D') ih
      simpa [mul_comm, mul_left_comm, mul_assoc, pow_succ] using this
  -- Expand g(x) – g(y) into a sum
  have h_diff : contractionOperator Λ K n a c x - contractionOperator Λ K n a c y =
      ∑ i : Fin n, cinv ^ (n - i.val) * (F^[n - i.val] (x - y)) *
        (F^[n - 1 - i.val] (a i)) := by
    dsimp [contractionOperator]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    calc
      cinv ^ (n - i.val) * (F^[n - i.val] x) * (F^[n - 1 - i.val] (a i)) -
        cinv ^ (n - i.val) * (F^[n - i.val] y) * (F^[n - 1 - i.val] (a i))
      = cinv ^ (n - i.val) * ((F^[n - i.val] x) - (F^[n - i.val] y)) *
          (F^[n - 1 - i.val] (a i)) := by ring
      _ = cinv ^ (n - i.val) * (F^[n - i.val] (x - y)) *
          (F^[n - 1 - i.val] (a i)) := by rw [hF_iter_sub (n - i.val) x y]
  rw [h_diff]
  -- Each summand lies in the (Λ·D)‑filtration
  have h_term (i : Fin n) :
      cinv ^ (n - i.val) * (F^[n - i.val] (x - y)) * (F^[n - 1 - i.val] (a i)) ∈
      filtration (⊤ : AddSubgroup ℝ) K (Λ * D) := by
    let p := n - i.val
    let q := n - 1 - i.val
    have hp_pos : 1 ≤ p := by
      have hi : i.val < n := i.is_lt
      omega
    have h_pow_ge_Λ : (Λ : ℝ) ≤ (Λ : ℝ) ^ p := by
      have ha : (1 : ℝ) ≤ Λ := hΛ1.out.le
      simpa using pow_le_pow_right₀ ha hp_pos
    have hΛpow_ineq : (Λ : ℝ) * D ≤ (Λ : ℝ) ^ p * D :=
      mul_le_mul_of_nonneg_right h_pow_ge_Λ hDpos
    have h_add1 : (0 : ℝ) + ((Λ : ℝ) ^ p * D) ≥ (Λ : ℝ) ^ p * D :=
      calc
        (0 : ℝ) + ((Λ : ℝ) ^ p * D) = (Λ : ℝ) ^ p * D := by simp
        _ ≥ (Λ : ℝ) ^ p * D := le_rfl
    have h_add2 : ((Λ : ℝ) ^ p * D) + (0 : ℝ) ≥ (Λ : ℝ) ^ p * D :=
      calc
        ((Λ : ℝ) ^ p * D) + (0 : ℝ) = (Λ : ℝ) ^ p * D := by simp
        _ ≥ (Λ : ℝ) ^ p * D := le_rfl
    have h_term1 : cinv ^ p * (F^[p] (x - y)) ∈
        filtration (⊤ : AddSubgroup ℝ) K ((Λ : ℝ) ^ p * D) :=
      filtration_mul_mono (Γ := (⊤ : AddSubgroup ℝ)) (A := K) h_add1
        (algMap_pow_filt0 ((c : K)⁻¹) p)
        (hF_iter_filt (x - y) D hxy p)
    have h_term2 : (cinv ^ p * (F^[p] (x - y))) * (F^[q] (a i)) ∈
        filtration (⊤ : AddSubgroup ℝ) K ((Λ : ℝ) ^ p * D) :=
      filtration_mul_mono (Γ := (⊤ : AddSubgroup ℝ)) (A := K) h_add2 h_term1 (by
          simpa [mul_zero] using hF_iter_filt (a i) 0 (ha i) q)
    -- Lower the threshold from `Λ^p·D` to `Λ·D`
    exact filtration_mono (Γ := (⊤ : AddSubgroup ℝ)) (A := K) hΛpow_ineq h_term2
  exact AddSubgroup.sum_mem _ (fun i _ => h_term i)

/-- Iterating the contraction operator from `1` gives a Cauchy sequence. -/
private lemma cauchySeq_contractionOperator_iterate (n : ℕ) (a : Fin n → RealNovikovSeries K)
    (ha : ∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0) (c : Kˣ) :
    let g := contractionOperator Λ K n a c
    g 1 ∈ filtration (⊤ : AddSubgroup ℝ) K 0 → (g 1) 0 = 1 →
    CauchySeq (fun j : ℕ => g^[j] 1) := by
  intro g hg1_filt0 hg1_const
  have h_diff_pos : IsPositive (g 1 - 1) := by
    intro d hd_le
    have h1_0 : (1 : RealNovikovSeries K) 0 = (1 : K) := by
      rw [show (1 : RealNovikovSeries K) = novikovOne from rfl, novikovOne_val (A := K)]; simp
    rcases lt_or_eq_of_le hd_le with (hlt | heq)
    · have h1_d : (1 : RealNovikovSeries K) d = 0 := by
        have hd_ne : d ≠ 0 := by intro h; subst h; simp at hlt
        calc
          (1 : RealNovikovSeries K) d = novikovOne d := rfl
          _ = 0 := by rw [novikovOne_val (A := K)]; simp [hd_ne]
      simp [Pi.sub_apply, hg1_filt0 d hlt, h1_d]
    · have hd0 : d = 0 := by ext x; simpa using heq
      simp [hd0, Pi.sub_apply, hg1_const, h1_0]
  have h_exists_ε : ∃ (ε : ℝ), 0 < ε ∧ g 1 - 1 ∈ filtration (⊤ : AddSubgroup ℝ) K ε := by
    by_cases h_diff_zero : g 1 - 1 = 0
    · exact ⟨1, by norm_num, by rw [h_diff_zero]; exact (filtration _ _ _).zero_mem⟩
    · refine ⟨(minDegree (g 1 - 1) () : ℝ),
        support_has_min_pos (g 1 - 1) h_diff_zero h_diff_pos, ?_⟩
      intro d hd; exact minDegree_lt_apply (g 1 - 1) h_diff_zero d hd
  rcases h_exists_ε with ⟨ε, hε_pos, h_diff_filt_ε⟩
  let b_seq : ℕ → RealNovikovSeries K := fun j => g^[j] 1
  have h_step (j : ℕ) : b_seq (j + 1) - b_seq j ∈
      filtration (⊤ : AddSubgroup ℝ) K ((Λ : ℝ) ^ j * ε) := by
    induction j with
    | zero => simpa [b_seq] using h_diff_filt_ε
    | succ j ih =>
      have h_eq : b_seq (j + 2) - b_seq (j + 1) =
          g (b_seq (j + 1)) - g (b_seq j) := by
        simp [b_seq, g, Function.iterate_succ_apply']
      rw [h_eq]
      have hD_nonneg : 0 ≤ (Λ : ℝ) ^ j * ε :=
        mul_nonneg (pow_nonneg (by have h := hΛ1.out; linarith) j) hε_pos.le
      have h_est := contractionOperator_estimate Λ K n a ha c
        (b_seq (j + 1)) (b_seq j) ((Λ : ℝ) ^ j * ε) hD_nonneg ih
      simpa [g, mul_comm, mul_left_comm, mul_assoc, pow_succ] using h_est
  -- Prove that consecutive differences are eventually smaller than any D
  have h_succ (D : ℝ) : ∃ N : ℕ, ∀ n ≥ N,
      b_seq (n + 1) - b_seq n ∈ filtration (⊤ : AddSubgroup ℝ) K D := by
    have hΛ : 1 < Λ := hΛ1.out
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / ε) hΛ
    refine ⟨N, fun n hn => ?_⟩
    have h_bound : D ≤ Λ ^ n * ε :=
      (div_le_iff₀ hε_pos).mp (hN.le.trans (pow_le_pow_right₀ hΛ.le hn))
    exact filtration_mono (Γ := (⊤ : AddSubgroup ℝ)) (A := K) h_bound (h_step n)
  exact cauchySeq_of_succ_diff_filtration b_seq h_succ

/-- If all `a_i` lie in the `0`-filtration, `g(1)` is in the `0`-filtration,
and `g(1)` has constant term `1`, then there exists a fixed point `b` of `g`
with constant term `1`.

This is the iterative argument from the proof of Proposition 2.16. -/
lemma contractionOperator_fixed (n : ℕ) (a : Fin n → RealNovikovSeries K)
    (ha : ∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0) (c : Kˣ) :
    let g := contractionOperator Λ K n a c;
    g 1 ∈ filtration (⊤ : AddSubgroup ℝ) K 0 → (g 1) 0 = 1 →
    ∃ b : RealNovikovSeries K, g b = b ∧ b 0 = 1 := by
  intro g hg1_filt0 hg1_const
  let b_seq : ℕ → RealNovikovSeries K := fun j => g^[j] 1
  have h_cauchySeq : CauchySeq b_seq :=
    cauchySeq_contractionOperator_iterate (Λ := Λ) n a ha c hg1_filt0 hg1_const
  have h_exists_limit : ∃ (b : RealNovikovSeries K),
      Filter.Tendsto b_seq Filter.atTop (nhds b) :=
    cauchySeq_tendsto_of_complete h_cauchySeq
  rcases h_exists_limit with ⟨b, hb_tendsto⟩
  -- At degree 0, g scales by a constant: (g x)₀ = x₀ · (g 1)₀
  have h_g_val (x : RealNovikovSeries K) (hx : x ∈ filtration (⊤ : AddSubgroup ℝ) K 0) :
      (g x) 0 = x 0 * (g 1) 0 := by
    have hΛpos : 0 < Λ := by linarith [hΛ1.out]
    let F : RealNovikovSeries K →+* RealNovikovSeries K :=
      Novikov.frobeniusRingHom (Λ := Λ) (A := K)
    -- Single term evaluation
    have hterm (y : RealNovikovSeries K) (hy : y ∈ filtration (⊤ : AddSubgroup ℝ) K 0) (i : Fin n) :
        ((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
          (F^[n - i.val] y) * (F^[n - 1 - i.val] (a i))) 0 =
        y 0 * (((c : K)⁻¹) ^ (n - i.val) * (a i) 0) := by
      let A := (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val)
      let B := F^[n - i.val] y
      let C := F^[n - 1 - i.val] (a i)
      have hA : A ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
        algMap_pow_filt0 ((c : K)⁻¹) (n - i.val)
      have hB : B ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
        frobeniusRingHom_iter_filt0 y hy (n - i.val)
      have hC : C ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
        frobeniusRingHom_iter_filt0 (a i) (ha i) (n - 1 - i.val)
      have hAB : A * B ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
        filtration_mul_mono (by norm_num) hA hB
      calc
        (A * B * C) 0 = ((A * B) * C) 0 := rfl
        _ = (A * B) 0 * C 0 := filtration_zero_mul_val hAB hC
        _ = (A 0 * B 0) * C 0 := by rw [filtration_zero_mul_val hA hB]
        _ = A 0 * B 0 * C 0 := rfl
        _ = (((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val)) 0) *
            ((F^[n - i.val] y) 0) * ((F^[n - 1 - i.val] (a i)) 0) := by dsimp [A, B, C]
        _ = (((c : K)⁻¹) ^ (n - i.val)) * (y 0) * ((a i) 0) := by
          rw [algMap_pow_val0 ((c : K)⁻¹) (n - i.val),
            frobeniusRingHom_iterate_apply_zero (Λ := Λ) (A := K) y (n - i.val),
            frobeniusRingHom_iterate_apply_zero (Λ := Λ) (A := K) (a i) (n - 1 - i.val)]
        _ = y 0 * (((c : K)⁻¹) ^ (n - i.val) * (a i) 0) := by ring
    calc
      (g x) 0 = ((∑ i : Fin n,
        (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
        (F^[n - i.val] x) * (F^[n - 1 - i.val] (a i))) 0) := rfl
      _ = ∑ i : Fin n, ((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
        (F^[n - i.val] x) * (F^[n - 1 - i.val] (a i))) 0 := by simp
      _ = ∑ i : Fin n, (x 0 * (((c : K)⁻¹) ^ (n - i.val) * (a i) 0)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hterm x hx]
      _ = x 0 * (∑ i : Fin n, (((c : K)⁻¹) ^ (n - i.val) * (a i) 0)) := by
        simp [Finset.mul_sum]
      _ = x 0 * (∑ i : Fin n, (1 * (((c : K)⁻¹) ^ (n - i.val) * (a i) 0))) := by simp
      _ = x 0 * (∑ i : Fin n, ((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
        (F^[n - i.val] 1) * (F^[n - 1 - i.val] (a i))) 0) := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi := hterm (1 : RealNovikovSeries K) (by simpa using algMap_filt0 (1 : K)) i
        have h1eq : ((1 : RealNovikovSeries K) 0 : K) = (1 : K) := by
          simpa using algMap_val0 (1 : K)
        simpa [h1eq, one_mul] using hi.symm
      _ = x 0 * ((∑ i : Fin n,
        (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
        (F^[n - i.val] 1) * (F^[n - 1 - i.val] (a i))) 0) := by simp
      _ = x 0 * (g 1) 0 := rfl
  have h_const_preserved (x : RealNovikovSeries K) (hx : x ∈ filtration (⊤ : AddSubgroup ℝ) K 0)
      (hx0 : x 0 = 1) : (g x) 0 = 1 := by
    rw [h_g_val x hx, hx0, hg1_const, mul_one]
  have hb_seq_filt0 (m : ℕ) : b_seq m ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
    induction m with
    | zero =>
      dsimp [b_seq]
      simpa using algMap_filt0 (1 : K)
    | succ m ih =>
      have h_succ_eq : b_seq (m + 1) = g (b_seq m) := by
        dsimp [b_seq]
        calc
          g^[m] (g 1) = g^[m+1] 1 := by rw [Function.iterate_succ_apply]
          _ = g (g^[m] 1) := by rw [Function.iterate_succ_apply']
      rw [h_succ_eq]
      dsimp [g, contractionOperator]
      let F := Novikov.frobeniusRingHom (Λ := Λ) (A := K)
      have h_term (i : Fin n) :
          (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
          (F^[n - i.val] (b_seq m)) *
          (F^[n - 1 - i.val] (a i)) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
        have h_cinv : (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) ∈
            filtration (⊤ : AddSubgroup ℝ) K 0 :=
          algMap_pow_filt0 ((c : K)⁻¹) (n - i.val)
        have h_Fx : F^[n - i.val] (b_seq m) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
          frobeniusRingHom_iter_filt0 (b_seq m) ih (n - i.val)
        have h_Fa : F^[n - 1 - i.val] (a i) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
          frobeniusRingHom_iter_filt0 (a i) (ha i) (n - 1 - i.val)
        have h_AB : (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
            (F^[n - i.val] (b_seq m)) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
          have htemp := filtration_mul (D₁ := 0) (D₂ := 0) (Set.mul_mem_mul h_cinv h_Fx)
          refine filtration_mono (D₁ := 0) (D₂ := 0 + 0) (by norm_num) htemp
        have htemp := filtration_mul (D₁ := 0) (D₂ := 0) (Set.mul_mem_mul h_AB h_Fa)
        refine filtration_mono (D₁ := 0) (D₂ := 0 + 0) (by norm_num) htemp
      refine AddSubgroup.sum_mem (filtration (⊤ : AddSubgroup ℝ) K 0)
        (t := Finset.univ) (fun i hi => h_term i)
  have hb_seq_zero (m : ℕ) : b_seq m 0 = 1 := by
    induction m with
    | zero =>
      dsimp [b_seq]
      simpa using algMap_val0 (1 : K)
    | succ m ih =>
      have h_succ_eq : b_seq (m + 1) = g (b_seq m) := by
        dsimp [b_seq]
        calc
          g^[m] (g 1) = g^[m+1] 1 := by rw [Function.iterate_succ_apply]
          _ = g (g^[m] 1) := by rw [Function.iterate_succ_apply']
      rw [h_succ_eq]
      exact h_const_preserved (b_seq m) (hb_seq_filt0 m) ih
  have hb_zero : b 0 = 1 := by
    let FB := Novikov.filtrationBasis (⊤ : AddSubgroup ℝ) K
    have h_tendsto_zero : Filter.Tendsto (fun n => b_seq n - b) Filter.atTop (nhds 0) := by
      have : (0 : RealNovikovSeries K) = b - b := (sub_self _).symm
      rw [this]
      exact Filter.Tendsto.sub hb_tendsto tendsto_const_nhds
    have h_basis := FB.nhds_zero_hasBasis.tendsto_right_iff.mp h_tendsto_zero
    have h_ev := h_basis (filtration (⊤ : AddSubgroup ℝ) K 1) ⟨1, rfl⟩
    rcases Filter.eventually_atTop.mp h_ev with ⟨N, hN⟩
    have h_diff : (b_seq N - b) ∈ filtration (⊤ : AddSubgroup ℝ) K 1 := hN N (le_refl N)
    have h_eval_zero : (b_seq N - b) 0 = 0 := h_diff 0 (by norm_num)
    have : b_seq N 0 - b 0 = 0 := by simpa [Pi.sub_apply] using h_eval_zero
    have h_eq : b_seq N 0 = b 0 := sub_eq_zero.mp this
    rw [← h_eq, hb_seq_zero N]
  have h_gb : g b = b := by
    have h_diff_zero : g b - b = 0 := by
      ext d
      let D : ℝ := max 1 ((d () : ℝ) + 1)
      have hD_pos : 0 ≤ D := le_trans zero_le_one (le_max_left _ _)
      have hD_gt : (d () : ℝ) < D := by
        calc
          (d () : ℝ) < (d () : ℝ) + 1 := lt_add_one _
          _ ≤ D := le_max_right _ _
      let FB := Novikov.filtrationBasis (⊤ : AddSubgroup ℝ) K
      have h_tendsto_zero : Filter.Tendsto (fun n => b_seq n - b) Filter.atTop (nhds 0) := by
        have : (0 : RealNovikovSeries K) = b - b := (sub_self _).symm
        rw [this]
        exact Filter.Tendsto.sub hb_tendsto tendsto_const_nhds
      have h_basis := FB.nhds_zero_hasBasis.tendsto_right_iff.mp h_tendsto_zero
      have h_ev := h_basis (filtration (⊤ : AddSubgroup ℝ) K D) ⟨D, rfl⟩
      rcases Filter.eventually_atTop.mp h_ev with ⟨N, hN⟩
      have h_diff : (b_seq N - b) ∈ filtration (⊤ : AddSubgroup ℝ) K D := hN N (le_refl N)
      have h_g_diff : g (b_seq N) - g b ∈ filtration (⊤ : AddSubgroup ℝ) K (Λ * D) := by
        apply contractionOperator_estimate Λ K n a ha c (b_seq N) b D hD_pos h_diff
      have h_g_eq : g (b_seq N) = b_seq (N + 1) := (Function.iterate_succ_apply' g N 1).symm
      rw [h_g_eq] at h_g_diff
      have h_diff_next : b_seq (N + 1) - b ∈ filtration (⊤ : AddSubgroup ℝ) K D :=
        hN (N + 1) (by omega)
      have hΛD_ge_D : D ≤ Λ * D := by
        have hΛ : 1 ≤ Λ := hΛ1.out.le
        calc
          D = 1 * D := (one_mul D).symm
          _ ≤ Λ * D := mul_le_mul_of_nonneg_right hΛ hD_pos
      have h_g_diff' : b_seq (N + 1) - g b ∈ filtration (⊤ : AddSubgroup ℝ) K D :=
        filtration_mono (Γ := (⊤ : AddSubgroup ℝ)) (A := K) hΛD_ge_D h_g_diff
      have h_gb_diff : g b - b ∈ filtration (⊤ : AddSubgroup ℝ) K D := by
        have : g b - b = -(b_seq (N + 1) - g b) + (b_seq (N + 1) - b) := by abel
        rw [this]
        exact (filtration (⊤ : AddSubgroup ℝ) K D).add_mem
          ((filtration (⊤ : AddSubgroup ℝ) K D).neg_mem h_g_diff') h_diff_next
      exact h_gb_diff d hD_gt
    exact sub_eq_zero.mp h_diff_zero
  exact ⟨b, h_gb, hb_zero⟩

end ContractionOperator

end Novikov
