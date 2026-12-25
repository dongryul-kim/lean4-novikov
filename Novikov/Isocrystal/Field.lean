module

public import Novikov.Isocrystal.Field.Preparation
public import Novikov.Isocrystal.Field.Contraction -- shake: keep (fixed-point theorem)
public import Novikov.Isocrystal.Field.Eigenvector
public import Novikov.Isocrystal.Constant
public import Novikov.Isocrystal.Equiv
public import Novikov.Series.Field -- shake: keep (direct API dependency)
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frobenius eigenvectors and rank-one twists

Over an algebraically closed field, every nonzero Novikov isocrystal has a
nonzero Frobenius eigenvector with constant eigenvalue. This file also packages
constant scalar twists of the rank-one Frobenius and identifies the trivial
twist with the constant rank-one isocrystal.

## Main definitions

* `NovikovIsocrystal.rankOneTwist`: the rank-one isocrystal with Frobenius
  multiplied by a constant unit.

## Main results

* `exists_frobenius_eigenvector`: a nonzero Novikov isocrystal over an
  algebraically closed field has a nonzero eigenvector with constant
  eigenvalue.
* `NovikovIsocrystal.rankOneTwistOneIsoConst`: the trivial rank-one twist is
  isomorphic to the constant rank-one isocrystal.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace Novikov
open TensorProduct Novikov.LinearAlgebra
variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]

section Field
variable {K : Type*} [Field K]

open NovikovIsocrystal

/-- Scale a nonzero vector so that the coefficients of its first Frobenius relation
have nonnegative degrees and at least one has nonzero constant term. -/
private lemma exists_normalized_frobenius_relation (M : NovikovIsocrystal (Λ := Λ) K)
    (hM_nontriv : Nontrivial M.M) :
    ∃ (m : M.M) (_ : m ≠ 0) (n : ℕ) (_ : 1 ≤ n) (a : Fin n → RealNovikovSeries K),
      (∀ i, a i ∈ filtration (⊤ : AddSubgroup ℝ) K 0) ∧
      (∃ i, a i 0 ≠ 0) ∧
      M.frobeniusEquiv^[n] m = ∑ i : Fin n, a i • (M.frobeniusEquiv^[i] m) ∧
      LinearIndependent (RealNovikovSeries K) (fun i : Fin n => M.frobeniusEquiv^[i] m) := by
  obtain ⟨m0, hm0⟩ := exists_ne (0 : M.M)
  -- Pre-prove properties of iterated Frobenius
  have h_F_iter_injective (k : ℕ) : Function.Injective (M.frobeniusEquiv^[k]) :=
    Function.Injective.iterate M.frobeniusEquiv.injective k
  have h_F_iter_zero (k : ℕ) : (M.frobeniusEquiv^[k] 0 : M.M) = 0 :=
    Function.iterate_fixed (map_zero M.frobeniusEquiv) k
  -- Find the linear relation
  let φ : M.M → M.M := fun x => M.frobeniusEquiv x
  rcases exists_linear_relation_of_finite_module (RealNovikovSeries K) M.M φ m0 hm0 with
    ⟨n, hn, a, h_indep, h_rel⟩
  have h_nonzero_a : ∃ i, a i ≠ 0 := by
    by_contra! h_all
    have hzero : M.frobeniusEquiv^[n] m0 = 0 := by
      calc
        M.frobeniusEquiv^[n] m0 = φ^[n] m0 := rfl
        _ = ∑ i : Fin n, a i • φ^[i] m0 := h_rel
        _ = ∑ i : Fin n, (0 : RealNovikovSeries K) • φ^[i] m0 :=
          Finset.sum_congr rfl (fun i _ => by rw [h_all i])
        _ = 0 := by simp
    exact hm0 (h_F_iter_injective n (by rw [hzero, h_F_iter_zero]))
  -- Normalize coefficients
  rcases normalize_coeffs_by_scaling (Λ := Λ) a h_nonzero_a with
    ⟨r, a', h_filt, h_const_term, h_a'_eq⟩
  -- Scale the starting vector by t^r
  let t_pow_r : RealNovikovSeries K :=
    novikovMonomial (1 : K) (fun _ : Unit => ⟨r, AddSubgroup.mem_top _⟩)
  have ht_r_ne_zero : t_pow_r ≠ 0 := by
    dsimp [t_pow_r]
    intro h
    have hval := congrArg (fun f : RealNovikovSeries K =>
      f (fun _ : Unit => ⟨r, AddSubgroup.mem_top _⟩)) h
    simp [novikovMonomial] at hval
  let m : M.M := t_pow_r • m0
  have hm_ne_zero : m ≠ 0 := by
    dsimp [m]
    intro h
    rcases smul_eq_zero.mp h with (ht | hm0')
    · exact ht_r_ne_zero ht
    · exact hm0 hm0'
  -- Compute the iterates of Frobenius on the scaling monomial.
  have : Fact (Λ > 0) := ⟨by linarith [hΛ1.out]⟩
  let F : RealNovikovSeries K →+* RealNovikovSeries K :=
    Novikov.frobeniusRingHom (Λ := Λ) (A := K)
  let t_pow_d (d : ℝ) : RealNovikovSeries K :=
    novikovMonomial (1 : K) (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩)
  have hF_t_pow_d (d : ℝ) (k : ℕ) : F^[k] (t_pow_d d) = t_pow_d (Λ ^ k * d) := by
    have hfun : ⇑F = frobenius Λ := by
      funext x
      rfl
    rw [hfun]
    exact frobenius_iterate_monomial_one d k
  have h_t_pow_d_mul (d₁ d₂ : ℝ) : t_pow_d d₁ * t_pow_d d₂ = t_pow_d (d₁ + d₂) := by
    change novikovSeriesMul
        (novikovMonomial (1 : K) (fun _ : Unit => ⟨d₁, AddSubgroup.mem_top _⟩))
        (novikovMonomial (1 : K) (fun _ : Unit => ⟨d₂, AddSubgroup.mem_top _⟩))
        AddMonoidHom.mul = _
    rw [novikovSeriesMul_monomial]
    congr 1
    simp
  have h_t_pow_r : t_pow_r = t_pow_d r := rfl
  -- Semilinearity: frobeniusEquiv^[k] (s • x) = (F^[k] s) • (frobeniusEquiv^[k] x)
  have h_FM_iter_smul (s : RealNovikovSeries K) (x : M.M) (k : ℕ) :
      M.frobeniusEquiv^[k] (s • x) = (F^[k] s) • (M.frobeniusEquiv^[k] x) := by
    induction k generalizing s x with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [ih s x, M.frobeniusEquiv.map_smulₛₗ]
  -- Relate frobeniusEquiv^[n] m to Σ a'ᵢ • frobeniusEquiv^[i] m
  have h_linrel_scaled : (M.frobeniusEquiv^[n] m) =
      ∑ i : Fin n, a' i • (M.frobeniusEquiv^[i] m) := by
    calc
      (M.frobeniusEquiv^[n] m) = (M.frobeniusEquiv^[n] (t_pow_r • m0)) := rfl
      _ = M.frobeniusEquiv^[n] (t_pow_d r • m0) := by rw [h_t_pow_r]
      _ = (F^[n] (t_pow_d r)) • (M.frobeniusEquiv^[n] m0) := h_FM_iter_smul (t_pow_d r) m0 n
      _ = (t_pow_d (Λ ^ n * r)) • (M.frobeniusEquiv^[n] m0) := by rw [hF_t_pow_d r n]
      _ = (t_pow_d (Λ ^ n * r)) • (∑ i : Fin n, a i • (M.frobeniusEquiv^[i] m0)) := by rw [h_rel]
      _ = ∑ i : Fin n, (t_pow_d (Λ ^ n * r)) • (a i • (M.frobeniusEquiv^[i] m0)) := by
        rw [Finset.smul_sum]
      _ = ∑ i : Fin n, a i • ((t_pow_d (Λ ^ n * r)) • (M.frobeniusEquiv^[i] m0)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [smul_smul, mul_comm]
      _ = ∑ i : Fin n, a' i • (M.frobeniusEquiv^[i] m) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        calc
          a i • ((t_pow_d (Λ ^ n * r)) • (M.frobeniusEquiv^[i] m0)) =
              (a i * t_pow_d (Λ ^ n * r)) • (M.frobeniusEquiv^[i] m0) := by simp [smul_smul]
          _ = (t_pow_d (r * (Λ ^ n - Λ ^ (i.val : ℕ))) * a i * t_pow_d (Λ ^ (i.val : ℕ) * r)) •
              (M.frobeniusEquiv^[i] m0) := by
            have hfactor : t_pow_d (Λ ^ n * r) =
                t_pow_d (r * (Λ ^ n - Λ ^ (i.val : ℕ))) * t_pow_d (Λ ^ (i.val : ℕ) * r) := by
              calc
                t_pow_d (Λ ^ n * r) =
                    t_pow_d (r * (Λ ^ n - Λ ^ (i.val : ℕ)) + Λ ^ (i.val : ℕ) * r) := by ring_nf
                _ = t_pow_d (r * (Λ ^ n - Λ ^ (i.val : ℕ))) *
                    t_pow_d (Λ ^ (i.val : ℕ) * r) := by rw [h_t_pow_d_mul]
            rw [hfactor]
            ring_nf
          _ = a' i • ((F^[i.val] (t_pow_d r)) • (M.frobeniusEquiv^[i] m0)) := by
            rw [h_a'_eq i, hF_t_pow_d r i.val]
            simp [t_pow_d, smul_smul, mul_comm, mul_left_comm]
          _ = a' i • (M.frobeniusEquiv^[i] (t_pow_d r • m0)) := by
            rw [h_FM_iter_smul (t_pow_d r) m0 i.val]
          _ = a' i • (M.frobeniusEquiv^[i] m) := by rw [← h_t_pow_r]
  -- Show that the vectors frobeniusEquiv^[i] m are linearly independent
  have h_nonzero_s (i : Fin n) : F^[(i : ℕ)] (t_pow_d r) ≠ 0 := by
    rw [hF_t_pow_d r (i : ℕ)]
    dsimp [t_pow_d]
    intro h
    have hval := congrArg (fun f : RealNovikovSeries K =>
      f (fun _ : Unit => ⟨Λ ^ (i : ℕ) * r, AddSubgroup.mem_top _⟩)) h
    simp [novikovMonomial] at hval
  have h_indep_scaled :
      LinearIndependent (RealNovikovSeries K) (fun (i : Fin n) => (M.frobeniusEquiv^[i] m)) := by
    have h_eq_scaled (i : Fin n) : M.frobeniusEquiv^[i] m =
        (F^[(i : ℕ)] (t_pow_d r)) • (M.frobeniusEquiv^[i] m0) := by
      dsimp [m]
      rw [h_t_pow_r]
      rw [h_FM_iter_smul (t_pow_d r) m0 (i : ℕ)]
    simp_rw [h_eq_scaled]
    exact h_indep.smul_of_isRightRegular (w := fun i => F^[i] (t_pow_d r))
      fun i => (isUnit_iff_ne_zero.mpr (h_nonzero_s i)).isRegular.right
  exact ⟨m, hm_ne_zero, n, hn, a', h_filt, h_const_term, h_linrel_scaled, h_indep_scaled⟩

variable [IsAlgClosed K]

/-- A nonzero Novikov isocrystal over an algebraically closed field admits a
nonzero Frobenius eigenvector with eigenvalue a constant scalar. -/
theorem exists_frobenius_eigenvector (M : NovikovIsocrystal (Λ := Λ) K)
    (hM_nontriv : Nontrivial M.M) :
    ∃ (m : M.M) (_ : m ≠ 0) (c : Kˣ),
      M.frobeniusEquiv m = (algebraMap K (RealNovikovSeries K) (c : K)) • m := by
  rcases exists_normalized_frobenius_relation M hM_nontriv with
    ⟨m, hm_ne_zero, n, hn, a', h_filt, h_const_term, h_linrel_scaled, h_indep_scaled⟩
  -- Find c ∈ Kˣ from constant terms
  let ā (i : Fin n) : K := a' i 0
  rcases exists_nonzero_solution_of_algClosed hn ā h_const_term with ⟨c, hc_eq⟩
  let F : RealNovikovSeries K →+* RealNovikovSeries K :=
    Novikov.frobeniusRingHom (Λ := Λ) (A := K)
  -- Define the contraction operator g and prove g(1) ∈ filtration 0, (g 1)₀ = 1
  let g := contractionOperator Λ K n a' c
  have h_g1_filt0 : g 1 ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
    dsimp [g, contractionOperator]
    have h1_filt0 : (1 : RealNovikovSeries K) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
      simpa using algMap_filt0 (1 : K)
    have h_term (i : Fin n) :
        (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
        (F^[n - i.val] 1) * (F^[n - 1 - i.val] (a' i)) ∈
        filtration (⊤ : AddSubgroup ℝ) K 0 := by
      have h_cinv : (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) ∈
          filtration (⊤ : AddSubgroup ℝ) K 0 :=
        algMap_pow_filt0 ((c : K)⁻¹) (n - i.val)
      have h_F1 : F^[n - i.val] 1 ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
        frobeniusRingHom_iter_filt0 (Λ := Λ) (K := K) 1 h1_filt0 (n - i.val)
      have h_Fa : F^[n - 1 - i.val] (a' i) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 :=
        frobeniusRingHom_iter_filt0 (Λ := Λ) (K := K) (a' i) (h_filt i) (n - 1 - i.val)
      have h_AB : (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
          (F^[n - i.val] 1) ∈ filtration (⊤ : AddSubgroup ℝ) K 0 := by
        have htemp := filtration_mul (D₁ := 0) (D₂ := 0) (Set.mul_mem_mul h_cinv h_F1)
        refine filtration_mono (D₁ := 0) (D₂ := 0 + 0) (by norm_num) htemp
      have htemp := filtration_mul (D₁ := 0) (D₂ := 0) (Set.mul_mem_mul h_AB h_Fa)
      refine filtration_mono (D₁ := 0) (D₂ := 0 + 0) (by norm_num) htemp
    refine AddSubgroup.sum_mem (filtration (⊤ : AddSubgroup ℝ) K 0)
      (t := Finset.univ) (fun i hi => h_term i)
  -- Constant term of g(1) equals 1
  have h_const_g1 : (g 1) 0 = 1 := by
    have h_eval_sum (s : Finset (Fin n)) (f : Fin n → RealNovikovSeries K) :
        (∑ i ∈ s, f i) 0 = ∑ i ∈ s, (f i 0) := by
      refine Finset.induction_on s (by simp) (fun i s his ih => ?_)
      simp
    have h_one_val : (1 : RealNovikovSeries K) 0 = (1 : K) := by
      simpa using algMap_val0 (1 : K)
    have h_sum_val : (g 1) 0 = ∑ i : Fin n, (((c : K)⁻¹) ^ (n - i.val) * (a' i 0)) := by
      dsimp [g, contractionOperator]
      rw [h_eval_sum Finset.univ
        (fun i => (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
          (F^[n - i.val] 1) * (F^[n - 1 - i.val] (a' i)))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      calc
        ((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
            (F^[n - i.val] 1) * (F^[n - 1 - i.val] (a' i))) 0 =
          (((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
            (F^[n - i.val] 1)) * (F^[n - 1 - i.val] (a' i))) 0 := rfl
        _ = ((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
            (F^[n - i.val] 1)) 0 * ((F^[n - 1 - i.val] (a' i)) 0) :=
          filtration_zero_mul_val (by
            have htemp := filtration_mul (D₁ := 0) (D₂ := 0)
              (Set.mul_mem_mul (algMap_pow_filt0 ((c : K)⁻¹) (n - i.val))
                (frobeniusRingHom_iter_filt0 (Λ := Λ) (K := K) 1
                  (by simpa using algMap_filt0 (1 : K)) (n - i.val)))
            exact filtration_mono (D₁ := 0) (D₂ := 0 + 0) (by norm_num) htemp)
          (frobeniusRingHom_iter_filt0 (Λ := Λ) (K := K) (a' i) (h_filt i) (n - 1 - i.val))
        _ = (((algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val)) 0 *
            ((F^[n - i.val] 1) 0)) * ((F^[n - 1 - i.val] (a' i)) 0) := by
          rw [filtration_zero_mul_val (algMap_pow_filt0 ((c : K)⁻¹) (n - i.val))
            (frobeniusRingHom_iter_filt0 (Λ := Λ) (K := K) 1
              (by simpa using algMap_filt0 (1 : K)) (n - i.val))]
        _ = (((c : K)⁻¹) ^ (n - i.val) * (1 : K)) * (a' i 0) := by
          rw [algMap_pow_val0 ((c : K)⁻¹) (n - i.val),
            frobeniusRingHom_iterate_apply_zero (Λ := Λ) (A := K) 1 (n - i.val),
            frobeniusRingHom_iterate_apply_zero (Λ := Λ) (A := K) (a' i) (n - 1 - i.val),
            h_one_val, mul_one]
        _ = (((c : K)⁻¹) ^ (n - i.val) * (a' i 0)) := by simp
    rw [h_sum_val]
    have h_c_ne_zero : (c : K) ≠ 0 := Units.ne_zero c
    have h_c_pow_ne_zero : (c : K)^n ≠ 0 := pow_ne_zero n h_c_ne_zero
    apply mul_right_cancel₀ h_c_pow_ne_zero
    calc
      (∑ i : Fin n, (((c : K)⁻¹) ^ (n - i.val) * (a' i 0))) * (c : K)^n
          = ∑ i : Fin n, (((c : K)⁻¹) ^ (n - i.val) * (a' i 0) * (c : K)^n) := by
        rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ((a' i 0) * (((c : K)⁻¹) ^ (n - i.val) * (c : K)^n)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_); ring
      _ = ∑ i : Fin n, ((a' i 0) * (c : K)^(i.val)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h_pow : ((c : K)⁻¹) ^ (n - i.val) * (c : K)^n = (c : K)^(i.val) := by
          calc
            ((c : K)⁻¹) ^ (n - i.val) * (c : K)^n
                = ((c : K)⁻¹) ^ (n - i.val) * ((c : K)^(n - i.val) * (c : K)^(i.val)) := by
              rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt i.is_lt)]
            _ = (((c : K)⁻¹) ^ (n - i.val) * (c : K)^(n - i.val)) * (c : K)^(i.val) := by ring
            _ = 1 * (c : K)^(i.val) := by simp [h_c_ne_zero]
            _ = (c : K)^(i.val) := by simp
        rw [h_pow]
      _ = (c : K)^n := by
        simpa [ā] using hc_eq.symm
      _ = 1 * (c : K)^n := by simp
  obtain ⟨b, h_gb, hb_zero⟩ := contractionOperator_fixed n a' h_filt c h_g1_filt0 h_const_g1
  have hb_ne_zero : b ≠ 0 := by
    rintro rfl
    exact zero_ne_one hb_zero
  obtain ⟨m', hm', h_eq⟩ := exists_frobenius_eigenvector_of_fixed_point Λ K M m hm_ne_zero
    n hn a' c b h_linrel_scaled h_indep_scaled h_gb hb_ne_zero
  exact ⟨m', hm', c, h_eq⟩

end Field

section RankOne
variable {K : Type*} [CommRing K]

namespace NovikovIsocrystal

/-- The rank-one twisted Novikov isocrystal `(K((t)), c · F)`: its underlying
module is `RealNovikovSeries K` and its Frobenius is
`x ↦ algebraMap K _ (c : K) * frobenius x`. -/
noncomputable def rankOneTwist (c : Kˣ) : NovikovIsocrystal (Λ := Λ) K where
  M := RealNovikovSeries K
  semilinearAut :=
    { toFun := fun x =>
        algebraMap K (RealNovikovSeries K) (c : K) * frobeniusRingHom (Λ := Λ) x
      invFun := fun y =>
        algebraMap K (RealNovikovSeries K) ((c⁻¹ : Kˣ) : K) * frobeniusRingHomInv (Λ := Λ) y
      map_add' := fun x y => by rw [map_add, mul_add]
      map_smul' := fun s x => by
        simp only [smul_eq_mul, map_mul]
        exact mul_left_comm _ (frobeniusRingHom (Λ := Λ) (A := K) s) _
      left_inv := fun x => by
        dsimp only
        rw [map_mul,
          show frobeniusRingHomInv (Λ := Λ) (algebraMap K (RealNovikovSeries K) (c : K))
            = algebraMap K (RealNovikovSeries K) (c : K) from frobenius_algebraMap _,
          RingHomInvPair.comp_apply_eq (σ := frobeniusRingHom (Λ := Λ) (A := K)),
          ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      right_inv := fun y => by
        dsimp only
        rw [map_mul,
          show frobeniusRingHom (Λ := Λ) (A := K)
              (algebraMap K (RealNovikovSeries K) ((c⁻¹ : Kˣ) : K))
            = algebraMap K (RealNovikovSeries K) ((c⁻¹ : Kˣ) : K) from frobenius_algebraMap _,
          RingHomInvPair.comp_apply_eq₂ (σ := frobeniusRingHom (Λ := Λ) (A := K)),
          ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] }

/-- Formula for the Frobenius on the rank-one twisted isocrystal. -/
lemma rankOneTwist_F_M_apply (c : Kˣ) (x : RealNovikovSeries K) :
    (rankOneTwist (Λ := Λ) c).frobeniusEquiv x =
      algebraMap K (RealNovikovSeries K) (c : K) * frobeniusRingHom (Λ := Λ) x :=
  rfl

/-- For `c = 1`, the rank-one twisted Frobenius is the ordinary Frobenius. -/
lemma rankOneTwist_one_F_M_apply (x : RealNovikovSeries K) :
    (rankOneTwist (Λ := Λ) (1 : Kˣ)).frobeniusEquiv x = frobeniusRingHom (Λ := Λ) x := by
  simp only [rankOneTwist_F_M_apply, Units.val_one, map_one, one_mul]
  rfl

/-- The rank-one twisted isocrystal with scalar `1` is the constant isocrystal
attached to the rank-one free `K`-module. -/
noncomputable def rankOneTwistOneIsoConst :
    rankOneTwist (Λ := Λ) (1 : Kˣ) ≅
      ConstIsocrystal (Λ := Λ) ({ M := K } : FiniteProjectiveModule K) := by
  let e :
    (ConstIsocrystal (Λ := Λ) ({ M := K } : FiniteProjectiveModule K)).M ≃ₗ[RealNovikovSeries K]
      (rankOneTwist (Λ := Λ) (1 : Kˣ)).M :=
    TensorProduct.AlgebraTensorModule.rid K (RealNovikovSeries K) (RealNovikovSeries K)
  refine isoOfLinearEquiv e.symm fun x => ?_
  change RealNovikovSeries K at x
  change TensorProduct.map
      (frobeniusAlgHom (Λ := Λ) (A := K)).toLinearMap LinearMap.id (e.symm x) =
    e.symm ((rankOneTwist (Λ := Λ) (1 : Kˣ)).frobeniusEquiv x)
  rw [rankOneTwist_one_F_M_apply]
  have hinv (y : RealNovikovSeries K) : e.symm y = y ⊗ₜ[K] (1 : K) :=
    TensorProduct.AlgebraTensorModule.rid_symm_apply (R := K)
      (A := RealNovikovSeries K) (M := RealNovikovSeries K) y
  rw [hinv, hinv, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

end NovikovIsocrystal

end RankOne
end Novikov
