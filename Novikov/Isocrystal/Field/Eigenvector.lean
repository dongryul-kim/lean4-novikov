module

public import Novikov.Isocrystal.Basic
public import Novikov.Isocrystal.Field.Contraction
public import Novikov.Series.Frobenius -- shake: keep (iterated Frobenius)
public import Novikov.Series.Field -- shake: keep (field structure)
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Ring

/-!
# From a fixed point to a Frobenius eigenvector

The auxiliary sequence `bSeq` expresses the coefficients of a linear combination
of successive Frobenius iterates. Its last coefficient is the prescribed fixed point.
-/

@[expose] public section

open scoped BigOperators

namespace Novikov

section BSeq

/-- Auxiliary sequence `b₀,…,b_{n-1}` built from `b` via the forward recurrence
`b₀ = c⁻¹·F(b)·a₀`, `b_{k+1} = c⁻¹·(F(b_k) + F(b)·a_{k+1})`. Out-of-range
indices return 0. -/
noncomputable def bSeq (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K) : ℕ → RealNovikovSeries K
  | 0 =>
    let F := Novikov.frobeniusRingHom (Λ := Λ) (A := K)
    let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
    if h : 0 < n then cinv * (F b) * (a ⟨0, h⟩) else 0
  | k+1 =>
    let F := Novikov.frobeniusRingHom (Λ := Λ) (A := K)
    let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
    if h : k + 1 < n then
      cinv * (F (bSeq Λ K n a c b k) + (F b) * (a ⟨k+1, h⟩))
    else 0

lemma bSeq_zero (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (hn : 0 < n) : bSeq Λ K n a c b 0 =
    let F := Novikov.frobeniusRingHom (Λ := Λ) (A := K);
    let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹);
    cinv * (F b) * (a ⟨0, hn⟩) := by
  simp [bSeq, hn]

lemma bSeq_succ (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (k : ℕ) (hk : k + 1 < n) : bSeq Λ K n a c b (k + 1) =
    let F := Novikov.frobeniusRingHom (Λ := Λ) (A := K);
    let cinv := algebraMap K (RealNovikovSeries K) ((c : K)⁻¹);
    cinv * (F (bSeq Λ K n a c b k) + (F b) * (a ⟨k+1, hk⟩)) := by
  simp [bSeq, hk]

lemma bSeq_lt_n (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (k : ℕ) (hk : n ≤ k) : bSeq Λ K n a c b k = 0 := by
  induction k with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hk
    subst hn0; simp [bSeq]
  | succ k ih =>
    have hlt : ¬ (k + 1 < n) := by omega
    simp [bSeq, hlt]

lemma bSeq_eq_formula (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K) (k : ℕ) (hk : k < n) :
    bSeq Λ K n a c b k =
    ∑ j : Fin (k + 1),
      (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (k + 1 - j.val) *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[k + 1 - j.val] b *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[k - j.val]
        (a ⟨j.val, lt_of_lt_of_le j.is_lt (Nat.succ_le_of_lt hk)⟩) := by
  let F : RealNovikovSeries K →+* RealNovikovSeries K :=
    Novikov.frobeniusRingHom (Λ := Λ) (A := K)
  let cinv : RealNovikovSeries K :=
    algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
  have hF_cinv : F cinv = cinv := frobenius_algebraMap _
  induction k with
  | zero =>
    have h0n : 0 < n := by omega
    rw [bSeq_zero Λ K n a c b h0n]
    dsimp [cinv, F]
    simp
  | succ k ih =>
    have hk1n : k + 1 < n := hk
    have hk_n : k < n := Nat.lt_of_succ_lt hk
    rw [bSeq_succ Λ K n a c b k hk1n, ih hk_n]
    rw [mul_add, map_sum F, Finset.mul_sum]
    have h_split : (∑ j : Fin (k + 2),
        cinv ^ (k + 2 - j.val) *
          ((F : RealNovikovSeries K → RealNovikovSeries K))^[k + 2 - j.val] b *
        ((F : RealNovikovSeries K → RealNovikovSeries K))^[(k + 1) - j.val]
          (a ⟨j.val, lt_of_lt_of_le j.is_lt (Nat.succ_le_of_lt hk1n)⟩)) =
      (∑ j : Fin (k + 1),
        cinv ^ (k + 2 - j.val) *
          ((F : RealNovikovSeries K → RealNovikovSeries K))^[k + 2 - j.val] b *
        ((F : RealNovikovSeries K → RealNovikovSeries K))^[(k + 1) - j.val]
          (a ⟨j.val, lt_of_lt_of_le j.is_lt (Nat.succ_le_of_lt hk_n)⟩)) +
      cinv * (F b) * (a ⟨k + 1, hk1n⟩) := by
      rw [Fin.sum_univ_castSucc]
      simp [cinv, F]
    rw [h_split]
    change (∑ i : Fin (k+1), cinv * F (cinv ^ (k + 1 - i.val) * (F^[k + 1 - i.val] b) *
        F^[k - i.val] (a ⟨i.val, lt_of_lt_of_le i.is_lt (Nat.succ_le_of_lt hk_n)⟩))) +
        cinv * (F b * a ⟨k + 1, hk1n⟩) = _
    have hsum : (∑ i : Fin (k+1),
        cinv * F (cinv ^ (k + 1 - i.val) * (F^[k + 1 - i.val] b) *
          F^[k - i.val] (a ⟨i.val, lt_of_lt_of_le i.is_lt (Nat.succ_le_of_lt hk_n)⟩))) =
      (∑ j : Fin (k+1),
        cinv ^ (k + 2 - j.val) * (F^[k + 2 - j.val] b) *
          F^[k + 1 - j.val] (a ⟨j.val, lt_of_lt_of_le j.is_lt (Nat.succ_le_of_lt hk_n)⟩)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [F.map_mul, F.map_mul, F.map_pow, hF_cinv]
      rw [← Function.iterate_succ_apply' F, ← Function.iterate_succ_apply' F]
      have hi : i.val ≤ k := Nat.le_of_lt_succ i.is_lt
      have hk1 : (k + 1 - i.val).succ = k + 2 - i.val := by omega
      have hk2 : (k - i.val).succ = k + 1 - i.val := by omega
      have hk1_pow : k + 1 - i.val + 1 = k + 2 - i.val := by omega
      rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      rw [hk1, hk2, hk1_pow]
    rw [hsum]
    rw [← mul_assoc]

lemma bSeq_last_eq_contractionOperator (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*) [Field K]
    (n : ℕ) (hn : 1 ≤ n) (a : Fin n → RealNovikovSeries K) (c : Kˣ)
    (b : RealNovikovSeries K) (h_gb : contractionOperator Λ K n a c b = b) :
    bSeq Λ K n a c b (n - 1) = b := by
  have hn0 : n - 1 < n := by omega
  rw [bSeq_eq_formula Λ K n a c b (n - 1) hn0]
  have hn_eq : n - 1 + 1 = n := by omega
  -- Reindex formula sum to Fin n using the map j ↦ ⟨j.val, lt_of_lt_of_le j.is_lt
  -- (Nat.succ_le_of_lt hn0)⟩
  -- This map is a bijection Fin (n-1+1) ≃ Fin n
  let φ : Fin (n-1+1) → Fin n := fun j =>
    ⟨j.val, lt_of_lt_of_le j.is_lt (Nat.succ_le_of_lt hn0)⟩
  have hφ_val (j : Fin (n-1+1)) : (φ j).val = j.val := rfl
  have hφ_inj : Function.Injective φ := by
    intro x y h; ext; simpa [φ] using congr_arg Fin.val h
  have hφ_surj : Function.Surjective φ := by
    intro i
    refine ⟨⟨i.val, ?_⟩, ?_⟩
    · have hi : i.val < n := i.is_lt
      omega
    · ext; simp [φ]
  have hsum : (∑ j : Fin (n-1+1),
      (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ ((n-1)+1 - j.val) *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[((n-1)+1 - j.val)] b *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[((n-1)-j.val)]
        (a (φ j))) = (∑ i : Fin n,
      (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ (n - i.val) *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[n - i.val] b *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[n - 1 - i.val] (a i)) := by
    have h_inj : ∀ (a : Fin (n-1+1)) (ha : a ∈ (Finset.univ : Finset (Fin (n-1+1)))),
        ∀ (b : Fin (n-1+1)) (hb : b ∈ (Finset.univ : Finset (Fin (n-1+1)))),
        (fun j _ => φ j) a ha = (fun j _ => φ j) b hb → a = b := by
      intro a ha b hb h
      have h' : φ a = φ b := by simpa using h
      exact hφ_inj h'
    have h_surj : ∀ (b : Fin n) (hb : b ∈ (Finset.univ : Finset (Fin n))),
        ∃ (a : Fin (n-1+1)) (ha : a ∈ (Finset.univ : Finset (Fin (n-1+1)))),
        (fun j _ => φ j) a ha = b := by
      intro b hb
      rcases hφ_surj b with ⟨a, ha⟩
      refine ⟨a, Finset.mem_univ _, ?_⟩
      simp [ha]
    exact Finset.sum_bij (fun j _ => φ j)
      (by intro j hj; simp)
      h_inj h_surj
      (by intro j hj; simp [φ, hn_eq])
  have hsum' : (∑ j : Fin (n-1+1),
      (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ ((n-1)+1 - j.val) *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[((n-1)+1 - j.val)] b *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[((n-1)-j.val)]
        (a ⟨j.val, lt_of_lt_of_le j.is_lt (Nat.succ_le_of_lt hn0)⟩)) =
    (∑ j : Fin (n-1+1),
      (algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)) ^ ((n-1)+1 - j.val) *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[((n-1)+1 - j.val)] b *
      (Novikov.frobeniusRingHom (Λ := Λ) (A := K))^[((n-1)-j.val)]
        (a (φ j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [φ]
  rw [hsum', hsum]
  -- Goal is now exactly contractionOperator = b
  simpa [contractionOperator] using h_gb

/-- Sum over `Fin n` minus the last element equals sum over `Fin (n-1)` via
natural embedding. Used to reindex sums in the Frobenius eigenvector proof. -/
private lemma fin_erase_last_sum {α : Type*} [AddCommMonoid α] (n : ℕ)
    (hn : 1 ≤ n) (f : Fin n → α) :
    ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨n-1, by omega⟩), f i =
    ∑ k : Fin (n-1), f ⟨k.val, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change ∑ i ∈ Finset.univ.erase (Fin.last m), f i = ∑ k : Fin m, f k.castSucc
  rw [Fin.univ_castSuccEmb, Finset.erase_cons, Finset.sum_map]
  rfl

lemma exists_frobenius_eigenvector_of_fixed_point (Λ : ℝ) [hΛ1 : Fact (Λ > 1)] (K : Type*)
    [Field K] (M : NovikovIsocrystal (Λ := Λ) K) (m : M.M) (_hm : m ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (h_linrel : (M.frobeniusEquiv^[n] m) = ∑ i : Fin n, a i • (M.frobeniusEquiv^[i] m))
    (h_indep : LinearIndependent (RealNovikovSeries K)
      (fun (i : Fin n) => (M.frobeniusEquiv^[i] m)))
    (h_gb : contractionOperator Λ K n a c b = b) (hb : b ≠ 0) :
    ∃ (m' : M.M) (_hm' : m' ≠ 0),
      M.frobeniusEquiv m' = (algebraMap K (RealNovikovSeries K) (c : K)) • m' := by
  have hn_pos : 0 < n := by omega
  -- Shorthand for Frobenius, constant scalar, its inverse, and the b_i sequence
  let F : RealNovikovSeries K →+* RealNovikovSeries K :=
    Novikov.frobeniusRingHom (Λ := Λ) (A := K)
  let c' : RealNovikovSeries K :=
    algebraMap K (RealNovikovSeries K) (c : K)
  let cinv : RealNovikovSeries K :=
    algebraMap K (RealNovikovSeries K) ((c : K)⁻¹)
  have h_c'_cinv : c' * cinv = 1 := by
    dsimp [c', cinv]; simp
  let b_i (i : Fin n) : RealNovikovSeries K := bSeq Λ K n a c b i.val
  -- Recurrence relations satisfied by b_i
  have h_rec0 : c' * (b_i ⟨0, hn_pos⟩) = F b * (a ⟨0, hn_pos⟩) := by
    dsimp [b_i]
    rw [bSeq_zero Λ K n a c b hn_pos]
    calc
      c' * (cinv * (F b) * (a ⟨0, hn_pos⟩)) = (c' * cinv) * (F b) * (a ⟨0, hn_pos⟩) := by ring
      _ = 1 * (F b) * (a ⟨0, hn_pos⟩) := by rw [h_c'_cinv]
      _ = F b * (a ⟨0, hn_pos⟩) := by simp
  have h_rec_succ (k : ℕ) (hk : k + 1 < n) :
      c' * (b_i ⟨k + 1, hk⟩) = F (b_i ⟨k, Nat.lt_of_succ_lt hk⟩) + F b * (a ⟨k + 1, hk⟩) := by
    dsimp [b_i]
    rw [bSeq_succ Λ K n a c b k hk]
    calc
      c' * (cinv * (F (bSeq Λ K n a c b k) + F b * (a ⟨k + 1, hk⟩))) =
          (c' * cinv) * (F (bSeq Λ K n a c b k) + F b * (a ⟨k + 1, hk⟩)) := by ring
      _ = 1 * (F (bSeq Λ K n a c b k) + F b * (a ⟨k + 1, hk⟩)) := by rw [h_c'_cinv]
      _ = F (bSeq Λ K n a c b k) + F b * (a ⟨k + 1, hk⟩) := by simp
  -- b_{n-1} = b
  have h_b_last : b_i ⟨n - 1, by omega⟩ = b :=
    bSeq_last_eq_contractionOperator Λ K n hn a c b h_gb
  -- Define candidate eigenvector
  let m' : M.M := ∑ i : Fin n, b_i i • (M.frobeniusEquiv^[i] m)
  have hm'_ne_zero : m' ≠ 0 := by
    intro hm'_zero
    have h_all_zero : ∀ i : Fin n, b_i i = 0 := by
      classical
      let l : (Fin n) →₀ RealNovikovSeries K := {
        support := Finset.univ.filter (fun i => b_i i ≠ 0)
        toFun := b_i
        mem_support_toFun := fun i => by simp
      }
      have h_lc0 : Finsupp.linearCombination (RealNovikovSeries K)
          (fun (i : Fin n) => (M.frobeniusEquiv^[i] m)) l = 0 := by
        dsimp [Finsupp.linearCombination, Finsupp.sum, l]
        calc
          ((Finset.univ : Finset (Fin n)).filter (fun i => b_i i ≠ 0)).sum
              (fun x => b_i x • (M.frobeniusEquiv^[x] m))
              = (Finset.univ : Finset (Fin n)).sum (fun x =>
                (if b_i x ≠ 0 then b_i x • (M.frobeniusEquiv^[x] m) else 0)) := by
            rw [Finset.sum_filter]
          _ = (Finset.univ : Finset (Fin n)).sum (fun x => b_i x • (M.frobeniusEquiv^[x] m)) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hx : b_i x = 0
            · simp [hx]
            · simp [hx]
          _ = (∑ x : Fin n, b_i x • (M.frobeniusEquiv^[x] m)) := by simp
          _ = m' := rfl
          _ = 0 := hm'_zero
      have h_l0 : l = 0 := by
        have h_inj : Function.Injective (Finsupp.linearCombination (RealNovikovSeries K)
            (fun (i : Fin n) => (M.frobeniusEquiv^[i] m))) := h_indep
        apply h_inj
        rw [h_lc0, map_zero]
      intro i
      have : l i = 0 := by simpa using congrFun (congrArg DFunLike.coe h_l0) i
      simpa [l] using this
    have hlast := h_all_zero ⟨n - 1, by omega⟩
    rw [h_b_last] at hlast
    exact hb hlast
  have hm'_eq : M.frobeniusEquiv m' = c' • m' := by
    dsimp [m']
    have hLHS : M.frobeniusEquiv (∑ i : Fin n, b_i i • (M.frobeniusEquiv^[i] m)) =
        ∑ i : Fin n, F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m) := by
      calc
        M.frobeniusEquiv (∑ i : Fin n, b_i i • (M.frobeniusEquiv^[i] m)) =
            ∑ i : Fin n, M.frobeniusEquiv (b_i i • (M.frobeniusEquiv^[i] m)) :=
              map_sum M.frobeniusEquiv _ _
        _ = ∑ i : Fin n, F (b_i i) • M.frobeniusEquiv (M.frobeniusEquiv^[i] m) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [M.frobeniusEquiv.map_smulₛₗ]
        _ = ∑ i : Fin n, F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Function.iterate_succ_apply' M.frobeniusEquiv i.val]
    have hRHS : c' • (∑ i : Fin n, b_i i • (M.frobeniusEquiv^[i] m)) =
        ∑ i : Fin n, (c' * b_i i) • (M.frobeniusEquiv^[i] m) := by
      simp [Finset.smul_sum, smul_smul]
    rw [hLHS, hRHS]
    -- Show LHS sum equals RHS sum
    have h_diff_eq : (∑ i : Fin n, F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) -
        (∑ i : Fin n, (c' * b_i i) • (M.frobeniusEquiv^[i] m)) = 0 := by
      -- We prove the equality by expressing both sides as linear combinations of
      -- frobeniusEquiv^[j] m,
      -- then showing each coefficient equals c' * b_j by the recurrence relations.
      -- Use the identity: frobeniusEquiv^{i.val+1} m = M.frobeniusEquiv (frobeniusEquiv^{i.val}
      -- m) for i < n-1,
      -- and frobeniusEquiv^n m = Σ a_j • frobeniusEquiv^j m for the last term.
      --
      -- Strategy: split LHS into (i = last) + rest, expand last using h_linrel,
      -- then reorganize terms by the index of frobeniusEquiv^[j] m.
      let last_idx : Fin n := ⟨n-1, by omega⟩
      have h_last_val : last_idx.val + 1 = n := by
        dsimp [last_idx]
        omega
      have h_sum_split : (∑ i : Fin n, F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) =
          (F b • (M.frobeniusEquiv^[n] m)) +
          ((Finset.univ : Finset (Fin n)).erase last_idx).sum (fun i =>
            F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) := by
        calc
          (∑ i : Fin n, F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m))
              = ((Finset.univ : Finset (Fin n)).erase last_idx).sum (fun i =>
                F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) +
                F (b_i last_idx) • (M.frobeniusEquiv^[last_idx.val + 1] m) := by
            have htemp := (Finset.univ : Finset (Fin n)).sum_erase_add
              (fun i => F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m))
              (Finset.mem_univ last_idx)
            rw [← htemp]
          _ = ((Finset.univ : Finset (Fin n)).erase last_idx).sum (fun i =>
                F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) +
                (F b • (M.frobeniusEquiv^[n] m)) := by
            simp [last_idx, h_b_last, h_last_val]
          _ = (F b • (M.frobeniusEquiv^[n] m)) +
              ((Finset.univ : Finset (Fin n)).erase last_idx).sum (fun i =>
                F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) := by rw [add_comm]
      rw [h_sum_split, h_linrel]
      simp_rw [Finset.smul_sum, smul_smul]
      -- Now the expression is:
      --   (∑ j:Fin n, (F b * a j) • frobeniusEquiv^[j] m)                          [call this SB]
      -- + (∑ i in univ.erase last_idx, F (b_i i) • frobeniusEquiv^[i.val+1] m)     [call this SA]
      -- - (∑ i:Fin n, (c' * b_i i) • frobeniusEquiv^[i] m)                         [call this SC]
      -- = 0
      -- Note: SA sums over i ≠ last_idx, with frobeniusEquiv^[i.val+1] where i.val ∈ {0,...,n-2}.
      -- So frobeniusEquiv indices in SA are {1,...,n-1}.
      -- Reindex SA: replace i with Fin.pred (or use a bijection from Fin (n-1) to Fin
      -- n \ {last_idx})
      -- Specifically, for each k : Fin (n-1), Fin.castSucc k is in Fin n and not last_idx.
      -- Also, (Fin.castSucc k).val + 1 = (Fin.succ k).val.
      -- So SA = ∑_{k:Fin (n-1)} F (b_i (Fin.castSucc k)) • frobeniusEquiv^[Fin.succ k] m
      -- Then the total coefficient of frobeniusEquiv^[j] m for j ≠ 0 is:
      --   (F b * a j) + F (b_i (Fin.castSucc (j.pred ...))) - (c' * b_i j)
      -- which equals 0 by h_rec_succ.
      -- And for j = 0, coefficient is (F b * a 0) - (c' * b_i 0) = 0 by h_rec0.
      --
      -- To formalize, we write everything as a sum over Fin n, gathering coefficients.
      -- This is a purely algebraic identity; we use abel/ring to simplify.
      have h_expr_eq_zero : (
          (∑ j : Fin n, (F b * a j) • (M.frobeniusEquiv^[j] m)) +
          ((Finset.univ : Finset (Fin n)).erase last_idx).sum (fun i =>
            F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) -
          (∑ i : Fin n, (c' * b_i i) • (M.frobeniusEquiv^[i] m))) = 0 := by
        have h_split (g : Fin n → M.M) : (∑ j : Fin n, g j) = g ⟨0, hn_pos⟩ +
            ∑ j : Fin (n-1), g ⟨j.val + 1, by omega⟩ := by
          rcases Nat.exists_eq_succ_of_ne_zero hn_pos.ne' with ⟨m, hm⟩
          subst hm; exact Fin.sum_univ_succ _
        have h1 := h_split (fun j => (F b * a j) • (M.frobeniusEquiv^[j.val] m))
        have h2 := h_split (fun j => (c' * b_i j) • (M.frobeniusEquiv^[j.val] m))
        rw [h1, h2]
        --
        -- Now we need to relate SA to a sum over Fin (n-1)
        have h_SA_eq : ((Finset.univ : Finset (Fin n)).erase last_idx).sum (fun i =>
            F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m)) =
            (∑ k : Fin (n-1), F (b_i ⟨k.val, by omega⟩) • (M.frobeniusEquiv^[k.val + 1] m)) :=
          fin_erase_last_sum n hn (fun i => F (b_i i) • (M.frobeniusEquiv^[i.val + 1] m))
        rw [h_SA_eq]
        have h_zero_term : ((F b * a ⟨0, hn_pos⟩) • (M.frobeniusEquiv^[0] m) -
            (c' * b_i ⟨0, hn_pos⟩) • (M.frobeniusEquiv^[0] m)) = 0 := by
          have h_eq_m : (F b * a ⟨0, hn_pos⟩) = c' * (b_i ⟨0, hn_pos⟩) := by
            rw [h_rec0]
          rw [h_eq_m, sub_self]
        have h_sum_zero :
            (∑ k : Fin (n-1), (F b * a ⟨k.val + 1, by omega⟩) • (M.frobeniusEquiv^[k.val + 1] m)) +
                          (∑ k : Fin (n-1),
                            F (b_i ⟨k.val, by omega⟩) • (M.frobeniusEquiv^[k.val + 1] m)) -
                          (∑ k : Fin (n-1), (c' * b_i ⟨k.val + 1, by omega⟩) •
                            (M.frobeniusEquiv^[k.val + 1] m)) = 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          have hk_lt : k.val + 1 < n := by
            have hk' := k.is_lt
            omega
          have hrec : c' * b_i ⟨k.val + 1, by omega⟩ =
              F (b_i ⟨k.val, by omega⟩) + F b * a ⟨k.val + 1, by omega⟩ :=
            h_rec_succ k.val hk_lt
          dsimp [b_i] at hrec ⊢
          rw [← add_smul, ← sub_smul, hrec]
          have h_eq_zero : F b * a ⟨k.val + 1, hk_lt⟩ + F (bSeq Λ K n a c b k.val) -
            (F (bSeq Λ K n a c b k.val) + F b * a ⟨k.val + 1, hk_lt⟩) = 0 := by abel
          rw [h_eq_zero, zero_smul]
        -- We just need to rearrange the terms to match h_zero_term + h_sum_zero
        calc
          (F b * a ⟨0, hn_pos⟩) • (M.frobeniusEquiv^[0] m) +
            ∑ j : Fin (n-1), (F b * a ⟨j.val + 1, by omega⟩) • (M.frobeniusEquiv^[j.val + 1] m) +
              ∑ k : Fin (n-1), F (b_i ⟨k.val, by omega⟩) • (M.frobeniusEquiv^[k.val + 1] m) -
            ((c' * b_i ⟨0, hn_pos⟩) • (M.frobeniusEquiv^[0] m) +
              ∑ j : Fin (n-1), (c' * b_i ⟨j.val + 1, by omega⟩) • (M.frobeniusEquiv^[j.val + 1] m))
          _ = ((F b * a ⟨0, hn_pos⟩) • (M.frobeniusEquiv^[0] m) -
              (c' * b_i ⟨0, hn_pos⟩) • (M.frobeniusEquiv^[0] m)) +
              ((∑ j : Fin (n-1), (F b * a ⟨j.val + 1, by omega⟩) •
                (M.frobeniusEquiv^[j.val + 1] m)) +
               (∑ k : Fin (n-1), F (b_i ⟨k.val, by omega⟩) • (M.frobeniusEquiv^[k.val + 1] m)) -
               (∑ j : Fin (n-1), (c' * b_i ⟨j.val + 1, by omega⟩) •
                 (M.frobeniusEquiv^[j.val + 1] m))) := by abel
          _ = 0 + 0 := by rw [h_zero_term, h_sum_zero]
          _ = 0 := add_zero 0
      rw [h_expr_eq_zero]
    apply sub_eq_zero.mp
    exact h_diff_eq
  exact ⟨m', hm'_ne_zero, hm'_eq⟩

end BSeq

end Novikov
