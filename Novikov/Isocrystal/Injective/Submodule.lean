module

public import Novikov.Isocrystal.Basic
public import Novikov.Series.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
public import Novikov.Series.Module
public import Novikov.Series.OneVar -- shake: keep (direct API dependency)
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
public import Mathlib.Analysis.SpecificLimits.Basic
import Novikov.Series.Finite -- shake: keep (direct API dependency)
import Novikov.Series.Multiplication -- shake: keep (direct API dependency)
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Frobenius-limit submodule lemma (Lemma 3.6)

By [Lemma 3.6](https://arxiv.org/abs/2402.17852), a closed `A`-submodule of `M₀⟪t⟫`
stable under Frobenius and `t^d`-shifts has the form `S₀⟪t⟫` for some `A`-submodule `S₀ ⊆ M₀`.
-/

@[expose] public section

namespace Novikov
variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]

section FrobeniusLimit

variable {A : Type*} [CommRing A] {M₀ : Type*} [AddCommGroup M₀] [Module A M₀]

/-- Given an `A`-submodule `S₀ ⊆ M₀`, the corresponding `A`-submodule of
`RealNovikovSeries M₀` consisting of series whose every coefficient lies in `S₀`. -/
def submoduleSeries (S₀ : Submodule A M₀) : Submodule A (RealNovikovSeries M₀) where
  carrier := { s | ∀ d, s.val d ∈ S₀ }
  zero_mem' := by intro d; exact S₀.zero_mem
  add_mem' {s t} hs ht d := by
    change s.val d + t.val d ∈ S₀
    exact S₀.add_mem (hs d) (ht d)
  smul_mem' a s hs d := by
    rw [smul_val_apply]
    exact S₀.smul_mem a (hs d)

@[simp]
lemma mem_submoduleSeries {S₀ : Submodule A M₀} {s : RealNovikovSeries M₀} :
    s ∈ submoduleSeries S₀ ↔ ∀ d, s.val d ∈ S₀ := Iff.rfl

/-- Hypotheses for Lemma 3.6: closed `A`-submodule of `RealNovikovSeries M₀`
stable under the Frobenius and under multiplication by every monomial `t^d`. -/
structure FrobeniusLimitHyp (S : Submodule A (RealNovikovSeries M₀)) : Prop where
  closed : IsClosed (S : Set (RealNovikovSeries M₀))
  stable_F : ∀ s ∈ S, frobenius Λ s ∈ S
  stable_shift : ∀ (d : ℝ) (s : RealNovikovSeries M₀),
    s ∈ S →
    (novikovMonomial (1 : A) (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩) : RealNovikovSeries A) •
      s ∈ S

/-- Iteration of the Frobenius map: `(F^k s).val d = s.val (d / Λ^k)`. -/
lemma frobenius_iterate_val (s : RealNovikovSeries M₀) (k : ℕ)
    (d : Unit → (⊤ : AddSubgroup ℝ)) :
    ((frobenius Λ)^[k] s).val d =
      s.val (fun _ : Unit => ⟨(d () : ℝ) / Λ ^ k, AddSubgroup.mem_top _⟩) := by
  induction k generalizing d with
  | zero =>
    simp [Function.iterate_zero_apply, pow_zero, div_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', frobenius_apply_val, ih]
    apply congr_arg
    funext i; rcases i
    apply Subtype.ext
    change (d ()).val / Λ / Λ ^ k = (d ()).val / Λ ^ (k + 1)
    rw [pow_succ, ← div_div, div_right_comm]

/-- If a series `s` is in filtration `0` (vanishes for `d() < 0`), then the iterated
Frobenius `F^k s` converges in the `t`-adic topology to the constant series of its
degree-0 coefficient. -/
lemma frobenius_iterate_tendsto_const (s : RealNovikovSeries M₀)
    (h_filt : s ∈ filtration (⊤ : AddSubgroup ℝ) M₀ 0) :
    Filter.Tendsto (fun k => ((frobenius Λ)^[k] s : RealNovikovSeries M₀))
      Filter.atTop
      (nhds (novikovMonomial (s.val (0 : Unit → (⊤ : AddSubgroup ℝ)))
        (0 : Unit → (⊤ : AddSubgroup ℝ)) : RealNovikovSeries M₀)) := by
  -- The positive support has a uniform gap above zero, independent of the filtration cutoff.
  let T : Set (Unit → (⊤ : AddSubgroup ℝ)) := {d | s.val d ≠ 0 ∧ 0 < (d () : ℝ)}
  have hT : hasNovikovFiniteness T :=
    hasNovikovFiniteness.subset (T := fnSupport s.val) s.property fun _ hd => hd.1
  obtain ⟨ε, hε, hmin⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ T, ε ≤ (d () : ℝ) := by
    by_cases hne : T.Nonempty
    · obtain ⟨d, hd, hmin⟩ := hT.exists_min_unit hne
      exact ⟨d (), hd.2, hmin⟩
    · exact ⟨1, zero_lt_one, fun d hd => (hne ⟨d, hd⟩).elim⟩
  set c : RealNovikovSeries M₀ := novikovMonomial (s.val 0) 0
  have hsc : s - c ∈ filtration (⊤ : AddSubgroup ℝ) M₀ ε := by
    intro d hd
    change s.val d - (if d = 0 then s.val 0 else 0) = 0
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0, hd0, sub_self]
    rw [ite_eq_right hd0, sub_zero]
    by_contra hne
    have hpos : 0 < (d () : ℝ) := by
      refine lt_of_le_of_ne (le_of_not_gt fun h => hne (h_filt d h)) ?_
      intro h
      apply hd0
      funext i
      cases i
      exact Subtype.ext h.symm
    exact hd.not_ge (hmin d ⟨hne, hpos⟩)
  have hfix : frobenius Λ c = c :=
    (frobenius_fixed_points (Λ := Λ) c).mpr ⟨s.val 0, rfl⟩
  have hgrowth : Filter.Tendsto (fun k : ℕ => Λ ^ k * ε) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hε (tendsto_pow_atTop_atTop_of_one_lt hΛ1.out)
  rw [← Filter.tendsto_sub_const_iff c, sub_self,
    (filtrationBasis (⊤ : AddSubgroup ℝ) M₀).nhds_zero_hasBasis.tendsto_right_iff]
  rintro V ⟨D, rfl⟩
  refine (hgrowth.eventually_ge_atTop D).mono fun k hk => ?_
  have h := frobenius_iterate_filtration (Λ := Λ) (s - c) ε hsc k
  rw [iterate_map_sub, Function.iterate_fixed hfix] at h
  exact filtration_mono hk h

/-- For a series in `S` vanishing below degree 0, the constant series with its
degree-0 coefficient also lies in `S`. -/
lemma const_coeff_mem_S (S : Submodule A (RealNovikovSeries M₀))
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (s : RealNovikovSeries M₀) (hs : s ∈ S)
    (h_filt : s ∈ filtration (⊤ : AddSubgroup ℝ) M₀ 0) :
    (novikovMonomial (s.val (0 : Unit → (⊤ : AddSubgroup ℝ)))
      (0 : Unit → (⊤ : AddSubgroup ℝ)) : RealNovikovSeries M₀) ∈ S := by
  -- Each F^k s lies in S (by Frobenius stability), and F^k s tends to the constant series.
  -- Closedness of S finishes the proof.
  have h_seq : ∀ k, ((frobenius Λ)^[k] s : RealNovikovSeries M₀) ∈ S := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hS.stable_F _ ih
  have h_tend := frobenius_iterate_tendsto_const (Λ := Λ) s h_filt
  exact hS.closed.mem_of_tendsto h_tend (Filter.Eventually.of_forall h_seq)

/-- The projection submodule `S₀ ⊆ M₀` from `S ⊆ RealNovikovSeries M₀`:
all `m : M₀` such that the constant series `m` belongs to `S`. -/
def constantTermSubmodule (S : Submodule A (RealNovikovSeries M₀)) : Submodule A M₀ where
  carrier := { m | (novikovMonomial m (0 : Unit → (⊤ : AddSubgroup ℝ))
    : RealNovikovSeries M₀) ∈ S }
  zero_mem' := by
    change (novikovMonomial (0 : M₀) (0 : Unit → (⊤ : AddSubgroup ℝ))
      : RealNovikovSeries M₀) ∈ S
    have h : (novikovMonomial (0 : M₀) (0 : Unit → (⊤ : AddSubgroup ℝ))
        : RealNovikovSeries M₀) = 0 := by
      ext d
      simp [novikovMonomial]
    rw [h]; exact S.zero_mem
  add_mem' {m n} hm hn := by
    change (novikovMonomial (m + n) (0 : Unit → (⊤ : AddSubgroup ℝ))
      : RealNovikovSeries M₀) ∈ S
    have h : (novikovMonomial (m + n) (0 : Unit → (⊤ : AddSubgroup ℝ))
        : RealNovikovSeries M₀) =
        (novikovMonomial m (0 : Unit → (⊤ : AddSubgroup ℝ)) : RealNovikovSeries M₀) +
        (novikovMonomial n (0 : Unit → (⊤ : AddSubgroup ℝ)) : RealNovikovSeries M₀) := by
      ext d
      by_cases hd : d = (0 : Unit → (⊤ : AddSubgroup ℝ))
      · subst hd
        simp [novikovMonomial]
      · simp [novikovMonomial, hd]
    rw [h]; exact S.add_mem hm hn
  smul_mem' a m hm := by
    change (novikovMonomial (a • m) (0 : Unit → (⊤ : AddSubgroup ℝ))
      : RealNovikovSeries M₀) ∈ S
    have h_eq : (novikovMonomial (a • m) 0 : RealNovikovSeries M₀) =
        a • (novikovMonomial m 0 : RealNovikovSeries M₀) := by
      ext d; rw [smul_val_apply]; simp [novikovMonomial]
    rw [h_eq]
    exact S.smul_mem a hm

private lemma FrobeniusLimitHyp.shift_mem {S : Submodule A (RealNovikovSeries M₀)}
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (d : Unit → (⊤ : AddSubgroup ℝ))
    {s : RealNovikovSeries M₀} (hs : s ∈ S) :
    (novikovMonomial (1 : A) d : RealNovikovSeries A) • s ∈ S := by
  have hd : (fun _ : Unit => ⟨(d () : ℝ), AddSubgroup.mem_top _⟩
      : Unit → (⊤ : AddSubgroup ℝ)) = d := by
    funext i
    cases i
    rfl
  have h := hS.stable_shift (d () : ℝ) s hs
  rwa [hd] at h

private lemma FrobeniusLimitHyp.monomial_mem {S : Submodule A (RealNovikovSeries M₀)}
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (d : Unit → (⊤ : AddSubgroup ℝ))
    {m : M₀} (hm : m ∈ constantTermSubmodule S) : novikovMonomial m d ∈ S := by
  have h := hS.shift_mem d (s := novikovMonomial m 0) hm
  change novikovSeriesMul (novikovMonomial (1 : A) d) (novikovMonomial m 0)
    (Novikov.smulAddHom (A := A) (M := M₀)) ∈ S at h
  rw [novikovSeriesMul_monomial, add_zero] at h
  simpa only [Novikov.smulAddHom, _root_.smulAddHom_apply, one_smul] using h

/-- Every monomial `(s.val d) • t^d` of a series `s` lying in
`submoduleSeries (constantTermSubmodule S)`
is itself in `S`. -/
lemma monomial_mem_S (S : Submodule A (RealNovikovSeries M₀)) (hS : FrobeniusLimitHyp (Λ := Λ) S)
    (s : RealNovikovSeries M₀) (hs : s ∈ submoduleSeries (constantTermSubmodule S))
    (d : Unit → (⊤ : AddSubgroup ℝ)) :
    (novikovMonomial (s.val d) d : RealNovikovSeries M₀) ∈ S :=
  hS.monomial_mem d (hs d)

/-- Shift the lowest possible degree to zero before taking the Frobenius limit. -/
private lemma coeff_mem_of_mem_filtration (S : Submodule A (RealNovikovSeries M₀))
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (s : RealNovikovSeries M₀) (hs : s ∈ S)
    (d : Unit → (⊤ : AddSubgroup ℝ)) (hf : s ∈ filtration (⊤ : AddSubgroup ℝ) M₀ (d () : ℝ)) :
    s.val d ∈ constantTermSubmodule S := by
  let t : RealNovikovSeries M₀ := novikovMonomial (1 : A) (-d) • s
  have hval (e : Unit → (⊤ : AddSubgroup ℝ)) : t.val e = s.val (d + e) := by
    have h := novikovSeriesMul_left_monomial (1 : A) s Novikov.smulAddHom (-d) (d + e)
    rw [neg_add_cancel_left] at h
    exact h.trans (one_smul A (s.val (d + e)))
  have ht : t ∈ filtration (⊤ : AddSubgroup ℝ) M₀ 0 := by
    intro e he
    rw [hval]
    exact hf (d + e) (add_lt_of_neg_right (d () : ℝ) he)
  have h := const_coeff_mem_S S hS t (hS.shift_mem (-d) hs) ht
  rw [hval, add_zero] at h
  exact h

/-- The finite sum of all terms of `s` strictly below `D`. -/
private noncomputable def sumBelow (s : RealNovikovSeries M₀) (D : ℝ) : RealNovikovSeries M₀ :=
  ∑ d ∈ (finite_support_below s D).toFinset, novikovMonomial (s.val d) d

private lemma sumBelow_val (s : RealNovikovSeries M₀) (D : ℝ) (d : Unit → (⊤ : AddSubgroup ℝ)) :
    (sumBelow s D).val d = if (d () : ℝ) < D then s.val d else 0 := by
  change NovikovSeries.coefficientLinearMap ℤ d (sumBelow s D) = _
  rw [sumBelow, map_sum]
  simp only [NovikovSeries.coefficientLinearMap_apply, novikovMonomial_apply]
  rw [Finset.sum_ite_eq _ d s.val]
  by_cases h : s.val d = 0 <;> simp [h]

/-- Every coefficient of an element of `S` gives a constant series in `S`.
At the least counterexample, subtracting all lower terms leaves an element of `S`
whose leading coefficient can be extracted by the Frobenius limit. -/
lemma coeff_mem_S (S : Submodule A (RealNovikovSeries M₀)) (hS : FrobeniusLimitHyp (Λ := Λ) S)
    (s : RealNovikovSeries M₀) (hs : s ∈ S) (d : Unit → (⊤ : AddSubgroup ℝ)) :
    (novikovMonomial (s.val d) (0 : Unit → (⊤ : AddSubgroup ℝ)) : RealNovikovSeries M₀) ∈ S := by
  let bad : Set (Unit → (⊤ : AddSubgroup ℝ)) := {e | s.val e ∉ constantTermSubmodule S}
  have hbad : hasNovikovFiniteness bad := by
    refine hasNovikovFiniteness.subset (T := fnSupport s.val) s.property ?_
    intro e he hzero
    apply he
    rw [hzero]
    exact (constantTermSubmodule S).zero_mem
  change s.val d ∈ constantTermSubmodule S
  by_contra hd
  obtain ⟨e, he, hmin⟩ := hbad.exists_min_unit ⟨d, hd⟩
  have hsum : sumBelow s (e () : ℝ) ∈ S := by
    unfold sumBelow
    apply S.sum_mem
    intro f hf
    apply hS.monomial_mem
    by_contra h
    have hlt : (f () : ℝ) < (e () : ℝ) :=
      ((finite_support_below s (e () : ℝ)).mem_toFinset.mp hf).2
    exact hlt.not_ge (hmin f h)
  have hrest : s - sumBelow s (e () : ℝ) ∈ filtration (⊤ : AddSubgroup ℝ) M₀ (e () : ℝ) := by
    intro f hf
    change s.val f - (sumBelow s (e () : ℝ)).val f = 0
    rw [sumBelow_val, ite_eq_left hf, sub_self]
  have h := coeff_mem_of_mem_filtration S hS _ (S.sub_mem hs hsum) e hrest
  change s.val e - (sumBelow s (e () : ℝ)).val e ∈ constantTermSubmodule S at h
  rw [sumBelow_val, ite_eq_right (lt_irrefl _), sub_zero] at h
  exact he h

/--
Lemma 3.6: If `S ⊆ M₀⟪t⟫` is a closed `A`-submodule
stable under `F` and under `t^d`-shifts, then `S = (constantTermSubmodule S)⟪t⟫`.
-/
lemma frobenius_limit (S : Submodule A (RealNovikovSeries M₀))
    (hS : FrobeniusLimitHyp (Λ := Λ) S) :
    S = submoduleSeries (constantTermSubmodule S) := by
  apply le_antisymm
  · intro s hs d
    exact coeff_mem_S (Λ := Λ) S hS s hs d
  · intro s hs
    have hmem (D : ℝ) : sumBelow s D ∈ S := by
      unfold sumBelow
      exact S.sum_mem fun d _ => monomial_mem_S S hS s hs d
    have ht : Filter.Tendsto (sumBelow s) Filter.atTop (nhds s) := by
      rw [← Filter.tendsto_sub_const_iff s, sub_self,
        (filtrationBasis (⊤ : AddSubgroup ℝ) M₀).nhds_zero_hasBasis.tendsto_right_iff]
      rintro V ⟨D, rfl⟩
      refine (Filter.eventually_ge_atTop D).mono ?_
      intro E hE d hd
      change (sumBelow s E).val d - s.val d = 0
      rw [sumBelow_val, ite_eq_left (lt_of_lt_of_le hd hE), sub_self]
    exact hS.closed.mem_of_tendsto ht (Filter.Eventually.of_forall hmem)

end FrobeniusLimit

end Novikov
