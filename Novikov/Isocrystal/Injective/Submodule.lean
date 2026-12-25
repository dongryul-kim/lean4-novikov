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
  carrier := { s | ∀ d, s.coeff d ∈ S₀ }
  zero_mem' := by intro d; exact S₀.zero_mem
  add_mem' {s t} hs ht d := by
    change s.coeff d + t.coeff d ∈ S₀
    exact S₀.add_mem (hs d) (ht d)
  smul_mem' a s hs d := by
    rw [NovikovSeries.coeff_smul]
    exact S₀.smul_mem a (hs d)

@[simp]
lemma mem_submoduleSeries {S₀ : Submodule A M₀} {s : RealNovikovSeries M₀} :
    s ∈ submoduleSeries S₀ ↔ ∀ d, s.coeff d ∈ S₀ := Iff.rfl

/-- Series with coefficients in a submodule are exactly the image of its inclusion. -/
lemma mem_submoduleSeries_iff_mem_range {P : Submodule A M₀} {s : RealNovikovSeries M₀} :
    s ∈ submoduleSeries P ↔
      s ∈ LinearMap.range (lmapNovikov (⊤ : AddSubgroup ℝ) (ι := Unit) P.subtype) := by
  constructor
  · intro h
    let t : (Unit → (⊤ : AddSubgroup ℝ)) → P := fun d => ⟨s d, h d⟩
    have ht : IsNovikovSeries t :=
      s.isNovikovSeries.of_support_subset fun _ hd hzero => hd (Subtype.ext hzero)
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩ d
    exact (t d).property

/-- Hypotheses for Lemma 3.6: closed `A`-submodule of `RealNovikovSeries M₀`
stable under the Frobenius and under multiplication by every monomial `t^d`. -/
structure FrobeniusLimitHyp (S : Submodule A (RealNovikovSeries M₀)) : Prop where
  closed : IsClosed (S : Set (RealNovikovSeries M₀))
  stable_F : ∀ s ∈ S, frobenius Λ s ∈ S
  stable_shift : ∀ (d : ℝ) (s : RealNovikovSeries M₀),
    s ∈ S →
    (NovikovSeries.monomial (1 : A) (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩) :
      RealNovikovSeries A) • s ∈ S

/-- Iteration of the Frobenius map: `(F^k s).coeff d = s.coeff (d / Λ^k)`. -/
lemma frobenius_iterate_val (s : RealNovikovSeries M₀) (k : ℕ)
    (d : Unit → (⊤ : AddSubgroup ℝ)) :
    ((frobenius Λ)^[k] s).coeff d =
      s.coeff (fun _ : Unit => ⟨(d () : ℝ) / Λ ^ k, AddSubgroup.mem_top _⟩) := by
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
      (nhds (NovikovSeries.monomial (s.coeff (0 : Unit → (⊤ : AddSubgroup ℝ)))
        (0 : Unit → (⊤ : AddSubgroup ℝ)) : RealNovikovSeries M₀)) := by
  let c : RealNovikovSeries M₀ := OneVarNovikovSeries.monomial (s.coeff 0) 0
  have hpos : OneVarNovikovSeries.IsPositive (s - c) := by
    intro d hd
    rw [OneVarNovikovSeries.coefficient_sub, OneVarNovikovSeries.coefficient_monomial]
    rcases (show d ≤ 0 from hd).lt_or_eq with hlt | rfl
    · rw [ite_eq_right hlt.ne, sub_zero]
      exact (OneVarNovikovSeries.mem_filtration _ _).mp h_filt d hlt
    · rw [ite_eq_left rfl, sub_eq_zero]
      rfl
  obtain ⟨ε, hε, hsc⟩ := OneVarNovikovSeries.isPositive_iff_exists_mem_filtration.mp hpos
  have hfix : frobenius Λ c = c :=
    (frobenius_fixed_points (Λ := Λ) c).mpr ⟨s.coeff 0, rfl⟩
  have hgrowth : Filter.Tendsto (fun k : ℕ => Λ ^ k * ε) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hε (tendsto_pow_atTop_atTop_of_one_lt hΛ1.out)
  change Filter.Tendsto _ _ (nhds c)
  rw [← Filter.tendsto_sub_const_iff c, sub_self,
    OneVarNovikovSeries.hasBasis_nhds_zero.tendsto_right_iff]
  intro D _
  refine (hgrowth.eventually_ge_atTop D).mono fun k hk => ?_
  have h := frobenius_iterate_filtration (Λ := Λ) (s - c) ε hsc k
  rw [iterate_map_sub, Function.iterate_fixed hfix] at h
  exact filtration_mono hk h

/-- For a series in `S` vanishing below degree 0, the constant series with its
degree-0 coefficient also lies in `S`. -/
lemma const_coeff_mem_S (S : Submodule A (RealNovikovSeries M₀))
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (s : RealNovikovSeries M₀) (hs : s ∈ S)
    (h_filt : s ∈ filtration (⊤ : AddSubgroup ℝ) M₀ 0) :
    (NovikovSeries.monomial (s.coeff (0 : Unit → (⊤ : AddSubgroup ℝ)))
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
noncomputable def constantTermSubmodule (S : Submodule A (RealNovikovSeries M₀)) :
    Submodule A M₀ :=
  S.comap (toNovikovSeriesLinear (⊤ : AddSubgroup ℝ))

@[simp]
lemma mem_constantTermSubmodule {S : Submodule A (RealNovikovSeries M₀)} {m : M₀} :
    m ∈ constantTermSubmodule S ↔ NovikovSeries.monomial m 0 ∈ S := Iff.rfl

private lemma FrobeniusLimitHyp.shift_mem {S : Submodule A (RealNovikovSeries M₀)}
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (d : Unit → (⊤ : AddSubgroup ℝ))
    {s : RealNovikovSeries M₀} (hs : s ∈ S) :
    (NovikovSeries.monomial (1 : A) d : RealNovikovSeries A) • s ∈ S := by
  have hd : (fun _ : Unit => ⟨(d () : ℝ), AddSubgroup.mem_top _⟩
      : Unit → (⊤ : AddSubgroup ℝ)) = d := by
    funext i
    cases i
    rfl
  have h := hS.stable_shift (d () : ℝ) s hs
  rwa [hd] at h

private lemma FrobeniusLimitHyp.monomial_mem {S : Submodule A (RealNovikovSeries M₀)}
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (d : Unit → (⊤ : AddSubgroup ℝ))
    {m : M₀} (hm : m ∈ constantTermSubmodule S) : NovikovSeries.monomial m d ∈ S := by
  have h := hS.shift_mem d (s := NovikovSeries.monomial m 0) hm
  change NovikovSeries.convolution (NovikovSeries.monomial (1 : A) d) (NovikovSeries.monomial m 0)
    (Novikov.smulAddHom (A := A) (M := M₀)) ∈ S at h
  rw [NovikovSeries.monomial_convolution_monomial, add_zero] at h
  simpa only [Novikov.smulAddHom, _root_.smulAddHom_apply, one_smul] using h

/-- Every monomial `(s.coeff d) • t^d` of a series `s` lying in
`submoduleSeries (constantTermSubmodule S)`
is itself in `S`. -/
lemma monomial_mem_S (S : Submodule A (RealNovikovSeries M₀)) (hS : FrobeniusLimitHyp (Λ := Λ) S)
    (s : RealNovikovSeries M₀) (hs : s ∈ submoduleSeries (constantTermSubmodule S))
    (d : Unit → (⊤ : AddSubgroup ℝ)) :
    (NovikovSeries.monomial (s.coeff d) d : RealNovikovSeries M₀) ∈ S :=
  hS.monomial_mem d (hs d)

/-- Shift the lowest possible degree to zero before taking the Frobenius limit. -/
private lemma coeff_mem_of_mem_filtration (S : Submodule A (RealNovikovSeries M₀))
    (hS : FrobeniusLimitHyp (Λ := Λ) S) (s : RealNovikovSeries M₀) (hs : s ∈ S)
    (d : Unit → (⊤ : AddSubgroup ℝ)) (hf : s ∈ filtration (⊤ : AddSubgroup ℝ) M₀ (d () : ℝ)) :
    s.coeff d ∈ constantTermSubmodule S := by
  let t : RealNovikovSeries M₀ := NovikovSeries.monomial (1 : A) (-d) • s
  have hval (e : Unit → (⊤ : AddSubgroup ℝ)) : t.coeff e = s.coeff (d + e) := by
    have h := NovikovSeries.monomial_convolution (1 : A) s Novikov.smulAddHom (-d) (d + e)
    rw [neg_add_cancel_left] at h
    exact h.trans (one_smul A (s.coeff (d + e)))
  have ht : t ∈ filtration (⊤ : AddSubgroup ℝ) M₀ 0 := by
    intro e he
    rw [hval]
    exact hf (d + e) (add_lt_of_neg_right (d () : ℝ) he)
  have h := const_coeff_mem_S S hS t (hS.shift_mem (-d) hs) ht
  rw [hval, add_zero] at h
  exact h

/-- The finite sum of all terms of `s` strictly below `D`. -/
private noncomputable def sumBelow (s : RealNovikovSeries M₀) (D : ℝ) : RealNovikovSeries M₀ :=
  ∑ d ∈ (finite_support_below s D).toFinset, NovikovSeries.monomial (s.coeff d) d

private lemma coeff_sumBelow (s : RealNovikovSeries M₀) (D : ℝ) (d : Unit → (⊤ : AddSubgroup ℝ)) :
    (sumBelow s D).coeff d = if (d () : ℝ) < D then s.coeff d else 0 := by
  simp only [sumBelow, NovikovSeries.coeff_sum, NovikovSeries.coeff_monomial]
  rw [Finset.sum_ite_eq _ d s.coeff]
  by_cases h : s.coeff d = 0 <;> simp [h]

/-- Every coefficient of an element of `S` gives a constant series in `S`.
At the least counterexample, subtracting all lower terms leaves an element of `S`
whose leading coefficient can be extracted by the Frobenius limit. -/
lemma coeff_mem_S (S : Submodule A (RealNovikovSeries M₀)) (hS : FrobeniusLimitHyp (Λ := Λ) S)
    (s : RealNovikovSeries M₀) (hs : s ∈ S) (d : Unit → (⊤ : AddSubgroup ℝ)) :
    NovikovSeries.monomial (s d) (0 : Unit → (⊤ : AddSubgroup ℝ)) ∈ S := by
  let bad : Set (Unit → (⊤ : AddSubgroup ℝ)) := {e | s.coeff e ∉ constantTermSubmodule S}
  have hbad : IsNovikovFinite bad := by
    refine s.isNovikovFinite_support.subset ?_
    intro e he hzero
    apply he
    rw [hzero]
    exact (constantTermSubmodule S).zero_mem
  change s.coeff d ∈ constantTermSubmodule S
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
    change s.coeff f - (sumBelow s (e () : ℝ)).coeff f = 0
    rw [coeff_sumBelow, ite_eq_left hf, sub_self]
  have h := coeff_mem_of_mem_filtration S hS _ (S.sub_mem hs hsum) e hrest
  change s.coeff e - (sumBelow s (e () : ℝ)).coeff e ∈ constantTermSubmodule S at h
  rw [coeff_sumBelow, ite_eq_right (lt_irrefl _), sub_zero] at h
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
      change (sumBelow s E).coeff d - s.coeff d = 0
      rw [coeff_sumBelow, ite_eq_left (lt_of_lt_of_le hd hE), sub_self]
    exact hS.closed.mem_of_tendsto ht (Filter.Eventually.of_forall hmem)

end FrobeniusLimit

end Novikov
