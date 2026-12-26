module

public import Novikov.Isocrystal.Basic
public import Novikov.Series.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
public import Novikov.Series.Module
public import Novikov.Series.OneVar -- shake: keep (filtration topology)
public import Novikov.Series.OneVar.Filtration -- shake: keep (filtration depths)
import Novikov.Series.OneVar.Truncation -- shake: keep (truncation API)
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Finite -- shake: keep (direct API dependency)
import Novikov.Series.Convolution -- shake: keep (monomial shifts)
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Iterate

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
  carrier := {s | ∀ d, s d ∈ S₀}
  zero_mem' _ := S₀.zero_mem
  add_mem' hs ht d := S₀.add_mem (hs d) (ht d)
  smul_mem' a _ hs d := S₀.smul_mem a (hs d)

@[simp]
lemma mem_submoduleSeries {S₀ : Submodule A M₀} {s : RealNovikovSeries M₀} :
    s ∈ submoduleSeries S₀ ↔ ∀ d, s d ∈ S₀ := Iff.rfl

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
  simpa only [NovikovSeries.monomial_smul_monomial, add_zero, one_smul] using
    hS.shift_mem d (s := NovikovSeries.monomial m 0) hm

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
  have hval (e : Unit → (⊤ : AddSubgroup ℝ)) : t e = s (d + e) := by
    have h := NovikovSeries.monomial_convolution (1 : A) s (smulAddHom A M₀) (-d) (d + e)
    rw [neg_add_cancel_left] at h
    exact h.trans (one_smul A (s.coeff (d + e)))
  have ht : t ∈ filtration (⊤ : AddSubgroup ℝ) M₀ 0 := by
    intro e he
    rw [hval]
    exact hf (d + e) (add_lt_of_neg_right (d () : ℝ) he)
  have h := const_coeff_mem_S S hS t (hS.shift_mem (-d) hs) ht
  rw [NovikovSeries.coeff_apply, hval, add_zero] at h
  exact h

open OneVarNovikovSeries in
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
  have hsum : truncLT (e () : ℝ) s ∈ S := by
    rw [truncLT_eq_sum]
    refine S.sum_mem fun f hf => hS.monomial_mem (oneVarExponent f) ?_
    by_contra h
    exact ((Set.Finite.mem_toFinset _).mp hf).2.not_ge (hmin (oneVarExponent f) h)
  have h := coeff_mem_of_mem_filtration S hS _ (S.sub_mem hs hsum) e
    (sub_truncLT_mem_filtration _ s)
  change s e - (truncLT (e () : ℝ) s).coefficient (e ()) ∈ constantTermSubmodule S at h
  rw [coefficient_truncLT, ite_eq_right (lt_irrefl _), sub_zero] at h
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
    apply hS.closed.mem_of_tendsto (OneVarNovikovSeries.hasSum_monomial s)
    exact Filter.Eventually.of_forall fun _ =>
      S.sum_mem fun d _ => monomial_mem_S S hS s hs (oneVarExponent d)

end FrobeniusLimit

end Novikov
