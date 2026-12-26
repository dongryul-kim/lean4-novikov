module

public import Novikov.Series.Basic -- shake: keep (coefficients)
import Novikov.Series.Finite -- shake: keep (one-variable finiteness criterion)
public import Novikov.Series.Ring -- shake: keep (series ring)
public import Novikov.Series.Map -- shake: keep (coefficient maps)
import Novikov.Series.Exact -- shake: keep (map_exact)
public import Novikov.Series.OneVar.Basic -- shake: keep (one-variable coefficients)
public import Novikov.Series.OneVar.Filtration
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The filtration topology on one-variable Novikov series

The subgroups in `Novikov.Series.OneVar.Filtration` form a neighborhood basis at zero.
For a Cauchy filter, all coefficients below any given cutoff stabilize simultaneously.
The resulting coefficient function is a Novikov series and is the limit of the filter.

## Main declarations

* `OneVarNovikovSeries.hasBasis_nhds_zero` and `OneVarNovikovSeries.tendsto_iff` describe
  the complete nonarchimedean topology.
* `OneVarNovikovSeries.continuous_coefficient` and `continuous_lmap`: continuity results.
* `isClosedEmbedding_map`: injective maps on coefficients induce closed embeddings.
-/

@[expose] public section

open Pointwise Filter Topology

namespace Novikov

variable {A : Type*} {S : Type*} [SetLike S ℝ] {Γ : S}

/-- The additive group filter basis of filtrations. -/
@[reducible]
def filtrationBasis (Γ : S) (A : Type*) [AddCommGroup A] :
    AddGroupFilterBasis (OneVarNovikovSeries Γ A) := by
  refine addGroupFilterBasisOfComm {s | ∃ D : ℝ, s = (filtration Γ A D : Set _)}
    ⟨_, 0, rfl⟩ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩
    exact ⟨_, ⟨max D E, rfl⟩, fun _ hf =>
      ⟨filtration_antitone (le_max_left D E) hf, filtration_antitone (le_max_right D E) hf⟩⟩
  · rintro _ ⟨D, rfl⟩
    exact (filtration Γ A D).zero_mem
  · rintro _ ⟨D, rfl⟩
    refine ⟨_, ⟨D, rfl⟩, ?_⟩
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact (filtration Γ A D).add_mem hf hg
  · rintro _ ⟨D, rfl⟩
    exact ⟨_, ⟨D, rfl⟩, fun _ hf => (filtration Γ A D).neg_mem hf⟩

/-- The ring filter basis of filtrations. -/
@[reducible]
noncomputable def ringFiltrationBasis [AddSubmonoidClass S ℝ] (Γ : S) (A : Type*) [Ring A] :
    RingFilterBasis (OneVarNovikovSeries Γ A) where
  toAddGroupFilterBasis := filtrationBasis Γ A
  mul' := by
    rintro _ ⟨D, rfl⟩
    refine ⟨_, ⟨max D 0, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, h, hh, rfl⟩
    exact filtration_mul_mono (le_add_of_le_of_nonneg (le_max_left _ _) (le_max_right _ _)) hg hh
  mul_left' := by
    rintro x _ ⟨D, rfl⟩
    obtain ⟨E, hx⟩ := exists_filtration x
    exact ⟨_, ⟨D - E, rfl⟩, fun _ hy => filtration_mul_mono (add_sub_cancel E D).ge hx hy⟩
  mul_right' := by
    rintro x _ ⟨D, rfl⟩
    obtain ⟨E, hx⟩ := exists_filtration x
    exact ⟨_, ⟨D - E, rfl⟩, fun _ hy => filtration_mul_mono (sub_add_cancel D E).ge hy hx⟩

section AddCommGroup

variable [AddCommGroup A]

instance : TopologicalSpace (OneVarNovikovSeries Γ A) := (filtrationBasis Γ A).topology

/-- The filtration, indexed by its real threshold, is a neighborhood basis at zero. -/
lemma OneVarNovikovSeries.hasBasis_nhds_zero :
    (𝓝 (0 : OneVarNovikovSeries Γ A)).HasBasis (fun _ : ℝ => True)
      (fun D => (filtration Γ A D : Set (OneVarNovikovSeries Γ A))) := by
  apply (filtrationBasis Γ A).nhds_zero_hasBasis.to_hasBasis
  · rintro _ ⟨D, rfl⟩
    exact ⟨D, trivial, Set.Subset.rfl⟩
  · exact fun D _ => ⟨_, ⟨D, rfl⟩, Set.Subset.rfl⟩

lemma isOpen_filtration (D : ℝ) :
    IsOpen (filtration Γ A D : Set (OneVarNovikovSeries Γ A)) := by
  let := (filtrationBasis Γ A).isTopologicalAddGroup
  exact (filtration Γ A D).isOpen_of_mem_nhds
    ((filtrationBasis Γ A).mem_nhds_zero ⟨D, rfl⟩)

instance OneVarNovikovSeries.instNonarchimedeanAddGroup :
    NonarchimedeanAddGroup (OneVarNovikovSeries Γ A) where
  toIsTopologicalAddGroup := (filtrationBasis Γ A).isTopologicalAddGroup
  is_nonarchimedean U hU := by
    obtain ⟨D, -, h⟩ := OneVarNovikovSeries.hasBasis_nhds_zero.mem_iff.mp hU
    exact ⟨⟨filtration Γ A D, isOpen_filtration D⟩, h⟩

instance : UniformSpace (OneVarNovikovSeries Γ A) :=
  IsTopologicalAddGroup.rightUniformSpace (OneVarNovikovSeries Γ A)

instance : IsUniformAddGroup (OneVarNovikovSeries Γ A) :=
  isUniformAddGroup_of_addCommGroup

namespace OneVarNovikovSeries

/-- Convergence is eventual agreement with the limit below each cutoff. -/
lemma tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → OneVarNovikovSeries Γ A}
    {f : OneVarNovikovSeries Γ A} :
    Tendsto u l (𝓝 f) ↔ ∀ D : ℝ, ∀ᶠ i in l, ∀ d : Γ, (d : ℝ) < D →
      (u i).coefficient d = f.coefficient d := by
  rw [← tendsto_sub_nhds_zero_iff, hasBasis_nhds_zero.tendsto_right_iff]
  simp only [true_implies, SetLike.mem_coe, mem_filtration, coefficient_sub, sub_eq_zero]

/-- Below each cutoff, coefficients of a Cauchy filter stabilize simultaneously. -/
lemma exists_stable_coefficients {F : Filter (OneVarNovikovSeries Γ A)} (hF : Cauchy F) :
    ∃ c : Γ → A, ∀ D : ℝ, ∀ᶠ g in F, ∀ d : Γ, (d : ℝ) < D → g.coefficient d = c d := by
  have := hF.1
  have h (D : ℝ) : ∃ f : OneVarNovikovSeries Γ A, ∀ᶠ g in F, g - f ∈ filtration Γ A D := by
    obtain ⟨M, hM, h⟩ := ((filtrationBasis Γ A).cauchy_iff.mp hF).2 _ ⟨D, rfl⟩
    obtain ⟨f, hf⟩ := hF.1.nonempty_of_mem hM
    exact ⟨f, mem_of_superset hM (h f hf)⟩
  choose f hf using h
  refine ⟨fun d => (f (d + 1 : ℝ)).coefficient d, fun D => (hf D).mono ?_⟩
  intro g hg d hd
  obtain ⟨x, hx, hx'⟩ := ((hf D).and (hf (d + 1 : ℝ))).exists
  have hgx : g - x ∈ filtration Γ A D := by
    simpa only [sub_sub_sub_cancel_right] using (filtration Γ A D).sub_mem hg hx
  exact (coefficient_eq_of_sub_mem_filtration hgx hd).trans
    (coefficient_eq_of_sub_mem_filtration hx' (lt_add_one _))

/-- One-variable Novikov series are complete. -/
instance : CompleteSpace (OneVarNovikovSeries Γ A) where
  complete {F} hF := by
    have := hF.1
    obtain ⟨c, hc⟩ := exists_stable_coefficients hF
    have hn : IsNovikovSeries (fun d : Unit → Γ => c (d ())) := by
      refine isNovikovFinite_unit_iff_finite_lt.mpr fun D => ?_
      obtain ⟨g, hg⟩ := (hc D).exists
      refine (isNovikovFinite_unit_iff_finite_lt.mp g.isNovikovFinite_support D).subset ?_
      exact fun d hd => ⟨fun h => hd.1 ((hg (d ()) hd.2).symm.trans h), hd.2⟩
    exact ⟨⟨_, hn⟩, tendsto_id'.mp (tendsto_iff.mpr hc)⟩

end OneVarNovikovSeries

/-- The intersection of all filtrations is `{0}`, so the uniformity separates points. -/
instance : T2Space (OneVarNovikovSeries Γ A) := by
  apply ((filtrationBasis Γ A).t2Space_iff_sInter_subset rfl).mpr
  intro f hf
  refine NovikovSeries.ext fun d => ?_
  have h : f ∈ filtration Γ A ((d () : ℝ) + 1) := Set.mem_sInter.mp hf _ ⟨_, rfl⟩
  exact h d (lt_add_one _)

/-- If consecutive differences are eventually in arbitrarily small filtrations,
then the sequence is Cauchy. -/
lemma cauchySeq_of_succ_diff_filtration (b_seq : ℕ → OneVarNovikovSeries Γ A)
    (h_succ : ∀ D : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      b_seq (n + 1) - b_seq n ∈ filtration Γ A D) : CauchySeq b_seq := by
  apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
  exact OneVarNovikovSeries.hasBasis_nhds_zero.tendsto_right_iff.mpr
    fun D _ => eventually_atTop.mpr (h_succ D)

namespace OneVarNovikovSeries

variable [TopologicalSpace A]

/-- Coefficient evaluation is locally constant, hence continuous for any topology on `A`. -/
@[fun_prop]
lemma continuous_coefficient (d : Γ) :
    Continuous (fun f : OneVarNovikovSeries Γ A => f.coefficient d) := by
  refine continuous_iff_continuousAt.mpr fun f => tendsto_nhds_of_eventually_eq ?_
  exact (tendsto_iff.mp (tendsto_id (x := 𝓝 f)) (d + 1 : ℝ)).mono fun _ h => h d (lt_add_one _)

variable [ZeroMemClass S ℝ]

@[fun_prop]
lemma continuous_constantCoeff : Continuous (constantCoeff : OneVarNovikovSeries Γ A → A) :=
  continuous_coefficient 0

@[fun_prop]
lemma continuous_constantCoeffLinearMap (R : Type*) [Semiring R] [Module R A] :
    Continuous (constantCoeffLinearMap R : OneVarNovikovSeries Γ A →ₗ[R] A) :=
  continuous_constantCoeff

end OneVarNovikovSeries

instance OneVarNovikovSeries.instIsLinearTopology {R : Type*} [Ring R] [Module R A] :
    IsLinearTopology R (OneVarNovikovSeries Γ A) :=
  IsLinearTopology.mk_of_hasBasis R (s := filtrationSubmodule R)
    OneVarNovikovSeries.hasBasis_nhds_zero

end AddCommGroup

/-- `lmap f` is continuous in the filtration topology for any linear map `f`. -/
@[fun_prop]
lemma continuous_lmap {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Continuous (lmap (Γ := Γ) (ι := Unit) f) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, OneVarNovikovSeries.hasBasis_nhds_zero.tendsto_iff
    OneVarNovikovSeries.hasBasis_nhds_zero]
  intro D _
  refine ⟨D, trivial, ?_⟩
  intro x hx d hd
  rw [lmap_apply, hx d hd, map_zero]

/-- The image of a coefficientwise additive map is closed in the filtration topology. -/
lemma isClosed_range_map [AddCommGroup A] {B : Type*} [AddCommGroup B] (f : A →+ B) :
    IsClosed (Set.range (Novikov.map (Γ := Γ) (ι := Unit) f) :
      Set (OneVarNovikovSeries Γ B)) := by
  let q := QuotientAddGroup.mk' f.range
  change IsClosed ((Novikov.map (Γ := Γ) (ι := Unit) f).range : Set (OneVarNovikovSeries Γ B))
  rw [map_exact f q (QuotientAddGroup.ker_mk' _).symm]
  exact isClosed_singleton.preimage (continuous_lmap q.toIntLinearMap)

/-- An injection of coefficient groups induces a closed embedding of series. -/
lemma isClosedEmbedding_map {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) :
    Topology.IsClosedEmbedding (Novikov.map (Γ := Γ) (ι := Unit) f) := by
  refine ⟨⟨?_, map_injective f hf⟩, isClosed_range_map f⟩
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  apply OneVarNovikovSeries.hasBasis_nhds_zero.eq_of_same_basis
  apply (OneVarNovikovSeries.hasBasis_nhds_zero.comap _).congr (fun _ => Iff.rfl)
  intro D _
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, OneVarNovikovSeries.mem_filtration,
    OneVarNovikovSeries.coefficient_map, map_eq_zero_iff _ hf]

instance OneVarNovikovSeries.instNonarchimedeanRing [AddSubmonoidClass S ℝ] [Ring A] :
    NonarchimedeanRing (OneVarNovikovSeries Γ A) where
  toIsTopologicalRing := (ringFiltrationBasis Γ A).isTopologicalRing
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

end Novikov
