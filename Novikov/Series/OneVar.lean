module

public import Novikov.Series.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Finite -- shake: keep (direct API dependency)
public import Novikov.Series.Ring -- shake: keep (direct API dependency)
public import Novikov.Series.Exact -- shake: keep (direct API dependency)
public import Novikov.Series.OneVar.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Linarith

/-!
# The filtration topology on one-variable Novikov series

This file equips the one-variable series of `Novikov.Series.OneVar.Basic` with
their nonarchimedean filtration topology. It proves completeness, Hausdorffness, continuity of
coefficient maps and coefficientwise linear maps, and linearity of the topology.

## Main declarations

* `filtration`: series supported above a prescribed threshold.
* `filtrationBasis` and `ringFiltrationBasis`: additive and ring filter bases.
* `OneVarNovikovSeries.continuous_coefficient` and `continuous_lmap`: continuity results.
* `isClosedEmbedding_map`: injective maps on coefficients induce closed embeddings.
* `filtrationSubmodule` and `is_linear_topology`: the linear-topology
  formulation.
-/

@[expose] public section

open Pointwise Filter Topology

namespace Novikov

variable {ι A : Type*} [Fintype ι]
variable {S : Type*} [SetLike S ℝ] {Γ : S}

/-- The additive subgroup of series with support bounded below by `D`. -/
def filtration (Γ : S) (A : Type*) [AddCommGroup A] (D : ℝ) :
    AddSubgroup (OneVarNovikovSeries Γ A) where
  carrier := {f | ∀ d : Unit → Γ, (d () : ℝ) < D → f d = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg d hd := by
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    rw [hf d hd, hg d hd, add_zero]
  neg_mem' hf d hd := by
    simp only [AddSubgroup.coe_neg, Pi.neg_apply]
    rw [hf d hd, neg_zero]

namespace OneVarNovikovSeries

variable [AddCommGroup A]

/-- A series belongs to the filtration exactly when its direct coefficients
below the threshold vanish. -/
@[simp]
lemma mem_filtration (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    f ∈ filtration Γ A D ↔
      ∀ d : Γ, (d : ℝ) < D → f.coefficient d = 0 := by
  exact ⟨fun hf d => hf (oneVarExponent d), fun hf d => hf (d ())⟩

/-- Membership in the filtration is a lower bound on the exponents in the support. -/
lemma mem_filtration_iff_forall_mem_support (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    f ∈ filtration Γ A D ↔ ∀ d ∈ f.support, D ≤ (d : ℝ) := by
  rw [mem_filtration]
  constructor
  · intro h d hd
    exact le_of_not_gt fun hlt => (mem_support f d).mp hd (h d hlt)
  · intro h d hd
    by_contra hne
    exact hd.not_ge (h d ((mem_support f d).mpr hne))

/-- Series whose difference lies in a filtration have equal direct coefficients
below its threshold. -/
lemma coefficient_eq_of_sub_mem_filtration
    {f g : OneVarNovikovSeries Γ A} {D : ℝ}
    (h : f - g ∈ filtration Γ A D) {d : Γ} (hd : (d : ℝ) < D) :
    f.coefficient d = g.coefficient d := by
  simpa only [coefficient_sub, sub_eq_zero] using (mem_filtration _ _).mp h d hd

variable {f : OneVarNovikovSeries Γ A}

/-- Novikov finiteness upgrades strict positivity to a uniform positive lower bound. -/
lemma isPositive_iff_exists_mem_filtration :
    f.IsPositive ↔ ∃ ε : ℝ, 0 < ε ∧ f ∈ filtration Γ A ε := by
  constructor
  · intro h
    by_cases hf : f = 0
    · subst f
      exact ⟨1, zero_lt_one, (filtration _ _ _).zero_mem⟩
    obtain ⟨d, hd, hle⟩ := exists_isLeast_support hf
    exact ⟨d, lt_of_not_ge fun h₀ => (mem_support f d).mp hd (h d h₀),
      (mem_filtration_iff_forall_mem_support _ _).mpr fun _ he => hle he⟩
  · rintro ⟨ε, hε, h⟩ d hd
    exact (mem_filtration _ _).mp h d (lt_of_le_of_lt hd hε)

variable [ZeroMemClass S ℝ]

lemma mem_filtration_minExponent (f : OneVarNovikovSeries Γ A) :
    f ∈ filtration Γ A f.minExponent :=
  (mem_filtration _ _).mpr fun _ hd => coefficient_eq_zero_of_lt_minExponent hd

lemma isPositive_iff : f.IsPositive ↔ f ∈ filtration Γ A 0 ∧ f.constantCoeff = 0 := by
  rw [mem_filtration]
  constructor
  · exact fun h => ⟨fun d hd => h d (le_of_lt hd), h 0 le_rfl⟩
  · rintro ⟨h, h₀⟩ d hd
    rcases (show d ≤ 0 from hd).lt_or_eq with hlt | rfl
    · exact h d hlt
    · exact h₀

lemma IsPositive.minExponent_pos (h : f.IsPositive) (hf : f ≠ 0) : 0 < f.minExponent :=
  lt_of_not_ge fun hle => f.leadingCoeff_ne_zero hf (h _ hle)

end OneVarNovikovSeries

/-- For a one-variable Novikov series, the set of exponents with nonzero coefficient
and value strictly below `D` is finite. -/
lemma finite_support_below [AddCommGroup A] (s : OneVarNovikovSeries Γ A) (D : ℝ) :
    ({d : Unit → Γ | s.val d ≠ 0 ∧ (d () : ℝ) < D} : Set _).Finite := by
  let s_w : Unit → ℝ := fun _ => 1
  have h_eq : {d : Unit → Γ | s.val d ≠ 0 ∧ (d () : ℝ) < D} =
      {d | s.val d ≠ 0 ∧ ∑ i, s_w i * (d i : ℝ) < D} := by
    ext d; simp [s_w]
  rw [h_eq]; exact s.prop s_w (fun _ => zero_lt_one) D

lemma filtration_mono [AddCommGroup A] {D₁ D₂ : ℝ} (h : D₁ ≤ D₂) :
    filtration Γ A D₂ ≤ filtration Γ A D₁ := by
  intro f hf d hd
  exact hf d (lt_of_lt_of_le hd h)

lemma filtration_eq_of_sub_mem [AddCommGroup A] {f g : OneVarNovikovSeries Γ A} {D : ℝ}
    (h : f - g ∈ filtration Γ A D) (d : Unit → Γ) (hd : (d () : ℝ) < D) : f d = g d := by
  simpa [Pi.sub_apply, sub_eq_zero] using h d hd

lemma filtration_mul [AddSubmonoidClass S ℝ] [CommRing A] {D₁ D₂ : ℝ} :
    (filtration Γ A D₁ : Set (OneVarNovikovSeries Γ A)) * (filtration Γ A D₂ : Set _) ⊆
      (filtration Γ A (D₁ + D₂) : Set _) := by
  rintro f ⟨g, hg, h, hh, rfl⟩ d hd
  simp only [novikovMul_val, novikovMulFun]
  apply Finset.sum_eq_zero
  rintro ⟨d1, d2⟩ hp
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
  rcases hp with ⟨hsum, hg_nz, hh_nz⟩
  have h_lt : (d1 () : ℝ) < D₁ ∨ (d2 () : ℝ) < D₂ := by
    have h_eq' : (d1 () : ℝ) + (d2 () : ℝ) = (d () : ℝ) := by
      simpa [Pi.add_apply] using congrArg (fun f : Unit → Γ => (f () : ℝ)) hsum
    by_contra h_not
    push Not at h_not
    have : (d1 () : ℝ) + (d2 () : ℝ) ≥ D₁ + D₂ := add_le_add h_not.1 h_not.2
    rw [h_eq'] at this
    linarith
  cases h_lt with
  | inl h1 => rw [hg d1 h1, zero_mul]
  | inr h2 => rw [hh d2 h2, mul_zero]

lemma exists_filtration [AddCommGroup A] (f : OneVarNovikovSeries Γ A) :
    ∃ D : ℝ, f ∈ filtration Γ A D := by
  obtain ⟨D, hD⟩ := hasNovikovFiniteness.exists_weighted_lower_bound f.property
    (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨D, fun d hd => ?_⟩
  by_contra h
  exact hd.not_ge (by simpa using hD d h)

/-- The filter basis of filtrations. -/
@[reducible]
def filtrationBasis (Γ : S) (A : Type*) [AddCommGroup A] :
    AddGroupFilterBasis (OneVarNovikovSeries Γ A) where
  sets := {s | ∃ D : ℝ, s = (filtration Γ A D : Set (OneVarNovikovSeries Γ A))}
  nonempty := ⟨(filtration Γ A 0 : Set _), ⟨0, rfl⟩⟩
  inter_sets := by
    rintro _ _ ⟨D₁, rfl⟩ ⟨D₂, rfl⟩
    use (filtration Γ A (max D₁ D₂) : Set _)
    constructor
    · use max D₁ D₂
    · intro f hf
      constructor
      · exact filtration_mono (le_max_left D₁ D₂) hf
      · exact filtration_mono (le_max_right D₁ D₂) hf
  zero' := by
    rintro _ ⟨D, rfl⟩
    exact (filtration Γ A D).zero_mem
  add' := by
    rintro _ ⟨D, rfl⟩
    refine ⟨(filtration Γ A D : Set _), ⟨D, rfl⟩, ?_⟩
    rintro f ⟨g, hg, h, hh, rfl⟩
    exact (filtration Γ A D).add_mem hg hh
  neg' := by
    rintro _ ⟨D, rfl⟩
    refine ⟨(filtration Γ A D : Set _), ⟨D, rfl⟩, ?_⟩
    intro f hf
    exact (filtration Γ A D).neg_mem hf
  conj' := by
    rintro x _ ⟨D, rfl⟩
    refine ⟨(filtration Γ A D : Set _), ⟨D, rfl⟩, ?_⟩
    intro f hf
    simp only [Set.mem_preimage, add_comm x f, add_neg_cancel_right]
    exact hf

lemma filtration_mul_mono {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
    {Γ : S} {A : Type*} [CommRing A]
    {D₁ D₂ D : ℝ} (h : D₁ + D₂ ≥ D) {x y : OneVarNovikovSeries Γ A}
    (hx : x ∈ filtration Γ A D₁) (hy : y ∈ filtration Γ A D₂) :
    x * y ∈ filtration Γ A D :=
  filtration_mono (A := A) (Γ := Γ) h (filtration_mul ⟨x, hx, y, hy, rfl⟩)

lemma one_mem_filtration_zero [AddSubmonoidClass S ℝ] [CommRing A] :
    (1 : OneVarNovikovSeries Γ A) ∈ filtration Γ A 0 := by
  rw [OneVarNovikovSeries.mem_filtration]
  intro d hd
  have h : d ≠ 0 := ne_of_lt hd
  simp [h]

lemma pow_mem_filtration [AddSubmonoidClass S ℝ] [CommRing A]
    {f : OneVarNovikovSeries Γ A} {D : ℝ} (hf : f ∈ filtration Γ A D) (n : ℕ) :
    f ^ n ∈ filtration Γ A (n * D) := by
  induction n with
  | zero => simpa using (one_mem_filtration_zero (Γ := Γ) (A := A))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact filtration_mul_mono le_rfl ih hf

/-- At degree 0, the product of two series in the 0-filtration equals the product
of their constant terms: `(f * g) 0 = f 0 * g 0`. -/
lemma filtration_zero_mul_val [AddSubmonoidClass S ℝ] [CommRing A] {f g : OneVarNovikovSeries Γ A}
    (hf : f ∈ filtration Γ A 0) (hg : g ∈ filtration Γ A 0) : (f * g) 0 = f 0 * g 0 := by
  rw [novikovMul_val, novikovMulFun]
  let S := (finite_pair_sum_eq (T1 := fnSupport f.val)
    (T2 := fnSupport g.val) f.prop g.prop (0 : Unit → Γ)).toFinset
  have h_nonneg {x : Unit → Γ} (hx : x ∈ fnSupport f.val) : 0 ≤ (x () : ℝ) :=
    not_lt.mp (fun hneg => hx (hf x hneg))
  have h_nonneg_g {x : Unit → Γ} (hx : x ∈ fnSupport g.val) : 0 ≤ (x () : ℝ) :=
    not_lt.mp (fun hneg => hx (hg x hneg))
  have h_mem (p : (Unit → Γ) × (Unit → Γ)) (hp : p ∈ S) : p = (0, 0) := by
    have hp_mem := by simpa [S] using hp
    rcases hp_mem with ⟨hsum, h1, h2⟩
    have hsum_zero : (p.1 () : ℝ) + (p.2 () : ℝ) = 0 := by
      have := congr_fun hsum ()
      simpa using congrArg (fun (x : ↥Γ) => (x : ℝ)) this
    have hd1_zero : (p.1 () : ℝ) = 0 := by
      nlinarith [h_nonneg h1, h_nonneg_g h2, hsum_zero]
    have hd2_zero : (p.2 () : ℝ) = 0 := by nlinarith
    have h1_eq : p.1 = (0 : Unit → Γ) := by
      ext x
      have hx : x = () := PUnit.ext x ()
      subst hx
      simpa using hd1_zero
    have h2_eq : p.2 = (0 : Unit → Γ) := by
      ext x
      have hx : x = () := PUnit.ext x ()
      subst hx
      simpa using hd2_zero
    exact Prod.ext h1_eq h2_eq
  by_cases hf0 : f 0 = 0
  · have h_empty : S = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, hp⟩
      have hp0 : p = (0, 0) := h_mem p hp
      subst hp0
      have hp_mem_raw : (0 : Unit → Γ) + (0 : Unit → Γ) =
          (0 : Unit → Γ) ∧ (0 : Unit → Γ) ∈ fnSupport f.val ∧ (0 : Unit → Γ) ∈ fnSupport g.val := by
        simpa [S] using hp
      exact hp_mem_raw.2.1 hf0
    dsimp [S] at *
    simp [h_empty, Finset.sum_empty, hf0, zero_mul]
  · by_cases hg0 : g 0 = 0
    · have h_empty : S = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨p, hp⟩
        have hp0 : p = (0, 0) := h_mem p hp
        subst hp0
        have hp_mem_raw : (0 : Unit → Γ) + (0 : Unit → Γ) = (0 : Unit → Γ) ∧
            (0 : Unit → Γ) ∈ fnSupport f.val ∧ (0 : Unit → Γ) ∈ fnSupport g.val := by
          simpa [S] using hp
        exact hp_mem_raw.2.2 hg0
      dsimp [S] at *
      simp [h_empty, Finset.sum_empty, hg0, mul_zero]
    · have hS_singleton : S = {(0, 0)} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun p hp => h_mem p hp⟩
        have hsum : (0 : Unit → Γ) + 0 = (0 : Unit → Γ) := add_zero _
        have h_f0 : (0 : Unit → Γ) ∈ fnSupport f.val := fun h => hf0 h
        have h_g0 : (0 : Unit → Γ) ∈ fnSupport g.val := fun h => hg0 h
        simpa [S] using And.intro hsum (And.intro h_f0 h_g0)
      dsimp [S] at *
      rw [hS_singleton, Finset.sum_singleton]

/-- The filter basis of filtrations as a ring filter basis. -/
@[reducible]
noncomputable def ringFiltrationBasis {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
    (Γ : S) (A : Type*) [CommRing A] : RingFilterBasis (OneVarNovikovSeries Γ A) where

  toAddGroupFilterBasis := filtrationBasis Γ A
  mul' := by
    rintro _ ⟨D, rfl⟩
    refine ⟨(filtration Γ A (D/2 + 1) : Set _), ⟨D/2 + 1, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, h, hh, rfl⟩
    exact filtration_mul_mono (by linarith) hg hh
  mul_left' := by
    rintro x _ ⟨D, rfl⟩
    rcases exists_filtration x with ⟨Dx, hx⟩
    refine ⟨(filtration Γ A (D - Dx + 1) : Set _), ⟨D - Dx + 1, rfl⟩, ?_⟩
    intro y hy
    exact filtration_mul_mono (by linarith) hx hy
  mul_right' := by
    rintro x _ ⟨D, rfl⟩
    rcases exists_filtration x with ⟨Dx, hx⟩
    refine ⟨(filtration Γ A (D - Dx + 1) : Set _), ⟨D - Dx + 1, rfl⟩, ?_⟩
    intro y hy
    exact filtration_mul_mono (by linarith) hy hx

instance [AddCommGroup A] : TopologicalSpace (OneVarNovikovSeries Γ A) :=
  (filtrationBasis Γ A).topology

section AddCommGroup
variable [AddCommGroup A]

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

/-- One-variable Novikov series are complete. -/
instance : CompleteSpace (OneVarNovikovSeries Γ A) where
  complete := by
    intro B hB
    let FB := filtrationBasis Γ A
    have h_cauchy : ∀ D : ℝ, ∃ M ∈ B, ∀ x ∈ M, ∀ y ∈ M, y - x ∈ filtration Γ A D := by
      intro D
      have h := (@AddGroupFilterBasis.cauchy_iff (OneVarNovikovSeries Γ A) _ FB B).1 hB
      exact h.2 (filtration Γ A D) ⟨D, rfl⟩
    let M_spec (D : ℝ) := (h_cauchy D).choose
    let hM_spec (D : ℝ) : M_spec D ∈ B ∧ ∀ x ∈ M_spec D, ∀ y ∈ M_spec D, y - x ∈ filtration Γ A D :=
      (h_cauchy D).choose_spec
    let g_spec (D : ℝ) := (hB.1.nonempty_of_mem (hM_spec D).1).choose
    let hg_spec (D : ℝ) : g_spec D ∈ M_spec D := (hB.1.nonempty_of_mem (hM_spec D).1).choose_spec
    let f_coeff (d : Unit → Γ) : A := (g_spec ((d () : ℝ) + 1)) d
    have h_coeff_stable : ∀ (d : Unit → Γ) (D : ℝ) (M : Set (OneVarNovikovSeries Γ A)),
        (d () : ℝ) < D → M ∈ B → (∀ x ∈ M, ∀ y ∈ M, y - x ∈ filtration Γ A D) →
        ∀ g ∈ M, f_coeff d = g d := by
      intro d D M hd hM_B hM_sub g hg
      let D' := (d () : ℝ) + 1
      let M' := M_spec D'
      let hM' := hM_spec D'
      let g' := g_spec D'
      let hg' := hg_spec D'
      let M_inter := M ∩ M'
      have h_inter : M_inter ∈ B := B.inter_mem hM_B hM'.1
      rcases hB.1.nonempty_of_mem h_inter with ⟨h, h_M, h_M'⟩
      have h1 : h d = g d := filtration_eq_of_sub_mem (hM_sub g hg h h_M) d hd
      have h2 : h d = g' d :=
        filtration_eq_of_sub_mem (hM'.2 g' hg' h h_M') d (by
          dsimp [D']
          linarith)
      simpa [f_coeff, g', D'] using h2.symm.trans h1
    have h_nov : isNovikovSeries f_coeff := by
      intro s hs C
      let D := C / s () + 1
      let M := M_spec D
      let hM := hM_spec D
      rcases hB.1.nonempty_of_mem hM.1 with ⟨g, hg⟩
      have h_eq : {d | f_coeff d ≠ 0 ∧ ∑ i, s i * (d i : ℝ) < C} =
          {d | g d ≠ 0 ∧ ∑ i, s i * (d i : ℝ) < C} := by
        ext d
        apply and_congr_left
        intro h_sum_lt
        have h_sum : ∑ i, s i * (d i : ℝ) = s () * (d () : ℝ) := by
          simp
        have h_D : (d () : ℝ) < D := by
          dsimp [D]
          rw [h_sum] at h_sum_lt
          have h_pos : 0 < s () := hs ()
          -- Use lt_div_iff₀ for fields
          have : (d () : ℝ) < C / s () := (lt_div_iff₀ h_pos).mpr (by rwa [mul_comm] at h_sum_lt)
          linarith
        rw [h_coeff_stable d D M h_D hM.1 hM.2 g hg]
      change {d | f_coeff d ≠ 0 ∧ ∑ i, s i * (d i : ℝ) < C}.Finite
      rw [h_eq]
      exact g.prop s hs C
    let f : OneVarNovikovSeries Γ A := ⟨f_coeff, h_nov⟩
    use f
    rw [FB.nhds_eq]
    apply (FB.hasBasis f).ge_iff.2
    intro V hV
    rcases hV with ⟨D, rfl⟩
    let M := M_spec D
    let hM := hM_spec D
    apply B.sets_of_superset hM.1
    intro g hg
    simp only [Set.mem_image]
    use g - f
    constructor
    · intro d hd
      simp only [AddSubgroup.coe_sub, Pi.sub_apply, sub_eq_zero]
      exact (h_coeff_stable d D M hd hM.1 hM.2 g hg).symm
    · simp only [add_sub_cancel]

lemma filtration_add {D₁ D₂ : ℝ} : (filtration Γ A D₁ : Set (OneVarNovikovSeries Γ A)) +
    (filtration Γ A D₂ : Set _) ⊆ (filtration Γ A (min D₁ D₂) : Set _) := by
  rintro f ⟨g, hg, h, hh, rfl⟩ d hd
  simp only [AddSubgroup.coe_add, Pi.add_apply]
  rw [hg d (lt_of_lt_of_le hd (min_le_left _ _)),
    hh d (lt_of_lt_of_le hd (min_le_right _ _)), add_zero]

/-- The topology on `OneVarNovikovSeries` is Hausdorff: the intersection of all
filtrations is `{0}`, so the uniformity separates points. -/
instance : T2Space (OneVarNovikovSeries Γ A) := by
  rw [R1Space.t2Space_iff_t0Space, t0Space_iff_uniformity]
  intro x y hxy
  refine NovikovSeries.ext fun d => ?_
  have h_uniform : (filtration Γ A ((d () : ℝ) + 1) : Set _) ∈
      𝓝 (0 : OneVarNovikovSeries Γ A) :=
    (filtrationBasis Γ A).nhds_zero_hasBasis.mem_of_mem ⟨_, rfl⟩
  have h_ent : {p : OneVarNovikovSeries Γ A × OneVarNovikovSeries Γ A | p.2 - p.1 ∈
      filtration Γ A ((d () : ℝ) + 1)} ∈ uniformity _ := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_comap.mpr ⟨_, h_uniform, fun p hp => hp⟩
  have h_in := hxy _ h_ent
  simpa [eq_comm] using filtration_eq_of_sub_mem h_in d (by linarith)

/-- If the consecutive differences of a sequence are eventually in arbitrarily
small filtrations, then the sequence is Cauchy. -/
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
  rw [((filtrationBasis Γ A).nhds_hasBasis (x₀ := f)).eventually_iff]
  refine ⟨_, ⟨(d : ℝ) + 1, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact (coefficient_add f g d).trans (add_eq_left.mpr
    ((mem_filtration _ _).mp hg d (lt_add_one _)))

variable [ZeroMemClass S ℝ]

@[fun_prop]
lemma continuous_constantCoeff : Continuous (constantCoeff : OneVarNovikovSeries Γ A → A) :=
  continuous_coefficient 0

@[fun_prop]
lemma continuous_constantCoeffLinearMap (R : Type*) [Semiring R] [Module R A] :
    Continuous (constantCoeffLinearMap R : OneVarNovikovSeries Γ A →ₗ[R] A) :=
  continuous_constantCoeff

end OneVarNovikovSeries

/-- The image of a coefficientwise additive map is closed in the filtration topology. -/
lemma isClosed_range_map {B : Type*} [AddCommGroup B] (f : A →+ B) :
    IsClosed (Set.range (Novikov.map (Γ := Γ) (ι := Unit) f) :
      Set (OneVarNovikovSeries Γ B)) := by
  -- Range of `Novikov.map f` = `⋂ d, {s | s.val d ∈ Set.range f}`, closed as
  -- intersection of preimages of closed (discrete codomain) sets under continuous
  -- coefficient projections.
  have h_eq : (Set.range (Novikov.map (Γ := Γ) (ι := Unit) f) :
      Set (OneVarNovikovSeries Γ B)) =
      ⋂ d, {s : OneVarNovikovSeries Γ B | s.val d ∈ Set.range f} := by
    ext s
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s', rfl⟩ d
      exact ⟨s'.val d, (Novikov.map_apply f s' d).symm⟩
    · intro hs
      have hs_range : ∀ d, s.val d ∈ f.range := hs
      rcases Novikov.exists_preimage_of_range s hs_range with ⟨g_val, hg_eq, hg_supp⟩
      have hg_nov : isNovikovSeries g_val := is_novikov_series_of_subset s.prop hg_supp
      refine ⟨⟨g_val, hg_nov⟩, ?_⟩
      exact NovikovSeries.ext fun d => (Novikov.map_apply f _ d).trans (hg_eq d)
  rw [h_eq]
  apply isClosed_iInter
  intro d
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  exact IsClosed.preimage (OneVarNovikovSeries.continuous_coefficient (A := B) (d ()))
    (isClosed_discrete (Set.range f))

end AddCommGroup

/-- `lmap f` is continuous in the t-adic topology for any `R`-linear map `f : M →ₗ[R] N`. -/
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

section CommRing
variable [CommRing A]

instance OneVarNovikovSeries.instNonarchimedeanRing [AddSubmonoidClass S ℝ] :
    NonarchimedeanRing (OneVarNovikovSeries Γ A) where
  toIsTopologicalRing := (ringFiltrationBasis Γ A).isTopologicalRing
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

lemma filtration_smul (a : A) {D : ℝ} {f : OneVarNovikovSeries Γ A}
    (hf : f ∈ filtration Γ A D) : a • f ∈ filtration Γ A D := by
  intro d hd
  change (a • f.val) d = 0
  rw [Pi.smul_apply, hf d hd, smul_zero]

/-- `filtration` as a submodule. -/
def filtrationSubmodule (D : ℝ) : Submodule A (OneVarNovikovSeries Γ A) where
  carrier := filtration Γ A D
  add_mem' hf hg := (filtration Γ A D).add_mem hf hg
  zero_mem' := (filtration Γ A D).zero_mem
  smul_mem' a _ hf := filtration_smul a hf

lemma is_linear_topology : IsLinearTopology A (OneVarNovikovSeries Γ A) := by
  let s : ℝ → Submodule A (OneVarNovikovSeries Γ A) := fun D => filtrationSubmodule D
  refine IsLinearTopology.mk_of_hasBasis (R := A) (s := s) (p := fun _ => True) ?_
  have h := (filtrationBasis Γ A).nhds_zero_hasBasis
  rw [Filter.hasBasis_iff]
  intro t
  rw [h.mem_iff]
  constructor
  · rintro ⟨V, hV, hVt⟩
    rcases hV with ⟨D, rfl⟩
    exact ⟨D, trivial, hVt⟩
  · rintro ⟨D, -, hDt⟩
    refine ⟨filtration Γ A D, ⟨D, rfl⟩, hDt⟩

end CommRing

end Novikov
