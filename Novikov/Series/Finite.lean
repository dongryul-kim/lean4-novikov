module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Northcott
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith

/-! # Finiteness conditions on subsets of `ι → Γ`

For any positive weight, Novikov finiteness makes the weight function on the
support Northcott. Lower bounds for the individual weights then put the pairs
and triples contributing to convolution inside finite products of sublevel sets.
-/

@[expose] public section

namespace Novikov

variable {ι : Type*}
variable {S : Type*} [SetLike S ℝ] {Γ : S}

/-- `Function.support` for exponent vectors, unfolded so `Set.mem_ofPred_eq` applies. -/
abbrev fnSupport {A : Type*} [Zero A] (f : (ι → Γ) → A) : Set (ι → Γ) := {d | f d ≠ 0}

lemma mem_fnSupport {A : Type*} [Zero A] {f : (ι → Γ) → A} {d : ι → Γ} :
    d ∈ fnSupport f ↔ f d ≠ 0 := Function.mem_support

section WithAddSubmonoid
variable [AddSubmonoidClass S ℝ]

/-- Extract the degree-coordinate equality `(d1 i : ℝ) + (d2 i : ℝ) = (d i : ℝ)` from
an equality `d1 + d2 = d`. -/
lemma coe_add_apply {d1 d2 d : ι → Γ} (h : d1 + d2 = d) (i : ι) :
    (d1 i : ℝ) + (d2 i : ℝ) = (d i : ℝ) := by
  simpa [Pi.add_apply] using congrArg (fun f : ι → Γ => (f i : ℝ)) h

/-- Variant of `coe_add_apply` with an offset `d0`. -/
lemma coe_add_apply_offset {d0 d1 d2 d : ι → Γ} (h : d0 + d1 + d2 = d) (i : ι) :
    (d0 i : ℝ) + (d1 i : ℝ) + (d2 i : ℝ) = (d i : ℝ) := by
  simpa [Pi.add_apply, add_assoc] using congrArg (fun f : ι → Γ => (f i : ℝ)) h

end WithAddSubmonoid

section WithFintype
variable [Fintype ι]

/-- A subset of `ι → Γ` has *Novikov finiteness* if, for any positive weight vector
`s : ι → ℝ` and any cutoff `C`, the elements of the set whose `s`-weighted real
coordinate sum is less than `C` form a finite set. -/
def hasNovikovFiniteness (T : Set (ι → Γ)) : Prop :=
  ∀ (s : ι → ℝ) (_ : ∀ i, 0 < s i) (C : ℝ),
    {d ∈ T | ∑ i, s i * (d i : ℝ) < C}.Finite

/-- Novikov finiteness is preserved by subsets. -/
lemma hasNovikovFiniteness.subset {T T' : Set (ι → Γ)}
    (hT : hasNovikovFiniteness T) (h : T' ⊆ T) : hasNovikovFiniteness T' := by
  intro s hs C
  exact (hT s hs C).subset fun _ hd => ⟨h hd.1, hd.2⟩

/-- The empty set has Novikov finiteness. -/
lemma hasNovikovFiniteness_empty : hasNovikovFiniteness (∅ : Set (ι → Γ)) :=
  fun _ _ _ => Set.finite_empty.subset fun _ hd => hd.1

/-- A union of two Novikov-finite subsets is Novikov-finite. -/
lemma hasNovikovFiniteness.union {T1 T2 : Set (ι → Γ)}
    (h1 : hasNovikovFiniteness T1) (h2 : hasNovikovFiniteness T2) :
    hasNovikovFiniteness (T1 ∪ T2) := by
  intro s hs C
  exact ((h1 s hs C).union (h2 s hs C)).subset fun _ hd => or_and_right.mp hd

/-- A finite union of Novikov-finite sets is Novikov-finite. -/
lemma hasNovikovFiniteness.iUnion {J : Type*} [Finite J] {T : J → Set (ι → Γ)}
    (h : ∀ j, hasNovikovFiniteness (T j)) : hasNovikovFiniteness (⋃ j, T j) := by
  intro w hw C
  refine (Set.finite_iUnion fun j => h j w hw C).subset ?_
  rintro d ⟨hd, hlt⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hd
  exact Set.mem_iUnion.mpr ⟨j, hj, hlt⟩

/-- Each positive weight is a Northcott function on a Novikov-finite set. -/
lemma hasNovikovFiniteness.northcott {T : Set (ι → Γ)} (hT : hasNovikovFiniteness T)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    Northcott (fun d : T => ∑ i, w i * (d.val i : ℝ)) where
  finite_le b := by
    refine ((hT w hw (b + 1)).preimage Subtype.val_injective.injOn).subset ?_
    exact fun d hd => ⟨d.property, lt_of_le_of_lt hd (lt_add_one b)⟩

/-- A positive weight attains its minimum on a nonempty Novikov-finite set. -/
lemma hasNovikovFiniteness.exists_min_weight {T : Set (ι → Γ)} (hT : hasNovikovFiniteness T)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hne : T.Nonempty) :
    ∃ d ∈ T, ∀ e ∈ T, ∑ i, w i * (d i : ℝ) ≤ ∑ i, w i * (e i : ℝ) := by
  have := hT.northcott w hw
  obtain ⟨x, hx⟩ := hne
  obtain ⟨d, -, hd⟩ := Northcott.exists_min_image (fun d : T => ∑ i, w i * (d.val i : ℝ))
    Set.univ ⟨⟨x, hx⟩, Set.mem_univ _⟩
  exact ⟨d, d.property, fun e he => hd ⟨e, he⟩ (Set.mem_univ _)⟩

/-- A nonempty Novikov-finite set of one-variable exponents has a least degree. -/
lemma hasNovikovFiniteness.exists_min_unit {T : Set (Unit → Γ)}
    (hT : hasNovikovFiniteness T) (hne : T.Nonempty) :
    ∃ d ∈ T, ∀ e ∈ T, (d () : ℝ) ≤ (e () : ℝ) := by
  simpa only [Fintype.sum_unique, one_mul] using
    hT.exists_min_weight (fun _ => 1) (fun _ => zero_lt_one) hne

/-- A Novikov-finite support is bounded below for every positive linear weight. -/
lemma hasNovikovFiniteness.exists_weighted_lower_bound {T : Set (ι → Γ)}
    (hT : hasNovikovFiniteness T) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ C : ℝ, ∀ d ∈ T, C ≤ ∑ i, w i * (d i : ℝ) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h => h.elim⟩
  obtain ⟨d, -, hd⟩ := hT.exists_min_weight w hw hne
  exact ⟨_, hd⟩

/-- Only finitely many pairs have total weight less than `L`. -/
lemma finite_pair_lt {T1 T2 : Set (ι → Γ)}
    (h1 : hasNovikovFiniteness T1) (h2 : hasNovikovFiniteness T2)
    (s : ι → ℝ) (hs : ∀ i, 0 < s i) (L : ℝ) :
    {p : (ι → Γ) × (ι → Γ) | p.1 ∈ T1 ∧ p.2 ∈ T2 ∧
        ∑ i, s i * (p.1 i + p.2 i : ℝ) < L}.Finite := by
  obtain ⟨a, ha⟩ := h1.exists_weighted_lower_bound s hs
  obtain ⟨b, hb⟩ := h2.exists_weighted_lower_bound s hs
  refine ((h1 s hs (L - b)).prod (h2 s hs (L - a))).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  simp only [mul_add, Finset.sum_add_distrib] at hxy
  exact ⟨⟨hx, by linarith only [hb y hy, hxy]⟩, ⟨hy, by linarith only [ha x hx, hxy]⟩⟩

end WithFintype

variable [AddSubmonoidClass S ℝ] [Fintype ι]

/-- For Novikov-finite `T1, T2` and a target `d`, only finitely many pairs
`(d1, d2) ∈ T1 × T2` satisfy `d1 + d2 = d`. -/
lemma finite_pair_sum_eq {T1 T2 : Set (ι → Γ)}
    (h1 : hasNovikovFiniteness T1) (h2 : hasNovikovFiniteness T2) (d : ι → Γ) :
    {p : (ι → Γ) × (ι → Γ) | p.1 + p.2 = d ∧ p.1 ∈ T1 ∧ p.2 ∈ T2}.Finite := by
  refine (finite_pair_lt h1 h2 (fun _ => 1) (fun _ => zero_lt_one)
    ((∑ i, (d i : ℝ)) + 1)).subset ?_
  rintro ⟨x, y⟩ ⟨h, hx, hy⟩
  refine ⟨hx, hy, ?_⟩
  simpa only [one_mul, coe_add_apply h] using lt_add_one (∑ i, (d i : ℝ))

/-- Variant of `finite_pair_sum_eq` with an offset `d0`. -/
lemma finite_pair_sum_eq_offset {T1 T2 : Set (ι → Γ)}
    (h1 : hasNovikovFiniteness T1) (h2 : hasNovikovFiniteness T2) (d d0 : ι → Γ) :
    {p : (ι → Γ) × (ι → Γ) | d0 + p.1 + p.2 = d ∧ p.1 ∈ T1 ∧ p.2 ∈ T2}.Finite := by
  by_cases h : ∃ e, d0 + e = d
  · obtain ⟨e, rfl⟩ := h
    simpa only [add_assoc, add_right_inj] using finite_pair_sum_eq h1 h2 e
  · refine Set.finite_empty.subset fun p hp => ?_
    exact (h ⟨p.1 + p.2, (add_assoc _ _ _).symm.trans hp.1⟩).elim

/-- For Novikov-finite `T1, T2, T3` and a target `d`, only finitely many triples
`(d1, d2, d3) ∈ T1 × T2 × T3` satisfy `d1 + d2 + d3 = d`. -/
lemma finite_triple_sum_eq {T1 T2 T3 : Set (ι → Γ)}
    (h1 : hasNovikovFiniteness T1) (h2 : hasNovikovFiniteness T2)
    (h3 : hasNovikovFiniteness T3) (d : ι → Γ) :
    {t : (ι → Γ) × (ι → Γ) × (ι → Γ) |
      t.1 + t.2.1 + t.2.2 = d ∧ t.1 ∈ T1 ∧ t.2.1 ∈ T2 ∧ t.2.2 ∈ T3}.Finite := by
  let s : ι → ℝ := fun _ => 1
  have hs : ∀ i, 0 < s i := fun _ => zero_lt_one
  let L := ∑ i, s i * (d i : ℝ)
  obtain ⟨a, ha⟩ := h1.exists_weighted_lower_bound s hs
  obtain ⟨b, hb⟩ := h2.exists_weighted_lower_bound s hs
  obtain ⟨c, hc⟩ := h3.exists_weighted_lower_bound s hs
  refine ((h1 s hs (L - b - c + 1)).prod
    ((h2 s hs (L - a - c + 1)).prod (h3 s hs (L - a - b + 1)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨h, hx, hy, hz⟩
  have he : ∑ i, s i * (x i : ℝ) + ∑ i, s i * (y i : ℝ) + ∑ i, s i * (z i : ℝ) = L := by
    simp only [L, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun i _ => congrArg (s i * ·) (coe_add_apply_offset h i)
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, ⟨hz, ?_⟩⟩ <;> linarith only [he, ha x hx, hb y hy, hc z hz]

end Novikov
