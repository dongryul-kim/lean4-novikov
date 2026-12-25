module

import Novikov.Series.Finite -- shake: keep (finiteness of convolution sums)
public import Novikov.Series.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Convolution of Novikov series

This file defines convolution with respect to a biadditive operation on the
coefficient monoids. Novikov finiteness makes every coefficient sum finite. The
resulting operation is natural, distributive, associative under the expected
coefficient identity, and has explicit formulas on monomials.

## Main declarations

* `NovikovSeries.convolution`: convolution bundled as a Novikov series.
* `NovikovSeries.convolution_map`: naturality under additive coefficient maps.
* `NovikovSeries.convolution_assoc`: associativity for compatible biadditive maps.
* `NovikovSeries.monomial_convolution_monomial`: convolution of two monomials.
-/

@[expose] public section

open Pointwise

namespace Novikov.NovikovSeries

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}
variable {ι : Type*} [Fintype ι]
variable {A B C : Type*}

/-- The pairs of supported exponents contributing to one convolution coefficient are finite. -/
lemma finite_pairs [Zero A] [Zero B] (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (d : ι → Γ) :
    {p : (ι → Γ) × (ι → Γ) | p.1 + p.2 = d ∧ f p.1 ≠ 0 ∧ g p.2 ≠ 0}.Finite :=
  finite_pair_sum_eq f.isNovikovFinite_support g.isNovikovFinite_support d

/-- The triples of supported exponents contributing to an iterated convolution are finite. -/
lemma finite_triples [Zero A] [Zero B] [Zero C] (f : NovikovSeries Γ ι A)
    (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C) (d : ι → Γ) :
    {t : (ι → Γ) × (ι → Γ) × (ι → Γ) |
      t.1 + t.2.1 + t.2.2 = d ∧ f t.1 ≠ 0 ∧ g t.2.1 ≠ 0 ∧ h t.2.2 ≠ 0}.Finite :=
  finite_triple_sum_eq f.isNovikovFinite_support g.isNovikovFinite_support
    h.isNovikovFinite_support d

variable [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]

/-- The coefficient at `d` of the convolution of `f` and `g` via the biadditive map `α`. -/
noncomputable def convolutionCoeff
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) (d : ι → Γ) : C :=
  ∑ p ∈ (f.finite_pairs g d).toFinset, α (f p.1) (g p.2)

lemma convolutionCoeff_eq_sum_of_subset
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) (d : ι → Γ) (S : Finset ((ι → Γ) × (ι → Γ)))
    (hs : (f.finite_pairs g d).toFinset ⊆ S)
    (h_sum : ∀ p ∈ S, p.1 + p.2 = d) :
    convolutionCoeff f g α d = ∑ p ∈ S, α (f p.1) (g p.2) := by
  simp only [convolutionCoeff]
  apply Finset.sum_subset hs
  intro p hp hnot
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hnot
  have h_eq := h_sum p hp
  simp only [h_eq, true_and] at hnot
  by_cases hf : f p.1 = 0
  · rw [hf, map_zero, AddMonoidHom.zero_apply]
  · have hg : g p.2 = 0 := by
      contrapose! hnot
      exact ⟨hf, hnot⟩
    rw [hg, map_zero]

lemma isNovikovSeries_convolutionCoeff
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    IsNovikovSeries (convolutionCoeff f g α) := by
  intro s hs L
  let P := {p : (ι → Γ) × (ι → Γ) | f p.1 ≠ 0 ∧ g p.2 ≠ 0 ∧ ∑ i, s i * (p.1 i + p.2 i : ℝ) < L}
  have hP : P.Finite :=
    finite_pair_lt f.isNovikovFinite_support g.isNovikovFinite_support s hs L
  let f_sum : (ι → Γ) × (ι → Γ) → (ι → Γ) := fun p => p.1 + p.2
  refine Set.Finite.subset (hP.image f_sum) (fun d hd => ?_)
  rcases hd with ⟨hne, hlt⟩
  obtain ⟨p, hp, hprod_nz⟩ : ∃ p ∈ (f.finite_pairs g d).toFinset, α (f p.1) (g p.2) ≠ 0 := by
    change convolutionCoeff f g α d ≠ 0 at hne
    contrapose! hne
    exact Finset.sum_eq_zero hne
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
  refine ⟨p, ?_, hp.1⟩
  have h_sum_i (i : ι) : (p.1 i : ℝ) + (p.2 i : ℝ) = (d i : ℝ) :=
    coe_add_apply hp.1 i
  have h_sum_eq : ∑ i, s i * ((p.1 i : ℝ) + (p.2 i : ℝ)) = ∑ i, s i * (d i : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h_sum_i i]
  refine ⟨hp.2.1, hp.2.2, ?_⟩
  rwa [h_sum_eq]

/-- The convolution of two Novikov series via the biadditive coefficient map `α`. -/
noncomputable def convolution
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) : NovikovSeries Γ ι C :=
  ⟨convolutionCoeff f g α, isNovikovSeries_convolutionCoeff f g α⟩

lemma zero_convolution
    (f : NovikovSeries Γ ι B) (α : A →+ B →+ C) : convolution 0 f α = 0 := by
  ext d
  simp [convolution, convolutionCoeff]

lemma convolution_zero
    (f : NovikovSeries Γ ι A) (α : A →+ B →+ C) : convolution f 0 α = 0 := by
  ext d
  simp [convolution, convolutionCoeff]

lemma support_convolution_subset (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) :
    (convolution f g α).support ⊆ f.support + g.support := by
  intro d hd
  rw [NovikovSeries.mem_support] at hd
  contrapose hd
  simp only [NovikovSeries.mem_support, Set.mem_add] at hd
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
  exfalso
  apply hd
  exact ⟨p.1, hp.2.1, p.2, hp.2.2, hp.1⟩

private lemma convolution_right_distrib_core
    (f g : NovikovSeries Γ ι A) (h : NovikovSeries Γ ι B) (α : A →+ B →+ C) (d : ι → Γ) :
    (∑ p ∈ ((f + g).finite_pairs h d).toFinset,
      α (f p.1 + g p.1) (h p.2)) =
    (∑ p ∈ (f.finite_pairs h d).toFinset,
      α (f p.1) (h p.2)) +
    (∑ p ∈ (g.finite_pairs h d).toFinset,
      α (g p.1) (h p.2)) := by
  let Sfg := ((f + g).finite_pairs h d).toFinset
  let Sf := (f.finite_pairs h d).toFinset
  let Sg := (g.finite_pairs h d).toFinset
  let T := Sf ∪ Sg
  have mem_Sf (p) : p ∈ Sf ↔ p.1 + p.2 = d ∧ f p.1 ≠ 0 ∧ h p.2 ≠ 0 := by simp [Sf]
  have mem_Sg (p) : p ∈ Sg ↔ p.1 + p.2 = d ∧ g p.1 ≠ 0 ∧ h p.2 ≠ 0 := by simp [Sg]
  have hS : ∑ p ∈ Sfg, α (f p.1 + g p.1) (h p.2) = ∑ p ∈ T, α (f p.1 + g p.1) (h p.2) := by
    apply Finset.sum_subset
    · intro p hp
      simp only [Sfg, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
      rcases hp with ⟨hsum, hfg_nz, hh_nz⟩
      apply Finset.mem_union.mpr
      have hdisj : f p.1 ≠ 0 ∨ g p.1 ≠ 0 := by
        by_contra! h
        have hzero : (f + g).coeff p.1 = 0 := by
          simpa [coeff_add] using
            show f p.1 + g p.1 = 0 from by simp [h.1, h.2]
        exact hfg_nz hzero
      rcases hdisj with (hf | hg)
      · left; simp [Sf, hsum, hf, hh_nz]
      · right; simp [Sg, hsum, hg, hh_nz]
    · intro p hp hnot
      have hzero : f p.1 + g p.1 = 0 := by
        rw [Finset.mem_union] at hp
        rcases hp with (hsf | hsg)
        · have hsum := (mem_Sf p).mp hsf |>.1
          have hh_nz := (mem_Sf p).mp hsf |>.2.2
          have : ¬ (f p.1 + g p.1 ≠ 0) := by
            intro hfg_nz; apply hnot; simp [Sfg, hsum, hfg_nz, hh_nz]
          simpa using this
        · have hsum := (mem_Sg p).mp hsg |>.1
          have hh_nz := (mem_Sg p).mp hsg |>.2.2
          have : ¬ (f p.1 + g p.1 ≠ 0) := by
            intro hfg_nz; apply hnot; simp [Sfg, hsum, hfg_nz, hh_nz]
          simpa using this
      simp [hzero]
  have hSf : ∑ p ∈ Sf, α (f p.1) (h p.2) = ∑ p ∈ T, α (f p.1) (h p.2) := by
    refine Finset.sum_subset (Finset.subset_union_left (s₁ := Sf) (s₂ := Sg)) ?_
    intro p hp hnot
    have hzero : f p.1 = 0 := by
      rw [Finset.mem_union] at hp
      rcases hp with (hsf | hsg)
      · exact (hnot hsf).elim
      · have hsum := (mem_Sg p).mp hsg |>.1
        have hh_nz := (mem_Sg p).mp hsg |>.2.2
        have : ¬ (f p.1 ≠ 0) := by
          intro hf_nz; apply hnot; simp [Sf, hsum, hf_nz, hh_nz]
        simpa using this
    simp [hzero]
  have hSg : ∑ p ∈ Sg, α (g p.1) (h p.2) = ∑ p ∈ T, α (g p.1) (h p.2) := by
    refine Finset.sum_subset (Finset.subset_union_right (s₁ := Sf) (s₂ := Sg)) ?_
    intro p hp hnot
    have hzero : g p.1 = 0 := by
      rw [Finset.mem_union] at hp
      rcases hp with (hsf | hsg)
      · have hsum := (mem_Sf p).mp hsf |>.1
        have hh_nz := (mem_Sf p).mp hsf |>.2.2
        have : ¬ (g p.1 ≠ 0) := by
          intro hg_nz; apply hnot; simp [Sg, hsum, hg_nz, hh_nz]
        simpa using this
      · exact (hnot hsg).elim
    simp [hzero]
  rw [hS, hSf, hSg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [map_add]

lemma add_convolution
    (f g : NovikovSeries Γ ι A) (h : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    convolution (f + g) h α = convolution f h α + convolution g h α := by
  ext d
  simp only [convolution, convolutionCoeff, coeff_add]
  simpa [map_add, Finset.sum_add_distrib] using convolution_right_distrib_core f g h α d

private lemma convolution_left_distrib_core
    (f : NovikovSeries Γ ι A) (g h : NovikovSeries Γ ι B) (α : A →+ B →+ C) (d : ι → Γ) :
    (∑ p ∈ (f.finite_pairs (g + h) d).toFinset,
      α (f p.1) (g p.2 + h p.2)) =
    (∑ p ∈ (f.finite_pairs g d).toFinset,
      α (f p.1) (g p.2)) +
    (∑ p ∈ (f.finite_pairs h d).toFinset,
      α (f p.1) (h p.2)) := by
  let Sgh := (f.finite_pairs (g + h) d).toFinset
  let Sg := (f.finite_pairs g d).toFinset
  let Sh := (f.finite_pairs h d).toFinset
  let T := Sg ∪ Sh
  have mem_Sg (p) : p ∈ Sg ↔ p.1 + p.2 = d ∧ f p.1 ≠ 0 ∧ g p.2 ≠ 0 := by simp [Sg]
  have mem_Sh (p) : p ∈ Sh ↔ p.1 + p.2 = d ∧ f p.1 ≠ 0 ∧ h p.2 ≠ 0 := by simp [Sh]
  have hS : ∑ p ∈ Sgh, α (f p.1) (g p.2 + h p.2) = ∑ p ∈ T, α (f p.1) (g p.2 + h p.2) := by
    apply Finset.sum_subset
    · intro p hp
      simp only [Sgh, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
      rcases hp with ⟨hsum, hf_nz, hgh_nz⟩
      apply Finset.mem_union.mpr
      have hdisj : g p.2 ≠ 0 ∨ h p.2 ≠ 0 := by
        by_contra! hboth
        have hzero : (g + h).coeff p.2 = 0 := by
          simpa [coeff_add] using
            show g p.2 + h p.2 = 0 from by simp [hboth.1, hboth.2]
        exact hgh_nz hzero
      rcases hdisj with (hg | hh)
      · left; simp [Sg, hsum, hf_nz, hg]
      · right; simp [Sh, hsum, hf_nz, hh]
    · intro p hp hnot
      have hzero : g p.2 + h p.2 = 0 := by
        rw [Finset.mem_union] at hp
        rcases hp with (hsg | hsh)
        · have hsum := (mem_Sg p).mp hsg |>.1
          have hf_nz := (mem_Sg p).mp hsg |>.2.1
          have : ¬ (g p.2 + h p.2 ≠ 0) := by
            intro hgh_nz; apply hnot; simp [Sgh, hsum, hf_nz, hgh_nz]
          simpa using this
        · have hsum := (mem_Sh p).mp hsh |>.1
          have hf_nz := (mem_Sh p).mp hsh |>.2.1
          have : ¬ (g p.2 + h p.2 ≠ 0) := by
            intro hgh_nz; apply hnot; simp [Sgh, hsum, hf_nz, hgh_nz]
          simpa using this
      simp [hzero]
  have hSg : ∑ p ∈ Sg, α (f p.1) (g p.2) = ∑ p ∈ T, α (f p.1) (g p.2) := by
    refine Finset.sum_subset (Finset.subset_union_left (s₁ := Sg) (s₂ := Sh)) ?_
    intro p hp hnot
    have hzero : g p.2 = 0 := by
      rw [Finset.mem_union] at hp
      rcases hp with (hsg | hsh)
      · exact (hnot hsg).elim
      · have hsum := (mem_Sh p).mp hsh |>.1
        have hf_nz := (mem_Sh p).mp hsh |>.2.1
        have : ¬ (g p.2 ≠ 0) := by
          intro hg_nz; apply hnot; simp [Sg, hsum, hf_nz, hg_nz]
        simpa using this
    simp [hzero]
  have hSh : ∑ p ∈ Sh, α (f p.1) (h p.2) = ∑ p ∈ T, α (f p.1) (h p.2) := by
    refine Finset.sum_subset (Finset.subset_union_right (s₁ := Sg) (s₂ := Sh)) ?_
    intro p hp hnot
    have hzero : h p.2 = 0 := by
      rw [Finset.mem_union] at hp
      rcases hp with (hsg | hsh)
      · have hsum := (mem_Sg p).mp hsg |>.1
        have hf_nz := (mem_Sg p).mp hsg |>.2.1
        have : ¬ (h p.2 ≠ 0) := by
          intro hh_nz; apply hnot; simp [Sh, hsum, hf_nz, hh_nz]
        simpa using this
      · exact (hnot hsh).elim
    simp [hzero]
  rw [hS, hSg, hSh, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [map_add]

lemma convolution_add
    (f : NovikovSeries Γ ι A) (g h : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    convolution f (g + h) α = convolution f g α + convolution f h α := by
  ext d
  simp only [convolution, convolutionCoeff, coeff_add]
  simpa [map_add, Finset.sum_add_distrib] using convolution_left_distrib_core f g h α d

lemma convolution_comm {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (α : A →+ B →+ C) (α' : B →+ A →+ C)
    (hcomm : ∀ a b, α a b = α' b a) :
    convolution f g α = convolution g f α' := by
  ext d
  simp only [convolution, convolutionCoeff]
  have hswap :
      (f.finite_pairs g d).toFinset.image (fun p => (p.2, p.1)) =
      (g.finite_pairs f d).toFinset := by
    ext ⟨d1, d2⟩
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨hsum, hf, hg⟩, ⟨rfl, rfl⟩⟩
      rw [add_comm] at hsum
      exact ⟨hsum, hg, hf⟩
    · rintro ⟨hsum, hg, hf⟩
      use d2, d1
      rw [add_comm] at hsum
      exact ⟨⟨hsum, hf, hg⟩, rfl, rfl⟩
  rw [← hswap, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p _
    exact hcomm (f p.1) (g p.2)
  · intro p _ q _ h_eq
    simp only [Prod.mk.injEq] at h_eq
    exact Prod.ext h_eq.2 h_eq.1

/-- Naturality of `convolution` in both arguments: applying an
`AddMonoidHom` on the values of `convolution f s α` is the same as
multiplying transformed series `f', s'` under a compatible bilinear
operation `α'`. -/
lemma convolution_map {A' B' C' : Type*}
    [AddCommMonoid A'] [AddCommMonoid B'] [AddCommMonoid C']
    (φa : A →+ A') (φb : B →+ B') (φc : C →+ C')
    (α : A →+ B →+ C) (α' : A' →+ B' →+ C')
    (hcompat : ∀ a b, φc (α a b) = α' (φa a) (φb b))
    (f : NovikovSeries Γ ι A) (s : NovikovSeries Γ ι B)
    (f' : NovikovSeries Γ ι A') (s' : NovikovSeries Γ ι B')
    (hf : ∀ d, f'.coeff d = φa (f.coeff d))
    (hs : ∀ d, s'.coeff d = φb (s.coeff d))
    (d : ι → Γ) :
    φc ((convolution f s α).coeff d) = (convolution f' s' α').coeff d := by
  set S : Finset ((ι → Γ) × (ι → Γ)) := (f.finite_pairs s d).toFinset with hSdef
  have hLHS : (convolution f s α).coeff d
      = ∑ p ∈ S, α (f.coeff p.1) (s.coeff p.2) := rfl
  have hsub : (f'.finite_pairs s' d).toFinset ⊆ S := by
    intro p hp
    simp only [Set.Finite.mem_toFinset, hSdef] at hp ⊢
    refine ⟨hp.1, ?_, ?_⟩
    · intro h; apply hp.2.1; rw [hf, h, φa.map_zero]
    · intro h; apply hp.2.2; rw [hs, h, φb.map_zero]
  have hsum_S : ∀ p ∈ S, p.1 + p.2 = d := by
    intro p hp
    simp only [Set.Finite.mem_toFinset, hSdef] at hp
    exact hp.1
  have hRHS : (convolution f' s' α').coeff d
      = ∑ p ∈ S, α' (f'.coeff p.1) (s'.coeff p.2) :=
    convolutionCoeff_eq_sum_of_subset f' s' α' d S hsub hsum_S
  rw [hLHS, hRHS, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [hf, hs, hcompat]

lemma convolution_left_sum_subset {A B C D F : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D] [AddCommMonoid F]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C)
    (α : A →+ B →+ D) (β : D →+ C →+ F) (d : ι → Γ) :
    let P := ((convolution f g α).finite_pairs h d).toFinset
    let Q := (f.finite_triples g h d).toFinset.image
      (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1 + t.2.1, t.2.2))
    ∑ p ∈ P, β ((convolution f g α) p.1) (h p.2) =
    ∑ p ∈ Q, β ((convolution f g α) p.1) (h p.2) := by
  intro P Q
  have hfg_def : ∀ p : ι → Γ, (convolution f g α) p =
      ∑ q ∈ (f.finite_pairs g p).toFinset, α (f q.1) (g q.2) := fun _ => rfl
  have hPQ : P ⊆ Q := by
    intro p hp
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
    obtain ⟨hp_sum, hp_fg, hp_h⟩ := hp
    have hFCS_ne : (f.finite_pairs g p.1).toFinset.Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      apply hp_fg
      rw [hfg_def, h_emp, Finset.sum_empty]
    obtain ⟨q, hq⟩ := hFCS_ne
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hq
    obtain ⟨hq_sum, hq_f, hq_g⟩ := hq
    rw [Finset.mem_image]
    refine ⟨(q.1, q.2, p.2), ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
      refine ⟨?_, hq_f, hq_g, hp_h⟩
      rw [hq_sum]; exact hp_sum
    · change (q.1 + q.2, p.2) = p
      rw [hq_sum]
  apply Finset.sum_subset hPQ
  intro q hqQ hqnotP
  rw [Finset.mem_image] at hqQ
  obtain ⟨t, htT, hteq⟩ := hqQ
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at htT
  have hh_q : h q.2 ≠ 0 := by rw [← hteq]; exact htT.2.2.2
  have hsum_q : q.1 + q.2 = d := by
    rw [← hteq]; change t.1 + t.2.1 + t.2.2 = d; exact htT.1
  have hfg_zero : (convolution f g α) q.1 = 0 := by
    by_contra hne
    apply hqnotP
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
    exact ⟨hsum_q, hne, hh_q⟩
  rw [hfg_zero, map_zero, AddMonoidHom.zero_apply]

lemma sum_triple_support_left {A B C F : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid F]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C)
    (d : ι → Γ) (W : (ι → Γ) × (ι → Γ) × (ι → Γ) → F) :
    ∑ σ ∈ ((f.finite_triples g h d).toFinset.image
        (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1 + t.2.1, t.2.2))).sigma
        (fun q => (f.finite_pairs g q.1).toFinset),
      W (σ.2.1, σ.2.2, σ.1.2) =
    ∑ t ∈ (f.finite_triples g h d).toFinset, W t := by
  let T := (f.finite_triples g h d).toFinset
  let Q := T.image (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1 + t.2.1, t.2.2))
  refine Finset.sum_nbij'
    (i := fun σ => (σ.2.1, σ.2.2, σ.1.2))
    (j := fun t => ⟨(t.1 + t.2.1, t.2.2), (t.1, t.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_sigma] at hσ
    obtain ⟨hq, hpq⟩ := hσ
    rw [Finset.mem_image] at hq
    obtain ⟨t0, ht0T, ht0eq⟩ := hq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at ht0T
    have hh : h σ.1.2 ≠ 0 := by rw [← ht0eq]; exact ht0T.2.2.2
    have hsum_q : σ.1.1 + σ.1.2 = d := by
      rw [← ht0eq]; change t0.1 + t0.2.1 + t0.2.2 = d; exact ht0T.1
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hpq
    obtain ⟨hpq_sum, hpq_f, hpq_g⟩ := hpq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
    refine ⟨?_, hpq_f, hpq_g, hh⟩
    rw [hpq_sum]; exact hsum_q
  · intro t ht
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at ht
    obtain ⟨ht_sum, ht_f, ht_g, ht_h⟩ := ht
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨t, ?_, rfl⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
      exact ⟨ht_sum, ht_f, ht_g, ht_h⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
      exact ⟨trivial, ht_f, ht_g⟩
  · intro σ hσ
    rw [Finset.mem_sigma] at hσ
    obtain ⟨_, hpq⟩ := hσ
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hpq
    obtain ⟨hpq_sum, _, _⟩ := hpq
    obtain ⟨q, pq⟩ := σ
    obtain ⟨q1, q2⟩ := q
    obtain ⟨pq1, pq2⟩ := pq
    simp only at hpq_sum
    simp only [hpq_sum]
  · intro t _
    obtain ⟨t1, t2, t3⟩ := t
    rfl
  · intro σ _
    rfl

lemma convolution_right_sum_subset {A B C E F : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid E] [AddCommMonoid F]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C)
    (γ : B →+ C →+ E) (δ : A →+ E →+ F) (d : ι → Γ) :
    let P := (f.finite_pairs (convolution g h γ) d).toFinset
    let Q := (f.finite_triples g h d).toFinset.image
      (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1, t.2.1 + t.2.2))
    ∑ p ∈ P, δ (f p.1) ((convolution g h γ) p.2) =
    ∑ p ∈ Q, δ (f p.1) ((convolution g h γ) p.2) := by
  intro P Q
  have hgh_def : ∀ p : ι → Γ, (convolution g h γ) p =
      ∑ q ∈ (g.finite_pairs h p).toFinset, γ (g q.1) (h q.2) := fun _ => rfl
  have hPQ : P ⊆ Q := by
    intro p hp
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
    obtain ⟨hp_sum, hp_f, hp_gh⟩ := hp
    have hFCS_ne : (g.finite_pairs h p.2).toFinset.Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      apply hp_gh
      rw [hgh_def, h_emp, Finset.sum_empty]
    obtain ⟨q, hq⟩ := hFCS_ne
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hq
    obtain ⟨hq_sum, hq_g, hq_h⟩ := hq
    rw [Finset.mem_image]
    refine ⟨(p.1, q.1, q.2), ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
      refine ⟨?_, hp_f, hq_g, hq_h⟩
      rw [add_assoc, hq_sum]; exact hp_sum
    · change (p.1, q.1 + q.2) = p
      rw [hq_sum]
  apply Finset.sum_subset hPQ
  intro q hqQ hqnotP
  rw [Finset.mem_image] at hqQ
  obtain ⟨t, htT, hteq⟩ := hqQ
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at htT
  have hf_q : f q.1 ≠ 0 := by rw [← hteq]; exact htT.2.1
  have hsum_q : q.1 + q.2 = d := by
    rw [← hteq]; change t.1 + (t.2.1 + t.2.2) = d
    rw [← add_assoc]; exact htT.1
  have hgh_zero : (convolution g h γ) q.2 = 0 := by
    by_contra hne
    apply hqnotP
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
    exact ⟨hsum_q, hf_q, hne⟩
  rw [hgh_zero, map_zero]

lemma sum_triple_support_right {A B C F : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid F]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C)
    (d : ι → Γ) (W : (ι → Γ) × (ι → Γ) × (ι → Γ) → F) :
    ∑ σ ∈ ((f.finite_triples g h d).toFinset.image
        (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1, t.2.1 + t.2.2))).sigma
        (fun q => (g.finite_pairs h q.2).toFinset),
      W (σ.1.1, σ.2.1, σ.2.2) =
    ∑ t ∈ (f.finite_triples g h d).toFinset, W t := by
  let T := (f.finite_triples g h d).toFinset
  let Q := T.image (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1, t.2.1 + t.2.2))
  refine Finset.sum_nbij'
    (i := fun σ => (σ.1.1, σ.2.1, σ.2.2))
    (j := fun t => ⟨(t.1, t.2.1 + t.2.2), (t.2.1, t.2.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_sigma] at hσ
    obtain ⟨hq, hpq⟩ := hσ
    rw [Finset.mem_image] at hq
    obtain ⟨t0, ht0T, ht0eq⟩ := hq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at ht0T
    have hf : f σ.1.1 ≠ 0 := by rw [← ht0eq]; exact ht0T.2.1
    have hsum_q : σ.1.1 + σ.1.2 = d := by
      rw [← ht0eq]; change t0.1 + (t0.2.1 + t0.2.2) = d
      rw [← add_assoc]; exact ht0T.1
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hpq
    obtain ⟨hpq_sum, hpq_g, hpq_h⟩ := hpq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
    refine ⟨?_, hf, hpq_g, hpq_h⟩
    rw [add_assoc, hpq_sum]; exact hsum_q
  · intro t ht
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at ht
    obtain ⟨ht_sum, ht_f, ht_g, ht_h⟩ := ht
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨t, ?_, rfl⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
      exact ⟨ht_sum, ht_f, ht_g, ht_h⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq]
      exact ⟨trivial, ht_g, ht_h⟩
  · intro σ hσ
    rw [Finset.mem_sigma] at hσ
    obtain ⟨_, hpq⟩ := hσ
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hpq
    obtain ⟨hpq_sum, _, _⟩ := hpq
    obtain ⟨q, pq⟩ := σ
    obtain ⟨q1, q2⟩ := q
    obtain ⟨pq1, pq2⟩ := pq
    simp only at hpq_sum
    simp only [hpq_sum]
  · intro t _
    obtain ⟨t1, t2, t3⟩ := t
    rfl
  · intro σ _
    rfl

/-- Auxiliary: the iterated product `(f * g) * h` evaluated at `d` rewrites as a sum over the
finite triple support of `(f, g, h)` at `d`. -/
private lemma convolution_left_eq_triple_sum {A B C D F : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D] [AddCommMonoid F]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C)
    (α : A →+ B →+ D) (β : D →+ C →+ F) (d : ι → Γ) :
    (convolution (convolution f g α) h β) d =
    ∑ t ∈ (f.finite_triples g h d).toFinset,
      β (α (f t.1) (g t.2.1)) (h t.2.2) := by
  classical
  let T := (f.finite_triples g h d).toFinset
  let P := ((convolution f g α).finite_pairs h d).toFinset
  let Q := T.image (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1 + t.2.1, t.2.2))
  have h_P_Q : ∑ p ∈ P, β ((convolution f g α) p.1) (h p.2) =
    ∑ p ∈ Q, β ((convolution f g α) p.1) (h p.2) :=
      convolution_left_sum_subset f g h α β d
  change ∑ p ∈ P, β ((convolution f g α) p.1) (h p.2) = _
  rw [h_P_Q]
  have hexp : ∀ q ∈ Q,
      β ((convolution f g α) q.1) (h q.2) =
      ∑ pq ∈ (f.finite_pairs g q.1).toFinset,
        β (α (f pq.1) (g pq.2)) (h q.2) := by
    intro q _
    have hfg_def : ∀ p : ι → Γ, (convolution f g α) p =
        ∑ q ∈ (f.finite_pairs g p).toFinset, α (f q.1) (g q.2) := fun _ => rfl
    rw [hfg_def]
    have key := map_sum (β.flip (h q.2))
        (fun pq : (ι → Γ) × (ι → Γ) => α (f pq.1) (g pq.2))
        (f.finite_pairs g q.1).toFinset
    simp only [AddMonoidHom.flip_apply] at key
    exact key
  rw [Finset.sum_congr rfl hexp]
  rw [← Finset.sum_sigma (s := Q)
      (t := fun q => (f.finite_pairs g q.1).toFinset)
      (f := fun σ : (q : (ι → Γ) × (ι → Γ)) × ((ι → Γ) × (ι → Γ)) =>
        β (α (f σ.2.1) (g σ.2.2)) (h σ.1.2))]
  exact sum_triple_support_left f g h d (fun t => β (α (f t.1) (g t.2.1)) (h t.2.2))

omit [Fintype ι] in
/-- Auxiliary: the iterated product `f * (g * h)` evaluated at `d` rewrites as a sum over the
finite triple support of `(f, g, h)` at `d`. -/
private lemma convolution_right_eq_triple_sum {A B C E F : Type*}
    [Fintype ι] [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid E]
    [AddCommMonoid F]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C)
    (γ : B →+ C →+ E) (δ : A →+ E →+ F) (d : ι → Γ) :
    (convolution f (convolution g h γ) δ) d =
    ∑ t ∈ (f.finite_triples g h d).toFinset,
      δ (f t.1) (γ (g t.2.1) (h t.2.2)) := by
  classical
  let T := (f.finite_triples g h d).toFinset
  let P := (f.finite_pairs (convolution g h γ) d).toFinset
  let Q := T.image (fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1, t.2.1 + t.2.2))
  have h_P_Q : ∑ p ∈ P, δ (f p.1) ((convolution g h γ) p.2) =
    ∑ p ∈ Q, δ (f p.1) ((convolution g h γ) p.2) :=
      convolution_right_sum_subset f g h γ δ d
  change ∑ p ∈ P, δ (f p.1) ((convolution g h γ) p.2) = _
  rw [h_P_Q]
  have hexp : ∀ q ∈ Q,
      δ (f q.1) ((convolution g h γ) q.2) =
      ∑ pq ∈ (g.finite_pairs h q.2).toFinset,
        δ (f q.1) (γ (g pq.1) (h pq.2)) := by
    intro q _
    have hgh_def : ∀ p : ι → Γ, (convolution g h γ) p =
        ∑ q ∈ (g.finite_pairs h p).toFinset, γ (g q.1) (h q.2) := fun _ => rfl
    rw [hgh_def]
    exact map_sum (δ (f q.1))
        (fun pq : (ι → Γ) × (ι → Γ) => γ (g pq.1) (h pq.2))
        (g.finite_pairs h q.2).toFinset
  rw [Finset.sum_congr rfl hexp]
  rw [← Finset.sum_sigma (s := Q)
      (t := fun q => (g.finite_pairs h q.2).toFinset)
      (f := fun σ : (q : (ι → Γ) × (ι → Γ)) × ((ι → Γ) × (ι → Γ)) =>
        δ (f σ.1.1) (γ (g σ.2.1) (h σ.2.2)))]
  exact sum_triple_support_right f g h d (fun t => δ (f t.1) (γ (g t.2.1) (h t.2.2)))

lemma convolution_assoc {A B C D E F : Type*} [AddCommMonoid A]
    [AddCommMonoid B] [AddCommMonoid C] [AddCommMonoid D] [AddCommMonoid E] [AddCommMonoid F]
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) (h : NovikovSeries Γ ι C)
    (α : A →+ B →+ D) (β : D →+ C →+ F) (γ : B →+ C →+ E) (δ : A →+ E →+ F)
    (hass : ∀ (a : A) (b : B) (c : C), β (α a b) c = δ a (γ b c)) :
    convolution (convolution f g α) h β =
      convolution f (convolution g h γ) δ := by
  ext d
  rw [convolution_left_eq_triple_sum f g h α β d,
      convolution_right_eq_triple_sum f g h γ δ d]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  exact hass _ _ _

lemma monomial_convolution
    (a : A) (f : NovikovSeries Γ ι B) (α : A →+ B →+ C) (d e : ι → Γ) :
      (convolution (monomial a d) f α) (d + e) = α a (f e) := by
  simp only [convolution, convolutionCoeff]
  set P := ((monomial a d).finite_pairs f (d+e)).toFinset
  by_cases ha : a = 0
  · have : monomial a d = 0 := by
      rw [monomial]
      simp_all only [ite_self]
      rfl
    rw [this]
    simp only [coeff_zero, map_zero, AddMonoidHom.zero_apply,
      Finset.sum_const_zero]
    simp_all only [map_zero, AddMonoidHom.zero_apply]
  · have hp : P ⊆ {(d, e)} := by
      intro p hp
      simp_all only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P]
      rcases hp with ⟨hsum, hl, hr⟩
      rw [monomial] at hl
      have hp1 : p.1 = d := by simp_all only [ne_eq, ite_eq_right_iff, imp_false, Decidable.not_not]
      have hp2 : p.2 = e := by subst hp1; simp_all only [add_right_inj]
      subst hp1 hp2
      simp_all only [Finset.mem_singleton]
    by_cases hpem : P = ∅
    · rw [hpem, Finset.sum_empty]
      have nel : (d, e) ∉ P := by simp_all only [Finset.notMem_empty, not_false_eq_true, P]
      simp only [Set.Finite.mem_toFinset, Set.notMem_ofPred_iff, P] at nel
      push Not at nel
      rw [monomial] at nel
      simp_all only [ne_eq, ↓reduceIte, not_false_eq_true, map_zero]
    · have : P = {(d, e)} := by simp_all only [Finset.subset_singleton_iff, false_or, P]
      rw [this, Finset.sum_singleton, monomial]
      simp only [↓reduceIte]

lemma convolution_monomial
    (f : NovikovSeries Γ ι A) (b : B) (α : A →+ B →+ C) (d e : ι → Γ) :
      (convolution f (monomial b d) α) (e + d) = α (f e) b  := by
  simp only [convolution, convolutionCoeff]
  set P := (f.finite_pairs (monomial b d) (e+d)).toFinset
  by_cases hb : b = 0
  · have : monomial b d = 0 := by
      rw [monomial]
      simp_all only [ite_self]
      rfl
    rw [this]
    simp only [coeff_zero, map_zero, Finset.sum_const_zero]
    simp_all only [map_zero]
  · have hp : P ⊆ {(e, d)} := by
      intro p hp
      simp_all only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P]
      rcases hp with ⟨hsum, hl, hr⟩
      rw [monomial] at hr
      have hp1 : p.2 = d := by simp_all only [ne_eq, ite_eq_right_iff, imp_false, Decidable.not_not]
      have hp2 : p.1 = e := by
        subst hp1
        simp_all only [add_left_inj, ↓reduceIte]
      subst hp1 hp2
      simp_all only [Finset.mem_singleton]
    by_cases hpem : P = ∅
    · rw [hpem, Finset.sum_empty]
      have nel : (e, d) ∉ P := by simp_all only [Finset.notMem_empty, not_false_eq_true, P]
      simp only [Set.Finite.mem_toFinset, Set.notMem_ofPred_iff, P] at nel
      push Not at nel
      rw [monomial] at nel
      simp_all only [ne_eq, ↓reduceIte, imp_false, not_not,
        map_zero, AddMonoidHom.zero_apply]
    · have : P = {(e, d)} := by simp_all only [Finset.subset_singleton_iff, false_or, P]
      rw [this, Finset.sum_singleton, monomial]
      simp only [↓reduceIte]

lemma monomial_convolution_monomial (a : A) (b : B) (α : A →+ B →+ C) (d₁ d₂ : ι → Γ) :
    convolution (monomial a d₁) (monomial b d₂) α =
      monomial (α a b) (d₁ + d₂) := by
  ext d
  simp only [convolution, convolutionCoeff]
  set P := ((monomial a d₁).finite_pairs (monomial b d₂) d).toFinset
  by_cases ha : a = 0
  · simp [ha, monomial, P]
  · by_cases hb : b = 0
    · simp [hb, monomial, P]
    · have hp : P ⊆ {(d₁, d₂)} := by
        intro p hpP
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P] at hpP
        rcases hpP with ⟨hsum, hl, hr⟩
        rw [monomial] at hl hr
        have hp1 : p.1 = d₁ := by simp_all [ne_eq]
        have hp2 : p.2 = d₂ := by subst hp1; simp_all
        subst hp1 hp2; simp
      by_cases hpem : P = ∅
      · rw [hpem, Finset.sum_empty]
        have nel : (d₁, d₂) ∉ P := by simp_all
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P] at nel
        have hne : d₁ + d₂ ≠ d := by
          intro heq
          apply nel
          refine ⟨heq, ?_, ?_⟩
          · simp [monomial, ha]
          · simp [monomial, hb]
        simp [monomial, hne.symm]
      · have hP_eq : P = {(d₁, d₂)} := by
          have := Finset.subset_singleton_iff.mp hp
          exact this.resolve_left hpem
        have hmem : (d₁, d₂) ∈ P := by
          rw [hP_eq]; simp
        have hsum : d₁ + d₂ = d := by
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P] at hmem
          exact hmem.1
        rw [hP_eq, Finset.sum_singleton]
        simp [monomial, hsum]

end Novikov.NovikovSeries

