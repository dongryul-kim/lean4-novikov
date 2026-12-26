module

import Novikov.Series.Finite -- shake: keep (finiteness of convolution sums)
public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Map
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Convolution of Novikov series

Convolution works for any biadditive operation on the coefficient monoids. A coefficient
is a finite sum, which can be extended to any finite set of pairs of the same total degree
containing the contributing pairs (`convolutionCoeff_eq_sum_of_subset`). In particular we
can group triples by the sum of their first two entries to prove associativity.

## Main declarations

* `NovikovSeries.convolution`: convolution bundled as a Novikov series.
* `NovikovSeries.map_convolution`: naturality under additive coefficient maps.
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
noncomputable def convolutionCoeff (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) (d : ι → Γ) : C :=
  ∑ p ∈ (f.finite_pairs g d).toFinset, α (f p.1) (g p.2)

lemma convolutionCoeff_eq_sum_of_subset (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) (d : ι → Γ) (T : Finset ((ι → Γ) × (ι → Γ)))
    (hs : (f.finite_pairs g d).toFinset ⊆ T) (ht : ∀ p ∈ T, p.1 + p.2 = d) :
    convolutionCoeff f g α d = ∑ p ∈ T, α (f p.1) (g p.2) := by
  apply Finset.sum_subset hs
  intro p hp hnot
  by_cases hf : f p.1 = 0
  · simp [hf]
  have hg : g p.2 = 0 := by
    by_contra h
    exact hnot ((Set.Finite.mem_toFinset _).mpr ⟨ht p hp, hf, h⟩)
  rw [hg, map_zero]

private lemma support_convolutionCoeff_subset (f : NovikovSeries Γ ι A)
    (g : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    Function.support (convolutionCoeff f g α) ⊆ f.support + g.support := by
  intro d hd
  obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨he, hf, hg⟩ := (Set.Finite.mem_toFinset _).mp hp
  exact ⟨p.1, hf, p.2, hg, he⟩

lemma isNovikovSeries_convolutionCoeff (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) : IsNovikovSeries (convolutionCoeff f g α) :=
  (f.isNovikovFinite_support.add g.isNovikovFinite_support).subset
    (support_convolutionCoeff_subset f g α)

/-- The convolution of two Novikov series via the biadditive coefficient map `α`. -/
noncomputable def convolution (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) : NovikovSeries Γ ι C :=
  ⟨convolutionCoeff f g α, isNovikovSeries_convolutionCoeff f g α⟩

lemma support_convolution_subset (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) : (convolution f g α).support ⊆ f.support + g.support :=
  support_convolutionCoeff_subset f g α

lemma convolution_comm (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) (α' : B →+ A →+ C) (hcomm : ∀ a b, α a b = α' b a) :
    convolution f g α = convolution g f α' := by
  ext d
  refine Finset.sum_equiv (Equiv.prodComm _ _) ?_ (fun p _ => hcomm _ _)
  intro p
  simp [add_comm, and_comm]

lemma convolution_flip (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (α : A →+ B →+ C) : convolution g f α.flip = convolution f g α :=
  convolution_comm _ _ _ _ fun _ _ => rfl

lemma zero_convolution (f : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    convolution 0 f α = 0 := by
  ext d
  change convolutionCoeff 0 f α d = 0
  simp [convolutionCoeff]

lemma convolution_zero (f : NovikovSeries Γ ι A) (α : A →+ B →+ C) :
    convolution f 0 α = 0 := by
  rw [← convolution_flip, zero_convolution]

lemma add_convolution (f g : NovikovSeries Γ ι A) (h : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    convolution (f + g) h α = convolution f h α + convolution g h α := by
  ext d
  let T := ((f + g).finite_pairs h d).toFinset ∪
    ((f.finite_pairs h d).toFinset ∪ (g.finite_pairs h d).toFinset)
  have ht : ∀ p ∈ T, p.1 + p.2 = d := by
    intro p hp
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    rcases hp with hp | hp | hp <;> exact hp.1
  change convolutionCoeff (f + g) h α d = convolutionCoeff f h α d + convolutionCoeff g h α d
  rw [convolutionCoeff_eq_sum_of_subset _ _ _ _ T Finset.subset_union_left ht,
    convolutionCoeff_eq_sum_of_subset f _ _ _ T
      (Finset.subset_union_left.trans Finset.subset_union_right) ht,
    convolutionCoeff_eq_sum_of_subset g _ _ _ T
      (Finset.subset_union_right.trans Finset.subset_union_right) ht]
  simp [Finset.sum_add_distrib]

lemma convolution_add (f : NovikovSeries Γ ι A) (g h : NovikovSeries Γ ι B) (α : A →+ B →+ C) :
    convolution f (g + h) α = convolution f g α + convolution f h α := by
  rw [← convolution_flip, add_convolution, convolution_flip, convolution_flip]

/-- Convolution commutes with compatible additive maps on the three coefficient monoids. -/
lemma map_convolution {A' B' C' : Type*} [AddCommMonoid A'] [AddCommMonoid B'] [AddCommMonoid C']
    (φa : A →+ A') (φb : B →+ B') (φc : C →+ C') (α : A →+ B →+ C) (α' : A' →+ B' →+ C')
    (hcompat : ∀ a b, φc (α a b) = α' (φa a) (φb b))
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) :
    map φc (convolution f g α) = convolution (map φa f) (map φb g) α' := by
  ext d
  change φc (convolutionCoeff f g α d) = convolutionCoeff (map φa f) (map φb g) α' d
  rw [convolutionCoeff_eq_sum_of_subset _ _ α' d (f.finite_pairs g d).toFinset ?_ ?_]
  · simp only [convolutionCoeff, map_sum, map_apply, hcompat]
  · intro p hp
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_apply] at hp ⊢
    exact ⟨hp.1, fun h => hp.2.1 (by rw [h, map_zero]), fun h => hp.2.2 (by rw [h, map_zero])⟩
  · exact fun _ hp => ((Set.Finite.mem_toFinset _).mp hp).1

section Associativity

variable {D E F : Type*} [AddCommMonoid D] [AddCommMonoid E] [AddCommMonoid F]

/-- Expand the left-associated convolution by grouping triples with the same first sum
and last exponent. Swapping the outer arguments also handles the right-associated case. -/
private lemma convolution_convolution_eq_sum (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (h : NovikovSeries Γ ι C) (α : A →+ B →+ D) (β : D →+ C →+ F) (d : ι → Γ) :
    (convolution (convolution f g α) h β) d =
      ∑ t ∈ (f.finite_triples g h d).toFinset, β (α (f t.1) (g t.2.1)) (h t.2.2) := by
  let T := (f.finite_triples g h d).toFinset
  let π := fun t : (ι → Γ) × (ι → Γ) × (ι → Γ) => (t.1 + t.2.1, t.2.2)
  refine (convolutionCoeff_eq_sum_of_subset _ _ β d (T.image π) ?_ ?_).trans ?_
  · rintro ⟨w, z⟩ hp
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp (support_convolution_subset f g α hp.2.1)
    subst w
    refine Finset.mem_image.mpr ⟨(x, y, z), ?_, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨hp.1, hx, hy, hp.2.2⟩
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact ((Set.Finite.mem_toFinset _).mp ht).1
  · apply Finset.sum_image'
    rintro ⟨x, y, z⟩ ht
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
    change (β.flip (h z)) (∑ q ∈ (f.finite_pairs g (x + y)).toFinset, α (f q.1) (g q.2)) = _
    rw [map_sum]
    refine Finset.sum_nbij' (fun q => (q.1, q.2, z)) (fun t => (t.1, t.2.1)) ?_ ?_
      (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    · rintro ⟨a, b⟩ hab
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hab
      simp [T, π, hab.1, hab.2.1, hab.2.2, ht.1, ht.2.2.2]
    · rintro ⟨a, b, c⟩ ht'
      simp only [Finset.mem_filter, T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, π,
        Prod.mk.injEq] at ht'
      exact (Set.Finite.mem_toFinset _).mpr ⟨ht'.2.1, ht'.1.2.1, ht'.1.2.2.1⟩
    · rintro ⟨a, b, c⟩ ht'
      simp only [Finset.mem_filter, π, Prod.mk.injEq] at ht'
      simp [ht'.2.2]

lemma convolution_assoc (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B)
    (h : NovikovSeries Γ ι C) (α : A →+ B →+ D) (β : D →+ C →+ F) (γ : B →+ C →+ E)
    (δ : A →+ E →+ F) (hass : ∀ a b c, β (α a b) c = δ a (γ b c)) :
    convolution (convolution f g α) h β = convolution f (convolution g h γ) δ := by
  ext d
  rw [← convolution_flip f _ δ, convolution_convolution_eq_sum, convolution_convolution_eq_sum]
  refine Finset.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)) ?_
    (fun _ _ => hass _ _ _)
  rintro ⟨x, y, z⟩
  simp [add_comm, add_left_comm, and_left_comm, and_comm]

end Associativity

lemma monomial_convolution (a : A) (f : NovikovSeries Γ ι B) (α : A →+ B →+ C) (d e : ι → Γ) :
    (convolution (monomial a d) f α) (d + e) = α a (f e) := by
  have hs : ((monomial a d).finite_pairs f (d + e)).toFinset ⊆ {(d, e)} := by
    rintro ⟨x, y⟩ h
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    have hx : x = d := support_monomial_subset a d h.2.1
    subst x
    simp [add_left_cancel h.1]
  refine (convolutionCoeff_eq_sum_of_subset _ _ α _ _ hs (by simp)).trans ?_
  simp

lemma convolution_monomial (f : NovikovSeries Γ ι A) (b : B) (α : A →+ B →+ C) (d e : ι → Γ) :
    (convolution f (monomial b d) α) (e + d) = α (f e) b := by
  rw [← convolution_flip, add_comm, monomial_convolution]
  rfl

lemma monomial_convolution_monomial (a : A) (b : B) (α : A →+ B →+ C) (d₁ d₂ : ι → Γ) :
    convolution (monomial a d₁) (monomial b d₂) α = monomial (α a b) (d₁ + d₂) := by
  ext d
  by_cases hd : d = d₁ + d₂
  · subst d
    rw [monomial_convolution]
    simp
  rw [coeff_monomial, ite_eq_right hd]
  by_contra hn
  obtain ⟨x, hx, y, hy, rfl⟩ := support_convolution_subset _ _ α hn
  exact hd (congrArg₂ (· + ·) (show x = d₁ from support_monomial_subset a d₁ hx)
    (show y = d₂ from support_monomial_subset b d₂ hy))

end Novikov.NovikovSeries
