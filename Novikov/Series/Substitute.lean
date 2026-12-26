module

public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Convolution -- shake: keep (convolution)
import Novikov.Series.Finite -- shake: keep (finiteness of pairs below a cutoff)
public import Novikov.Series.Map -- shake: keep (coefficientwise maps)
public import Novikov.Series.Module
public import Novikov.Series.Ring -- shake: keep (series semiring)
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.End

/-!
# Substitution of Novikov variables

A map `f : ι → ι'` induces a map `NovikovSeries Γ ι A → NovikovSeries Γ ι' A`
by summing exponents along the fibers of `f`. Substitution is functorial in the
variable set and commutes with convolution by any biadditive coefficient map.
In particular it acts by ring homomorphisms on scalar series and semilinear maps
on module-valued series.
-/

@[expose] public section

open Finset

namespace Novikov

variable {ι ι' A : Type*} [Fintype ι]
variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}

/-- Pushforward of exponent vectors along a map of variable sets. -/
noncomputable def pushExponents (f : ι → ι') (g : ι → Γ) : ι' → Γ :=
  open Classical in
  fun j => ∑ i with f i = j, g i

lemma pushExponents_apply_of_injective {φ : ι → ι'} (hφ : Function.Injective φ)
    (g : ι → Γ) (i : ι) :
    pushExponents φ g (φ i) = g i := by
  classical
  unfold pushExponents
  refine sum_eq_single_of_mem i ?_ ?_
  · simp
  · intro k hk hki
    exact (hki (hφ (mem_filter.mp hk).2)).elim

lemma pushExponents_eq_zero_of_not_mem {φ : ι → ι'} (g : ι → Γ) (j : ι')
    (hj : ∀ i, φ i ≠ j) :
    pushExponents φ g j = 0 := by
  classical
  simp [pushExponents, hj]

@[simp]
lemma pushExponents_zero (f : ι → ι') :
    pushExponents f (0 : ι → Γ) = 0 := by
  funext j
  simp [pushExponents]

lemma pushExponents_add (f : ι → ι') (g1 g2 : ι → Γ) :
    pushExponents f (g1 + g2) = pushExponents f g1 + pushExponents f g2 := by
  funext j
  simp [pushExponents, sum_add_distrib]

lemma pushExponents_comp [Fintype ι'] {ι'' : Type*} (f : ι → ι') (g : ι' → ι'') (d : ι → Γ) :
    pushExponents (g ∘ f) d = pushExponents g (pushExponents f d) := by
  classical
  funext k
  simpa [pushExponents] using
    (sum_fiberwise_eq_sum_filter univ (univ.filter fun j => g j = k) f d).symm

open Classical in
private lemma sum_pushExponents_image (f : ι → ι') (g : ι → Γ) :
    ∑ j ∈ univ.image f, (pushExponents f g j : ℝ) = ∑ i, (g i : ℝ) := by
  apply Finset.sum_image'
  intro i _
  exact AddSubmonoidClass.coe_finsetSum _ _

section Support

variable [Zero A]

/-- Only finitely many supported exponents push forward to a fixed exponent. -/
lemma finite_substitution_support (f : ι → ι') (s : NovikovSeries Γ ι A) (g' : ι' → Γ) :
    {g : ι → Γ | pushExponents f g = g' ∧ s g ≠ 0}.Finite := by
  classical
  refine (s.isNovikovSeries (fun _ => 1) (fun _ => zero_lt_one)
    ((∑ j ∈ univ.image f, (g' j : ℝ)) + 1)).subset ?_
  rintro g ⟨rfl, hg⟩
  refine ⟨hg, ?_⟩
  simp only [one_mul, sum_pushExponents_image]
  exact lt_add_one _

/-- Membership in the substitution support finset, unfolded to the explicit condition. -/
lemma mem_finite_substitution_support {f : ι → ι'} {s : NovikovSeries Γ ι A} {g' : ι' → Γ} {g} :
    g ∈ (finite_substitution_support f s g').toFinset ↔
      pushExponents f g = g' ∧ s g ≠ 0 :=
  (finite_substitution_support f s g').mem_toFinset

/-- Only finitely many supported pairs have a sum pushing forward to a fixed exponent. -/
lemma finite_substitute_convolution_support {B : Type*} [Zero B] (f : ι → ι')
    (s1 : NovikovSeries Γ ι A) (s2 : NovikovSeries Γ ι B) (g' : ι' → Γ) :
    {p : (ι → Γ) × (ι → Γ) | pushExponents f (p.1 + p.2) = g' ∧ s1 p.1 ≠ 0 ∧
      s2 p.2 ≠ 0}.Finite := by
  classical
  refine (finite_pair_lt s1.isNovikovSeries s2.isNovikovSeries (fun _ => 1)
    (fun _ => zero_lt_one) ((∑ j ∈ univ.image f, (g' j : ℝ)) + 1)).subset ?_
  rintro ⟨x, y⟩ ⟨rfl, hx, hy⟩
  refine ⟨hx, hy, ?_⟩
  simp only [one_mul, sum_pushExponents_image]
  exact lt_add_one _

end Support

variable [Fintype ι']

section Basic

variable [AddCommMonoid A]

/-- The underlying function of the substitution map. -/
noncomputable def substituteFun (f : ι → ι') (s : NovikovSeries Γ ι A) (g' : ι' → Γ) : A :=
  ∑ g ∈ (finite_substitution_support f s g').toFinset, s g

/-- The Novikov finiteness condition for the substituted series. -/
lemma isNovikovSeries_substituteFun (f : ι → ι') (s : NovikovSeries Γ ι A) :
    IsNovikovSeries (substituteFun f s) := by
  classical
  intro w' hw' C
  let w : ι → ℝ := fun i => w' (f i)
  refine ((s.isNovikovSeries w (fun i => hw' (f i)) C).image (pushExponents f)).subset ?_
  rintro g' ⟨hne, hlt⟩
  change substituteFun f s g' ≠ 0 at hne
  unfold substituteFun at hne
  obtain ⟨g, hg, hg_ne⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hpush := (mem_finite_substitution_support.mp hg).1
  refine ⟨g, ⟨hg_ne, ?_⟩, hpush⟩
  have heq : ∑ i, w i * (g i : ℝ) = ∑ j, w' j * (g' j : ℝ) := by
    rw [← hpush]
    simp only [pushExponents, w]
    rw [← sum_fiberwise univ f (fun i => w' (f i) * (g i : ℝ))]
    refine sum_congr rfl fun j _ => ?_
    rw [AddSubmonoidClass.coe_finsetSum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [heq]
  exact hlt

/-- The map on Novikov series induced by a map of variable sets. -/
noncomputable def substitute (f : ι → ι') (s : NovikovSeries Γ ι A) : NovikovSeries Γ ι' A :=
  ⟨substituteFun f s, isNovikovSeries_substituteFun f s⟩

lemma substitute_apply (f : ι → ι') (s : NovikovSeries Γ ι A) (d' : ι' → Γ) :
    substitute f s d' = ∑ d ∈ (finite_substitution_support f s d').toFinset, s d := rfl

lemma exists_of_substitute_ne_zero {f : ι → ι'} {s : NovikovSeries Γ ι A} {d' : ι' → Γ}
    (h : substitute f s d' ≠ 0) : ∃ d, pushExponents f d = d' ∧ s d ≠ 0 := by
  rw [substitute_apply] at h
  obtain ⟨d, hd, -⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨d, mem_finite_substitution_support.mp hd⟩

/-- The sum may be enlarged inside the same fiber, since the extra coefficients vanish. -/
private lemma substitute_eq_sum_of_subset (f : ι → ι') (s : NovikovSeries Γ ι A)
    (d' : ι' → Γ) (t : Finset (ι → Γ)) (hs : (finite_substitution_support f s d').toFinset ⊆ t)
    (ht : ∀ d ∈ t, pushExponents f d = d') :
    substitute f s d' = ∑ d ∈ t, s d := by
  rw [substitute_apply]
  refine sum_subset hs fun d hd hnot => ?_
  exact of_not_not fun hn => hnot (mem_finite_substitution_support.mpr ⟨ht d hd, hn⟩)

private lemma substitute_apply_of_unique (f : ι → ι') (s : NovikovSeries Γ ι A)
    {d : ι → Γ} {d' : ι' → Γ} (hd : pushExponents f d = d')
    (h : ∀ e, pushExponents f e = d' → s e ≠ 0 → e = d) :
    substitute f s d' = s d := by
  rw [substitute_apply]
  refine sum_eq_single d ?_ ?_
  · intro e he hne
    obtain ⟨he', hn⟩ := mem_finite_substitution_support.mp he
    exact (hne (h e he' hn)).elim
  · exact fun hnot => of_not_not fun hn => hnot (mem_finite_substitution_support.mpr ⟨hd, hn⟩)

/-- Substitution along the identity map is the identity. -/
lemma substitute_id (s : NovikovSeries Γ ι A) :
    substitute (id : ι → ι) s = s := by
  ext d
  have hpush (g : ι → Γ) : pushExponents id g = g :=
    funext fun i => pushExponents_apply_of_injective Function.injective_id g i
  exact substitute_apply_of_unique id s (hpush d) fun g hg _ => (hpush g).symm.trans hg

/-- Substitution along a composite is the composite of the two substitutions. -/
lemma substitute_comp {ι'' : Type*} [Fintype ι''] (f : ι → ι') (g : ι' → ι'')
    (s : NovikovSeries Γ ι A) :
    substitute (g ∘ f) s = substitute g (substitute f s) := by
  classical
  ext d''
  let t := (finite_substitution_support (g ∘ f) s d'').toFinset
  have hpush (d) (hd : d ∈ t) : pushExponents g (pushExponents f d) = d'' := by
    rw [← pushExponents_comp]
    exact (mem_finite_substitution_support.mp hd).1
  have hs : (finite_substitution_support g (substitute f s) d'').toFinset ⊆
      t.image (pushExponents f) := by
    intro e he
    obtain ⟨hge, hne⟩ := mem_finite_substitution_support.mp he
    obtain ⟨d, hd, hn⟩ := exists_of_substitute_ne_zero hne
    refine mem_image.mpr ⟨d, mem_finite_substitution_support.mpr ⟨?_, hn⟩, hd⟩
    rw [pushExponents_comp, hd, hge]
  have ht : ∀ e ∈ t.image (pushExponents f), pushExponents g e = d'' := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    exact hpush d hd
  rw [substitute_eq_sum_of_subset g (substitute f s) d'' _ hs ht, substitute_apply]
  symm
  apply sum_image'
  intro d hd
  refine substitute_eq_sum_of_subset f s _ _ ?_ ?_
  · intro e he
    obtain ⟨he', hn⟩ := mem_finite_substitution_support.mp he
    refine mem_filter.mpr ⟨mem_finite_substitution_support.mpr ⟨?_, hn⟩, he'⟩
    rw [pushExponents_comp, he', hpush d hd]
  · exact fun _ he => (mem_filter.mp he).2

/-- Substitution preserves addition. -/
lemma substitute_add (f : ι → ι') (s₁ s₂ : NovikovSeries Γ ι A) :
    substitute f (s₁ + s₂) = substitute f s₁ + substitute f s₂ := by
  classical
  ext d'
  let t₁ := (finite_substitution_support f s₁ d').toFinset
  let t₂ := (finite_substitution_support f s₂ d').toFinset
  have ht : ∀ d ∈ t₁ ∪ t₂, pushExponents f d = d' := by
    intro d hd
    rcases mem_union.mp hd with h | h <;> exact (mem_finite_substitution_support.mp h).1
  have hs : (finite_substitution_support f (s₁ + s₂) d').toFinset ⊆ t₁ ∪ t₂ := by
    intro d hd
    obtain ⟨hpush, hn⟩ := mem_finite_substitution_support.mp hd
    apply mem_union.mpr
    by_cases h₁ : s₁ d = 0
    · right
      refine mem_finite_substitution_support.mpr ⟨hpush, ?_⟩
      simpa only [NovikovSeries.coeff_add, h₁, zero_add] using hn
    · exact Or.inl (mem_finite_substitution_support.mpr ⟨hpush, h₁⟩)
  rw [NovikovSeries.coeff_add, substitute_eq_sum_of_subset f (s₁ + s₂) d' _ hs ht,
    substitute_eq_sum_of_subset f s₁ d' (t₁ ∪ t₂) subset_union_left ht,
    substitute_eq_sum_of_subset f s₂ d' (t₁ ∪ t₂) subset_union_right ht]
  simp only [NovikovSeries.coeff_add, sum_add_distrib]

/-- Substitution preserves zero. -/
lemma substitute_zero (f : ι → ι') :
    substitute f (0 : NovikovSeries Γ ι A) = 0 := by
  ext d'
  simp only [substitute_apply, NovikovSeries.coeff_zero, sum_const_zero]

/-- Substitution as an additive homomorphism. -/
noncomputable def substituteAddHom (f : ι → ι') :
    NovikovSeries Γ ι A →+ NovikovSeries Γ ι' A where
  toFun := substitute f
  map_zero' := substitute_zero f
  map_add' := substitute_add f

/-- The additive substitution homomorphism evaluates to raw substitution. -/
@[simp]
lemma substituteAddHom_apply (f : ι → ι') (x : NovikovSeries Γ ι A) :
    substituteAddHom f x = substitute f x :=
  rfl

/-- Applying an additive map coefficientwise commutes with substitution. -/
lemma map_substitute {B : Type*} [AddCommMonoid B]
    (g : A →+ B) (f : ι → ι') (x : NovikovSeries Γ ι A) :
    Novikov.map g (substitute f x) = substitute f (Novikov.map g x) := by
  ext d'
  let t := (finite_substitution_support f x d').toFinset
  have hs : (finite_substitution_support f (Novikov.map g x) d').toFinset ⊆ t := by
    intro d hd
    obtain ⟨hpush, hn⟩ := mem_finite_substitution_support.mp hd
    refine mem_finite_substitution_support.mpr ⟨hpush, fun h => hn ?_⟩
    rw [Novikov.map_apply, h, map_zero]
  rw [Novikov.map_apply, substitute_apply f x d',
    substitute_eq_sum_of_subset f (Novikov.map g x) d' t hs
      (fun _ hd => (mem_finite_substitution_support.mp hd).1)]
  exact map_sum g _ _

/-- Substitution pushes forward the exponent of a monomial without changing its coefficient. -/
lemma substitute_monomial (f : ι → ι') (a : A) (d : ι → Γ) :
    substitute f (NovikovSeries.monomial a d) = NovikovSeries.monomial a (pushExponents f d) := by
  ext e
  rw [NovikovSeries.coeff_monomial]
  by_cases he : e = pushExponents f d
  · rw [ite_eq_left he]
    calc
      substitute f (NovikovSeries.monomial a d) e = NovikovSeries.monomial a d d :=
        substitute_apply_of_unique f (NovikovSeries.monomial a d) he.symm fun _ _ h =>
          NovikovSeries.support_monomial_subset a d h
      _ = a := by simp
  · rw [ite_eq_right he]
    by_contra h
    obtain ⟨g, hg, hn⟩ := exists_of_substitute_ne_zero h
    have hgd : g = d := NovikovSeries.support_monomial_subset a d hn
    exact he (hg.symm.trans (congrArg (pushExponents f) hgd))

lemma substitute_one [One A] (f : ι → ι') :
    substitute f (1 : NovikovSeries Γ ι A) = 1 := by
  rw [NovikovSeries.one_def, substitute_monomial, pushExponents_zero, NovikovSeries.one_def]

/-- If the variable map is injective, substitution has exactly one possible
coefficient contribution: pull back along the image coordinates, provided all
coordinates outside the image vanish. -/
lemma substitute_apply_of_injective [DecidableEq ι'] {φ : ι → ι'}
    (hφ : Function.Injective φ) (f : NovikovSeries Γ ι A) (d' : ι' → Γ) :
    substitute φ f d' =
      if ∀ j, (∀ i, φ i ≠ j) → d' j = 0 then f (fun i => d' (φ i)) else 0 := by
  classical
  by_cases hzero : ∀ j, (∀ i, φ i ≠ j) → d' j = 0
  · rw [ite_eq_left hzero]
    refine substitute_apply_of_unique φ f ?_ ?_
    · funext j
      by_cases hj : ∃ i, φ i = j
      · obtain ⟨i, rfl⟩ := hj
        exact pushExponents_apply_of_injective hφ (fun i => d' (φ i)) i
      · have hj' : ∀ i, φ i ≠ j := fun i hi => hj ⟨i, hi⟩
        rw [pushExponents_eq_zero_of_not_mem _ j hj', hzero j hj']
    · intro g hg _
      funext i
      rw [← pushExponents_apply_of_injective hφ g i, hg]
  · rw [ite_eq_right hzero]
    by_contra h
    obtain ⟨g, hg, -⟩ := exists_of_substitute_ne_zero h
    apply hzero
    intro j hj
    rw [← hg]
    exact pushExponents_eq_zero_of_not_mem g j hj

/-- Coefficient formula for substitution along the constant map `Unit → ι'`
sending the unique point to `k`: the coefficient at `d` is the level-one
coefficient at `d k`, provided every other coordinate vanishes. -/
lemma substitute_const_apply [DecidableEq ι'] (k : ι')
    (f : NovikovSeries Γ Unit A) (d : ι' → Γ) :
    substitute (fun _ : Unit => k) f d =
      if ∀ j, j ≠ k → d j = 0 then f (fun _ : Unit => d k) else 0 := by
  rw [substitute_apply_of_injective (φ := fun _ : Unit => k)
    (hφ := fun _ _ _ => Subsingleton.elim _ _) f d]
  have hiff : (∀ j, (∀ _ : Unit, (k : ι') ≠ j) → d j = 0) ↔
      (∀ j, j ≠ k → d j = 0) := by
    constructor
    · intro h j hj; exact h j (fun _ => Ne.symm hj)
    · intro h j hj; exact h j (Ne.symm (hj ()))
  simp only [hiff]

/-- Coefficient formula for substitution along an injective `φ` whose image omits
exactly one index `k` (characterized by `hk`): the only nonvanishing case forces
`d k = 0` and reindexes along `φ`. This is the shared core of the coefficient
formulas for the injective face maps `π₁₂, π₁₃, π₂₃`. -/
lemma substitute_apply_singleton_compl {φ : ι → ι'}
    (hφ : Function.Injective φ) (k : ι') (hk : ∀ j, (∀ i, φ i ≠ j) ↔ j = k)
    (f : NovikovSeries Γ ι A) (d : ι' → Γ) :
    substitute φ f d = if d k = 0 then f (fun i => d (φ i)) else 0 := by
  classical
  rw [substitute_apply_of_injective hφ f d]
  have hiff : (∀ j, (∀ i, φ i ≠ j) → d j = 0) ↔ d k = 0 := by
    constructor
    · intro h; exact h k ((hk k).mpr rfl)
    · intro h j hj; rw [(hk j).mp hj]; exact h
  simp only [hiff]

end Basic

section Convolution

variable {B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
variable (f : ι → ι') (s1 : NovikovSeries Γ ι A) (s2 : NovikovSeries Γ ι B) (α : A →+ B →+ C)

/-- Group pairs of supported exponents by their sum before pushing it forward. -/
private lemma substitute_convolution_eq_sum (g' : ι' → Γ) :
    substitute f (s1.convolution s2 α) g' =
      ∑ p ∈ (finite_substitute_convolution_support f s1 s2 g').toFinset, α (s1 p.1) (s2 p.2) := by
  classical
  let P := (finite_substitute_convolution_support f s1 s2 g').toFinset
  let add : (ι → Γ) × (ι → Γ) → (ι → Γ) := fun p => p.1 + p.2
  have hs : (finite_substitution_support f (s1.convolution s2 α) g').toFinset ⊆ P.image add := by
    intro d hd
    obtain ⟨hpush, hn⟩ := mem_finite_substitution_support.mp hd
    obtain ⟨x, hx, y, hy, rfl⟩ := s1.support_convolution_subset s2 α hn
    exact mem_image.mpr ⟨(x, y), (Set.Finite.mem_toFinset _).mpr ⟨hpush, hx, hy⟩, rfl⟩
  have ht : ∀ d ∈ P.image add, pushExponents f d = g' := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact hp.1
  rw [substitute_eq_sum_of_subset f (s1.convolution s2 α) g' _ hs ht]
  apply sum_image'
  intro p hp
  refine NovikovSeries.convolutionCoeff_eq_sum_of_subset s1 s2 α (add p)
    (P.filter fun q => add q = add p) ?_ ?_
  · intro q hq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
    refine mem_filter.mpr ⟨?_, hq.1⟩
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hq.1]
    exact ⟨ht _ (mem_image_of_mem add hp), hq.2⟩
  · exact fun _ hq => (mem_filter.mp hq).2

/-- Group the same pairs by the two pushed-forward exponents before convolving. -/
private lemma convolution_substitute_eq_sum (g' : ι' → Γ) :
    (substitute f s1).convolution (substitute f s2) α g' =
      ∑ p ∈ (finite_substitute_convolution_support f s1 s2 g').toFinset, α (s1 p.1) (s2 p.2) := by
  classical
  let P := (finite_substitute_convolution_support f s1 s2 g').toFinset
  let push : (ι → Γ) × (ι → Γ) → (ι' → Γ) × (ι' → Γ) :=
    fun p => (pushExponents f p.1, pushExponents f p.2)
  have hs : ((substitute f s1).finite_pairs (substitute f s2) g').toFinset ⊆ P.image push := by
    intro q hq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
    obtain ⟨x, hx, h₁⟩ := exists_of_substitute_ne_zero hq.2.1
    obtain ⟨y, hy, h₂⟩ := exists_of_substitute_ne_zero hq.2.2
    refine mem_image.mpr ⟨(x, y), ?_, Prod.ext hx hy⟩
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨by rw [pushExponents_add, hx, hy, hq.1], h₁, h₂⟩
  have ht : ∀ q ∈ P.image push, q.1 + q.2 = g' := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact (pushExponents_add f p.1 p.2).symm.trans hp.1
  calc
    _ = ∑ q ∈ P.image push, α (substitute f s1 q.1) (substitute f s2 q.2) :=
      NovikovSeries.convolutionCoeff_eq_sum_of_subset (substitute f s1) (substitute f s2)
        α g' _ hs ht
    _ = ∑ p ∈ P, α (s1 p.1) (s2 p.2) := by
      apply sum_image'
      intro p hp
      have hfiber : (P.filter fun q => push q = push p) =
          (finite_substitution_support f s1 (pushExponents f p.1)).toFinset ×ˢ
          (finite_substitution_support f s2 (pushExponents f p.2)).toFinset := by
        ext q
        simp only [P, push, mem_filter, mem_product, Prod.mk.injEq,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · exact fun h => ⟨⟨h.2.1, h.1.2.1⟩, h.2.2, h.1.2.2⟩
        · rintro ⟨⟨hx, h₁⟩, hy, h₂⟩
          refine ⟨⟨?_, h₁, h₂⟩, hx, hy⟩
          rw [pushExponents_add, hx, hy]
          exact ht _ (mem_image_of_mem push hp)
      rw [hfiber, sum_product, substitute_apply, substitute_apply, ← AddMonoidHom.flip_apply,
        map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [AddMonoidHom.flip_apply, map_sum]

/-- Substitution commutes with convolution by an arbitrary biadditive coefficient map. -/
lemma substitute_convolution :
    substitute f (s1.convolution s2 α) = (substitute f s1).convolution (substitute f s2) α := by
  ext g'
  rw [substitute_convolution_eq_sum, convolution_substitute_eq_sum]

end Convolution

lemma substitute_mul [NonUnitalNonAssocSemiring A] (f : ι → ι') (s1 s2 : NovikovSeries Γ ι A) :
    substitute f (s1 * s2) = substitute f s1 * substitute f s2 :=
  substitute_convolution f s1 s2 AddMonoidHom.mul

section Semiring

variable [Semiring A]

/-- A coefficientwise ring homomorphism commutes with substitution. -/
lemma mapRingHom_substitute {B : Type*} [Semiring B]
    (g : A →+* B) (φ : ι → ι') (f : NovikovSeries Γ ι A) :
    mapRingHom g (substitute φ f) = substitute φ (mapRingHom g f) :=
  map_substitute g.toAddMonoidHom φ f

lemma substitute_algebraMap (f : ι → ι') (a : A) :
    substitute f (algebraMapNovikov a : NovikovSeries Γ ι A) =
      (algebraMapNovikov a : NovikovSeries Γ ι' A) := by
  change substitute f (NovikovSeries.monomial a (0 : ι → Γ)) =
    NovikovSeries.monomial a (0 : ι' → Γ)
  rw [substitute_monomial, pushExponents_zero]

/-- Substitution is a ring homomorphism. -/
noncomputable def substituteRingHom (f : ι → ι') :
    NovikovSeries Γ ι A →+* NovikovSeries Γ ι' A :=
  { substituteAddHom f with
    map_one' := substitute_one f
    map_mul' := substitute_mul f }

/-- The substitution ring homomorphism evaluates to raw substitution. -/
@[simp]
lemma substituteRingHom_apply (f : ι → ι') (x : NovikovSeries Γ ι A) :
    substituteRingHom f x = substitute f x :=
  rfl

/-- Substitution commutes with the constant-series embeddings. -/
lemma substituteRingHom_comp_algebraMapNovikov (f : ι → ι') :
    (substituteRingHom (Γ := Γ) (A := A) f).comp
        (algebraMapNovikov (Γ := Γ) (ι := ι)) =
      algebraMapNovikov (Γ := Γ) (ι := ι') := by
  apply RingHom.ext
  intro a
  exact substitute_algebraMap (Γ := Γ) f a

variable {M : Type*} [AddCommMonoid M] [Module A M]

lemma substitute_smul (f : ι → ι') (s : NovikovSeries Γ ι A) (x : NovikovSeries Γ ι M) :
    substitute f (s • x) = substitute f s • substitute f x :=
  substitute_convolution f s x (smulAddHom A M)

/-- Substitution of module-valued series is semilinear over substitution of scalars. -/
noncomputable def substituteLinearMap (f : ι → ι') :
    NovikovSeries Γ ι M →ₛₗ[substituteRingHom (Γ := Γ) (A := A) f] NovikovSeries Γ ι' M where
  toFun := substitute f
  map_add' := substitute_add f
  map_smul' := substitute_smul f

@[simp]
lemma substituteLinearMap_apply (f : ι → ι') (x : NovikovSeries Γ ι M) :
    substituteLinearMap (A := A) f x = substitute f x := rfl

end Semiring

section CommSemiring

variable [CommSemiring A]

/-- Substitution as an algebra homomorphism. -/
noncomputable def substituteAlgHom (f : ι → ι') :
    NovikovSeries Γ ι A →ₐ[A] NovikovSeries Γ ι' A :=
  { substituteRingHom f with commutes' := substitute_algebraMap f }

/-- The substitution algebra homomorphism evaluates to raw substitution. -/
@[simp]
lemma substituteAlgHom_apply (f : ι → ι') (x : NovikovSeries Γ ι A) :
    substituteAlgHom f x = substitute f x :=
  rfl

end CommSemiring

end Novikov
