module

public import Novikov.Descent.Product.Ring
import Novikov.Series.Ring -- shake: keep (support of products)
public import Novikov.Series.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.Finite -- shake: keep (direct API dependency)
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Northcott
import Mathlib.Order.SetNotation
import Mathlib.Tactic.Linarith

/-!
# Support combinatorics for product-field descent

This file develops the support-theoretic and numerical lemmas used by the product-field
descent estimate. For the coefficientwise image criterion see `Novikov.Series.Product`.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract
open scoped BigOperators

namespace Novikov.Descent

noncomputable section

universe u v

variable {S : Type*} [SetLike S ℝ] {Γ : S}

/-- A finite family of predicates with lower bounds admits one common lower
bound. -/
lemma exists_common_lower_bound_of_finite {α β : Type*} [Finite α]
    (W : β → ℝ) (P : α → β → Prop)
    (h : ∀ a, ∃ C : ℝ, ∀ b, P a b → C ≤ W b) :
    ∃ C : ℝ, ∀ a b, P a b → C ≤ W b := by
  choose C hC using h
  obtain ⟨C₀, hC₀⟩ := Finite.exists_ge C
  exact ⟨C₀, fun a b hab => (hC₀ a).trans (hC a b hab)⟩

/-- Weight `(x,y) ↦ 2*x + y`, expressed as a positive weight vector. -/
def twoOneWeight : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1

lemma twoOneWeight_pos (i : Fin 2) : 0 < twoOneWeight i := by
  by_cases hi : i = 0
  · simp [twoOneWeight, hi]
  · simp [twoOneWeight, hi]

/-- Abstract numerical core of the generator lower-bound argument.  If each
minimal generator exponent is related to a transition exponent whose support is
bounded below for `(x,y) ↦ 2*x + y`, then all generator exponents are bounded
below by the same constant. -/
private lemma lower_bound_of_transition_relation {I J : Type*}
    (G : I → J → Set ℝ) (A : I → J → J → Set (ℝ × ℝ)) (C : ℝ)
    (hA : ∀ i j k p, p ∈ A i j k → C ≤ 2 * p.1 + p.2)
    (hrel : ∀ i j x, x ∈ G i j →
      ∃ k p y, p ∈ A i j k ∧ y ∈ G i k ∧ p.1 = x ∧ p.2 + y = 0)
    (hmin : ∀ i, (∃ x, ∃ j, x ∈ G i j) →
      ∃ D, (∃ j, D ∈ G i j) ∧ ∀ x j, x ∈ G i j → D ≤ x) :
    ∀ i j x, x ∈ G i j → C ≤ x := by
  intro i j x hx
  rcases hmin i ⟨x, j, hx⟩ with ⟨D, ⟨jD, hDjD⟩, hDmin⟩
  rcases hrel i jD D hDjD with ⟨k, p, y, hpA, hyG, hp1, hp2⟩
  have hC : C ≤ 2 * p.1 + p.2 := hA i jD k p hpA
  have hDy : D ≤ y := hDmin y k hyG
  have hDx : D ≤ x := hDmin x j hx
  rw [hp1] at hC
  linarith

/-- Real-valued support of a one-variable Novikov series. -/
def oneVarSupportReal {A : Type*} [AddCommGroup A]
    (x : NovikovSeries Γ Unit A) : Set ℝ :=
  {r | ∃ d, x d ≠ 0 ∧ r = (d () : ℝ)}

/-- If a finite family of one-variable series has a nonzero coefficient,
its supports have a least real exponent. -/
private lemma oneVarSupportReal_exists_min_for_family {J A : Type*} [Finite J]
    [AddCommGroup A] (x : J → NovikovSeries Γ Unit A)
    (hne : ∃ r, ∃ j, r ∈ oneVarSupportReal (x j)) :
    ∃ D, (∃ j, D ∈ oneVarSupportReal (x j)) ∧
      ∀ r j, r ∈ oneVarSupportReal (x j) → D ≤ r := by
  have hT : IsNovikovFinite (⋃ j, (x j).support) :=
    Novikov.IsNovikovFinite.iUnion fun j => (x j).isNovikovSeries
  obtain ⟨_, j, d, hd, _⟩ := hne
  obtain ⟨e, he, hmin⟩ := hT.exists_min_unit ⟨d, Set.mem_iUnion.2 ⟨j, hd⟩⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 he
  refine ⟨(e () : ℝ), ⟨k, e, hk, rfl⟩, ?_⟩
  rintro _ i ⟨f, hf, rfl⟩
  exact hmin f (Set.mem_iUnion.2 ⟨i, hf⟩)

/-- Instantiation of `lower_bound_of_transition_relation` for finite families of
one-variable Novikov series. -/
lemma lower_bound_of_series_transition_relation
    {I J : Type*} [Finite J]
    {A : I → Type*} [∀ i, AddCommGroup (A i)]
    (g : ∀ i, J → NovikovSeries Γ Unit (A i))
    (T : I → J → J → Set (ℝ × ℝ)) (C : ℝ)
    (hT : ∀ i j k p, p ∈ T i j k → C ≤ 2 * p.1 + p.2)
    (hrel : ∀ i j x, x ∈ oneVarSupportReal (g i j) →
      ∃ k p y, p ∈ T i j k ∧ y ∈ oneVarSupportReal (g i k) ∧ p.1 = x ∧ p.2 + y = 0) :
    ∀ i j x, x ∈ oneVarSupportReal (g i j) → C ≤ x := by
  intro i j x hx
  refine lower_bound_of_transition_relation
      (fun i j => oneVarSupportReal (g i j)) T C hT hrel ?_ i j x hx
  intro i hne
  exact oneVarSupportReal_exists_min_for_family (g i) hne

/-- Real-valued support union of a family of two-variable Novikov series. -/
def twoVarSupportRealUnion {J A : Type*} [AddCommGroup A]
    (a : J → NovikovSeries Γ (Fin 2) A) : Set (ℝ × ℝ) :=
  {p | ∃ j d, a j d ≠ 0 ∧ p = ((d 0 : ℝ), (d 1 : ℝ))}

/-- A finite family of two-variable Novikov supports is finite under each closed
`x + y` cutoff, after coercing exponents to real numbers. -/
private lemma twoVarSupportRealUnion_finite_weighted_le {J A : Type*} [Finite J] [AddCommGroup A]
    (a : J → NovikovSeries Γ (Fin 2) A) (C : ℝ) :
    {p ∈ twoVarSupportRealUnion a | p.1 + p.2 ≤ C}.Finite := by
  let T := ⋃ j, (a j).support
  have hT : IsNovikovFinite T :=
    Novikov.IsNovikovFinite.iUnion fun j => (a j).isNovikovSeries
  have hfin := hT.northcott (fun _ => 1) (fun _ => zero_lt_one) |>.finite_le C
  refine (hfin.image (fun d : T => ((d.val 0 : ℝ), (d.val 1 : ℝ)))).subset ?_
  rintro _ ⟨⟨j, d, hd, rfl⟩, hle⟩
  refine ⟨⟨d, Set.mem_iUnion.2 ⟨j, hd⟩⟩, ?_, rfl⟩
  change ∑ i, (1 : ℝ) * (d i : ℝ) ≤ C
  simpa only [Fin.sum_univ_two, one_mul] using hle

/-- A numerical lower bound on the one-variable exponent yields finiteness of
possible second-coordinate values below each combined cutoff. -/
lemma twoVarSupportRealUnion_y_finite_of_lower_bound'
    {JA A : Type*} [Finite JA] [AddCommGroup A]
    (a : JA → NovikovSeries Γ (Fin 2) A)
    (D C : ℝ) :
    {y | ∃ p x,
        p ∈ twoVarSupportRealUnion a ∧ D ≤ x ∧ y = p.2 ∧ p.1 + x + p.2 ≤ C}.Finite := by
  let P : Set (ℝ × ℝ) := {p ∈ twoVarSupportRealUnion a | p.1 + p.2 ≤ C - D}
  have hP : P.Finite := twoVarSupportRealUnion_finite_weighted_le a (C - D)
  refine Set.Finite.subset (hP.image Prod.snd) ?_
  intro y hy
  rcases hy with ⟨p, x, hp, hDx, rfl, hsum⟩
  refine ⟨p, ⟨hp, ?_⟩, rfl⟩
  linarith

/-- The real-exponent map on one-variable exponents has finite preimages of
finite sets. -/
lemma unitExponentReal_preimage_finite (Y : Set ℝ) (hY : Y.Finite) :
    {d : Unit → Γ | (d () : ℝ) ∈ Y}.Finite := by
  refine hY.preimage ?_
  intro d hd e he hde
  ext u
  have hu : u = () := Subsingleton.elim u ()
  subst hu
  exact hde

/-- A nonzero coefficient of a finite sum of products has a supporting
summand and a decomposition of its exponent. -/
private lemma exists_mul_support_of_sum_coeff_ne
    {ι J A : Type*} [Fintype ι] [Fintype J] [CommRing A]
    [AddSubmonoidClass S ℝ]
    (a b : J → NovikovSeries Γ ι A) (d : ι → Γ)
    (h : ((∑ k : J, a k * b k) : NovikovSeries Γ ι A).coeff d ≠ 0) :
    ∃ k e q, (a k).coeff e ≠ 0 ∧ (b k).coeff q ≠ 0 ∧ e + q = d := by
  rw [NovikovSeries.coeff_apply, NovikovSeries.coeff_sum] at h
  rcases Finset.exists_ne_zero_of_sum_ne_zero h with ⟨k, _hk_mem, hk_ne⟩
  have hprod_mem : d ∈ ((a k * b k) : NovikovSeries Γ ι A).support := hk_ne
  have hsub := NovikovSeries.support_mul_subset (a k) (b k) hprod_mem
  rw [Set.mem_add] at hsub
  rcases hsub with ⟨e, he, q, hq, heq⟩
  rw [NovikovSeries.mem_support] at he hq
  exact ⟨k, e, q, he, hq, heq⟩

/-- A coordinate identity of the form `π₁ g_j = ∑ₖ a_jk π₂ g_k`
produces the forward support relation used in the lower-bound argument. -/
lemma forward_relation_of_coord_eq {J A : Type*} [Fintype J] [CommRing A]
    (g : J → (realC A).R₁) (a : J → J → (realC A).R₂)
    (hcoord : ∀ j, (realC A).π₁ (g j) = ∑ k : J, a j k * (realC A).π₂ (g k)) :
    ∀ j x, x ∈ oneVarSupportReal (Γ := (⊤ : AddSubgroup ℝ)) (g j) →
      ∃ k p y,
        (∃ d : Fin 2 → (⊤ : AddSubgroup ℝ), (a j k).coeff d ≠ 0 ∧
          p = ((d 0 : ℝ), (d 1 : ℝ))) ∧
        y ∈ oneVarSupportReal (Γ := (⊤ : AddSubgroup ℝ)) (g k) ∧
        p.1 = x ∧ p.2 + y = 0 := by
  intro j x hx
  rcases hx with ⟨dx, hdx, rfl⟩
  let d2 : Fin 2 → (⊤ : AddSubgroup ℝ) := fun r => if r = 0 then dx () else 0
  have hd2_zero : d2 1 = 0 := by simp [d2]
  have hd2_dx : (fun _ : Unit => d2 0) = dx := by
    ext u
    simp [d2]
  have hπ1_ne : ((realC A).π₁ (g j)).coeff d2 ≠ 0 := by
    rw [novikovCosimplicialRing_π₁_apply, ite_eq_left hd2_zero, hd2_dx]
    exact hdx
  have hval := congrArg (fun z : (realC A).R₂ => z.coeff d2) (hcoord j)
  have hrhs_ne : ((∑ k : J, a j k * (realC A).π₂ (g k)) : (realC A).R₂).coeff d2 ≠ 0 := by
    intro hzero
    apply hπ1_ne
    simpa using hval.trans hzero
  rcases exists_mul_support_of_sum_coeff_ne
      (fun k : J => a j k) (fun k : J => (realC A).π₂ (g k)) d2 hrhs_ne with
    ⟨k, e, q, heA, hqπ2, heq⟩
  rw [novikovCosimplicialRing_π₂_apply] at hqπ2
  have hq0 : q 0 = 0 := by
    by_contra hq0
    simp [hq0] at hqπ2
  have hgq : (g k).coeff (fun _ : Unit => q 1) ≠ 0 := by
    simpa [hq0] using hqπ2
  let p : ℝ × ℝ := ((e 0 : ℝ), (e 1 : ℝ))
  let y : ℝ := (q 1 : ℝ)
  refine ⟨k, p, y, ?_, ?_, ?_, ?_⟩
  · exact ⟨e, heA, rfl⟩
  · exact ⟨fun _ : Unit => q 1, hgq, rfl⟩
  · dsimp [p, d2] at heq ⊢
    have h0 := congrFun heq 0
    have h0' : e 0 = dx () := by simpa [hq0, d2] using h0
    exact congrArg Subtype.val h0'
  · dsimp [p, y] at heq ⊢
    have h1 := congrFun heq 1
    have h1' : e 1 + q 1 = 0 := by simpa [d2] using h1
    have h1r := congrArg Subtype.val h1'
    simpa using h1r

/-- A coordinate identity of the form `π₂ g_j = ∑ₖ b_jk π₁ g_k`
produces the inverse support relation used in the finite-below argument. -/
lemma inverse_relation_of_coord_eq {J A : Type*} [Fintype J] [CommRing A]
    (g : J → (realC A).R₁) (b : J → J → (realC A).R₂)
    (hcoord : ∀ j, (realC A).π₂ (g j) = ∑ k : J, b j k * (realC A).π₁ (g k)) :
    ∀ j y, y ∈ oneVarSupportReal (Γ := (⊤ : AddSubgroup ℝ)) (g j) →
      ∃ k p x,
        (∃ d : Fin 2 → (⊤ : AddSubgroup ℝ), (b j k).coeff d ≠ 0 ∧
          p = ((d 0 : ℝ), (d 1 : ℝ))) ∧
        x ∈ oneVarSupportReal (Γ := (⊤ : AddSubgroup ℝ)) (g k) ∧
        p.1 + x = 0 ∧ p.2 = y := by
  intro j y hy
  rcases hy with ⟨dy, hdy, rfl⟩
  let d2 : Fin 2 → (⊤ : AddSubgroup ℝ) := fun r => if r = 0 then 0 else dy ()
  have hd2_zero : d2 0 = 0 := by simp [d2]
  have hd2_dy : (fun _ : Unit => d2 1) = dy := by
    ext u
    simp [d2]
  have hπ2_ne : ((realC A).π₂ (g j)).coeff d2 ≠ 0 := by
    rw [novikovCosimplicialRing_π₂_apply, ite_eq_left hd2_zero, hd2_dy]
    exact hdy
  have hval := congrArg (fun z : (realC A).R₂ => z.coeff d2) (hcoord j)
  have hrhs_ne : ((∑ k : J, b j k * (realC A).π₁ (g k)) : (realC A).R₂).coeff d2 ≠ 0 := by
    intro hzero
    apply hπ2_ne
    simpa using hval.trans hzero
  rcases exists_mul_support_of_sum_coeff_ne
      (fun k : J => b j k) (fun k : J => (realC A).π₁ (g k)) d2 hrhs_ne with
    ⟨k, e, q, heB, hqπ1, heq⟩
  rw [novikovCosimplicialRing_π₁_apply] at hqπ1
  have hq1 : q 1 = 0 := by
    by_contra hq1
    simp [hq1] at hqπ1
  have hgq : (g k).coeff (fun _ : Unit => q 0) ≠ 0 := by
    simpa [hq1] using hqπ1
  let p : ℝ × ℝ := ((e 0 : ℝ), (e 1 : ℝ))
  let x : ℝ := (q 0 : ℝ)
  refine ⟨k, p, x, ?_, ?_, ?_, ?_⟩
  · exact ⟨e, heB, rfl⟩
  · exact ⟨fun _ : Unit => q 0, hgq, rfl⟩
  · dsimp [p, x] at heq ⊢
    have h0 := congrFun heq 0
    have h0' : e 0 + q 0 = 0 := by simpa [d2] using h0
    have h0r := congrArg Subtype.val h0'
    simpa using h0r
  · dsimp [p, d2] at heq ⊢
    have h1 := congrFun heq 1
    have h1' : e 1 = dy () := by simpa [hq1, d2] using h1
    exact congrArg Subtype.val h1'

end

end Novikov.Descent
