module

public import Novikov.Series.OneVar.Basic
public import Novikov.Series.Basic -- shake: keep (coefficients)
import Novikov.Series.Finite -- shake: keep (support bounds)
public import Novikov.Series.Convolution -- shake: keep (convolution)
public import Novikov.Series.Ring -- shake: keep (series multiplication)
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Filtration by lower bounds on support

The additive subgroups `filtration Γ A D` decrease with `D`. Their union is the whole
space, and convolution adds filtration depths. See `Novikov.Series.OneVar` for the topology.
-/

@[expose] public section

open Pointwise

namespace Novikov

variable {A : Type*} {S : Type*} [SetLike S ℝ] {Γ : S}

/-- The additive subgroup of series with support bounded below by `D`. -/
def filtration (Γ : S) (A : Type*) [AddCommGroup A] (D : ℝ) :
    AddSubgroup (OneVarNovikovSeries Γ A) where
  carrier := {f | ∀ d : Unit → Γ, (d () : ℝ) < D → f d = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg d hd := by rw [NovikovSeries.coeff_add, hf d hd, hg d hd, add_zero]
  neg_mem' hf d hd := by rw [NovikovSeries.coeff_neg, hf d hd, neg_zero]

section AddCommGroup

variable [AddCommGroup A]

lemma filtration_antitone : Antitone (filtration Γ A) :=
  fun _ _ h _ hf d hd => hf d (hd.trans_le h)

namespace OneVarNovikovSeries

/-- A series belongs to the filtration exactly when its direct coefficients
below the threshold vanish. -/
@[simp]
lemma mem_filtration (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    f ∈ filtration Γ A D ↔ ∀ d : Γ, (d : ℝ) < D → f.coefficient d = 0 :=
  ⟨fun hf d => hf (oneVarExponent d), fun hf d => hf (d ())⟩

/-- Membership in the filtration is a lower bound on the exponents in the support. -/
lemma mem_filtration_iff_forall_mem_support (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    f ∈ filtration Γ A D ↔ ∀ d ∈ f.support, D ≤ (d : ℝ) := by
  rw [mem_filtration]
  exact ⟨fun h d hd => le_of_not_gt fun hlt => hd (h d hlt),
    fun h d hd => not_ne_iff.mp fun hn => hd.not_ge (h d hn)⟩

/-- A monomial belongs to the filtration at its own degree. -/
lemma monomial_mem_filtration (a : A) (d : Γ) : monomial a d ∈ filtration Γ A d := by
  rw [mem_filtration]
  intro e he
  exact (coefficient_monomial a d e).trans (ite_eq_right (ne_of_lt (show e < d from he)))

/-- Series whose difference lies in a filtration have equal direct coefficients
below its threshold. -/
lemma coefficient_eq_of_sub_mem_filtration
    {f g : OneVarNovikovSeries Γ A} {D : ℝ}
    (h : f - g ∈ filtration Γ A D) {d : Γ} (hd : (d : ℝ) < D) :
    f.coefficient d = g.coefficient d :=
  sub_eq_zero.mp ((mem_filtration _ _).mp h d hd)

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

lemma mem_filtration_iff_le_minExponent (hf : f ≠ 0) {D : ℝ} :
    f ∈ filtration Γ A D ↔ D ≤ (f.minExponent : ℝ) :=
  ⟨fun h => (mem_filtration_iff_forall_mem_support _ _).mp h _ (minExponent_mem_support hf),
    fun h => filtration_antitone h f.mem_filtration_minExponent⟩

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

lemma exists_filtration (f : OneVarNovikovSeries Γ A) : ∃ D : ℝ, f ∈ filtration Γ A D := by
  obtain ⟨D, hD⟩ := f.isNovikovFinite_support.exists_weighted_lower_bound (fun _ => 1)
    (fun _ => zero_lt_one)
  refine ⟨D, fun d hd => not_ne_iff.mp fun h => hd.not_ge ?_⟩
  simpa using hD d h

lemma filtration_add {D₁ D₂ : ℝ} : (filtration Γ A D₁ : Set (OneVarNovikovSeries Γ A)) +
    (filtration Γ A D₂ : Set _) ⊆ (filtration Γ A (min D₁ D₂) : Set _) := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact (filtration _ _ _).add_mem (filtration_antitone (min_le_left _ _) hf)
    (filtration_antitone (min_le_right _ _) hg)

lemma filtration_smul {R : Type*} [SMulZeroClass R A] (a : R) {D : ℝ}
    {f : OneVarNovikovSeries Γ A} (hf : f ∈ filtration Γ A D) : a • f ∈ filtration Γ A D := by
  intro d hd
  rw [NovikovSeries.coeff_smul, hf d hd, smul_zero]

/-- `filtration` as a submodule over a ring acting on the coefficients. -/
def filtrationSubmodule (R : Type*) [Semiring R] [Module R A] (D : ℝ) :
    Submodule R (OneVarNovikovSeries Γ A) where
  carrier := filtration Γ A D
  add_mem' := (filtration Γ A D).add_mem
  zero_mem' := (filtration Γ A D).zero_mem
  smul_mem' a _ hf := filtration_smul a hf

end AddCommGroup

variable [AddSubmonoidClass S ℝ]

/-- Convolution via any biadditive coefficient map adds filtration depths. -/
lemma filtration_convolution {B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {D₁ D₂ : ℝ} {f : OneVarNovikovSeries Γ A} {g : OneVarNovikovSeries Γ B} (α : A →+ B →+ C)
    (hf : f ∈ filtration Γ A D₁) (hg : g ∈ filtration Γ B D₂) :
    NovikovSeries.convolution f g α ∈ filtration Γ C (D₁ + D₂) := by
  intro d hd
  by_contra hne
  obtain ⟨x, hx, y, hy, rfl⟩ := NovikovSeries.support_convolution_subset f g α hne
  have h₁ : D₁ ≤ (x () : ℝ) := le_of_not_gt fun h => hx (hf x h)
  have h₂ : D₂ ≤ (y () : ℝ) := le_of_not_gt fun h => hy (hg y h)
  exact hd.not_ge (add_le_add h₁ h₂)

variable [Ring A]

lemma filtration_mul {D₁ D₂ : ℝ} :
    (filtration Γ A D₁ : Set (OneVarNovikovSeries Γ A)) * (filtration Γ A D₂ : Set _) ⊆
      (filtration Γ A (D₁ + D₂) : Set _) := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  have h := filtration_convolution AddMonoidHom.mul hf hg
  exact h

lemma filtration_mul_mono {D₁ D₂ D : ℝ} (h : D₁ + D₂ ≥ D) {x y : OneVarNovikovSeries Γ A}
    (hx : x ∈ filtration Γ A D₁) (hy : y ∈ filtration Γ A D₂) :
    x * y ∈ filtration Γ A D :=
  filtration_antitone h (filtration_mul ⟨x, hx, y, hy, rfl⟩)

lemma mul_mem_filtration_zero {f g : OneVarNovikovSeries Γ A} (hf : f ∈ filtration Γ A 0)
    (hg : g ∈ filtration Γ A 0) : f * g ∈ filtration Γ A 0 :=
  filtration_mul_mono (add_zero _).ge hf hg

lemma one_mem_filtration_zero : (1 : OneVarNovikovSeries Γ A) ∈ filtration Γ A 0 :=
  OneVarNovikovSeries.monomial_mem_filtration 1 0

lemma pow_mem_filtration {f : OneVarNovikovSeries Γ A} {D : ℝ}
    (hf : f ∈ filtration Γ A D) (n : ℕ) : f ^ n ∈ filtration Γ A (n * D) := by
  induction n with
  | zero => simpa using (one_mem_filtration_zero (Γ := Γ) (A := A))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact filtration_mul_mono le_rfl ih hf

/-- At depth zero the constant coefficient is multiplicative. -/
lemma filtration_zero_mul_val {f g : OneVarNovikovSeries Γ A}
    (hf : f ∈ filtration Γ A 0) (hg : g ∈ filtration Γ A 0) : (f * g) 0 = f 0 * g 0 := by
  have h := OneVarNovikovSeries.coefficient_mul_of_le (a := 0) (b := 0) (f := f) (g := g)
    ((f.mem_filtration_iff_forall_mem_support 0).mp hf)
    ((g.mem_filtration_iff_forall_mem_support 0).mp hg)
  rw [zero_add] at h
  exact h

end Novikov
