module

public import Novikov.Series.Basic -- shake: keep (coefficient operations)
public import Novikov.Series.OneVar.Basic -- shake: keep (one-variable support)
public import Novikov.Series.OneVar.Filtration -- shake: keep (filtration)
public import Novikov.Series.OneVar
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Truncation of one-variable Novikov series

`truncLT D f` is a finite sum of monomials. These truncations converge to `f` as `D`
tends to infinity. In fact the sum of all the monomials of `f` converges unconditionally.
-/

@[expose] public section

open Filter Topology

namespace Novikov.OneVarNovikovSeries

variable {S : Type*} [SetLike S ℝ] {Γ : S} {A : Type*}

section Zero

variable [Zero A]

/-- Keep the coefficients at exponents strictly below `D`. -/
noncomputable def truncLT (D : ℝ) : ZeroHom (OneVarNovikovSeries Γ A)
    (OneVarNovikovSeries Γ A) where
  toFun f := ⟨fun d => if (d () : ℝ) < D then f d else 0,
    f.isNovikovSeries.subset fun d hd h => hd (by simp [h])⟩
  map_zero' := by
    refine NovikovSeries.ext fun d => ?_
    change (if (d () : ℝ) < D then (0 : A) else 0) = 0
    simp

@[simp]
lemma coefficient_truncLT (D : ℝ) (f : OneVarNovikovSeries Γ A) (d : Γ) :
    (truncLT D f).coefficient d = if (d : ℝ) < D then f.coefficient d else 0 := rfl

lemma support_truncLT (D : ℝ) (f : OneVarNovikovSeries Γ A) :
    (truncLT D f).support = {d ∈ f.support | (d : ℝ) < D} := by
  ext d
  simp [and_comm]

lemma finite_support_truncLT (D : ℝ) (f : OneVarNovikovSeries Γ A) :
    (truncLT D f).support.Finite := by
  rw [support_truncLT]
  exact f.finite_support_lt D

lemma truncLT_smul {R : Type*} [SMulZeroClass R A] (D : ℝ) (r : R)
    (f : OneVarNovikovSeries Γ A) : truncLT D (r • f) = r • truncLT D f := by
  ext d
  simp [smul_ite]

end Zero

lemma truncLT_add [AddZeroClass A] (D : ℝ) (f g : OneVarNovikovSeries Γ A) :
    truncLT D (f + g) = truncLT D f + truncLT D g := by
  ext d
  by_cases h : (d : ℝ) < D <;> simp [h]

section AddCommMonoid

variable [AddCommMonoid A]

lemma coefficient_sum_monomial (s : Finset Γ) (f : OneVarNovikovSeries Γ A) (d : Γ) :
    (∑ e ∈ s, monomial (f.coefficient e) e).coefficient d =
      if d ∈ s then f.coefficient d else 0 := by
  change (∑ e ∈ s, monomial (f.coefficient e) e) (oneVarExponent d) = _
  rw [NovikovSeries.coeff_sum]
  simp only [apply_oneVarExponent, coefficient_monomial, Finset.sum_ite_eq]

/-- Truncating a series gives a finite sum over its supported exponents below the cutoff. -/
lemma truncLT_eq_sum (D : ℝ) (f : OneVarNovikovSeries Γ A) :
    truncLT D f = ∑ d ∈ (f.finite_support_lt D).toFinset, monomial (f.coefficient d) d := by
  ext d
  rw [coefficient_sum_monomial, coefficient_truncLT]
  by_cases h : f.coefficient d = 0 <;> simp [h]

end AddCommMonoid

variable [AddCommGroup A]

lemma sub_truncLT_mem_filtration (D : ℝ) (f : OneVarNovikovSeries Γ A) :
    f - truncLT D f ∈ filtration Γ A D := by
  rw [mem_filtration]
  intro d hd
  simp [hd]

lemma tendsto_truncLT (f : OneVarNovikovSeries Γ A) :
    Tendsto (fun D => truncLT D f) atTop (𝓝 f) := by
  refine tendsto_iff.mpr fun D => (eventually_ge_atTop D).mono ?_
  exact fun _ h d hd => (coefficient_truncLT _ _ _).trans (ite_eq_left (hd.trans_le h))

/-- A series is the unconditional sum of its monomials. -/
lemma hasSum_monomial (f : OneVarNovikovSeries Γ A) :
    HasSum (fun d => monomial (f.coefficient d) d) f := by
  refine tendsto_iff.mpr fun D => (eventually_ge_atTop (f.finite_support_lt D).toFinset).mono ?_
  intro s hs d hd
  rw [coefficient_sum_monomial]
  by_cases h : f.coefficient d = 0
  · simp [h]
  · exact ite_eq_left (hs ((Set.Finite.mem_toFinset _).mpr ⟨h, hd⟩))

end Novikov.OneVarNovikovSeries
