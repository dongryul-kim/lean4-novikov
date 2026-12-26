module

public import Novikov.Series.OneVar
import Novikov.Series.OneVar.Filtration -- shake: keep (positive depth and powers)
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Basic -- shake: keep (direct API dependency)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The field of one-variable Novikov series

The powers of a series with strictly positive support tend to zero, so their sum converges
by completeness and the nonarchimedean topology. Over a field we divide a nonzero series
by its leading monomial and apply this geometric series argument to construct its inverse.
-/

@[expose] public section

namespace Novikov.OneVarNovikovSeries

variable {S : Type*} [SetLike S ℝ] {Γ : S} {A : Type*}

section CommRing

variable [AddSubmonoidClass S ℝ] [CommRing A] {f : OneVarNovikovSeries Γ A}

lemma IsPositive.isTopologicallyNilpotent (hf : f.IsPositive) : IsTopologicallyNilpotent f := by
  obtain ⟨ε, hε, h⟩ := isPositive_iff_exists_mem_filtration.mp hf
  apply hasBasis_nhds_zero.tendsto_right_iff.mpr
  intro D _
  obtain ⟨N, hN⟩ := exists_nat_ge (D / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  exact filtration_antitone ((div_le_iff₀ hε).mp (hN.trans (Nat.cast_le.mpr hn)))
    (pow_mem_filtration h n)

/-- The geometric series of a positive series converges. -/
lemma IsPositive.summable_pow (hf : f.IsPositive) : Summable (fun n : ℕ => f ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact hf.isTopologicallyNilpotent

end CommRing

section Field

variable [AddSubgroupClass S ℝ] [Field A] {f : OneVarNovikovSeries Γ A}

/-- After dividing by the leading monomial, the series agrees with `1` at all
nonpositive exponents. -/
lemma isPositive_one_sub_monomial_mul (hf : f ≠ 0) :
    IsPositive (1 - monomial f.leadingCoeff⁻¹ (-f.minExponent) * f) := by
  intro d hd
  rw [coefficient_sub, coefficient_one, coefficient_monomial_mul, sub_neg_eq_add]
  rcases (show d ≤ 0 from hd).lt_or_eq with hlt | rfl
  · have h : d + f.minExponent < f.minExponent := add_lt_of_neg_left _ hlt
    rw [ite_eq_right hlt.ne, coefficient_eq_zero_of_lt_minExponent h, mul_zero, sub_zero]
  · simp [f.leadingCoeff_ne_zero hf]

/-- One-variable Novikov series over a field form a field. -/
noncomputable instance instField : Field (OneVarNovikovSeries Γ A) :=
  IsField.toField {
    exists_pair_ne := exists_pair_ne _
    mul_comm := mul_comm
    mul_inv_cancel := fun {f} hf => by
      let m := monomial f.leadingCoeff⁻¹ (-f.minExponent)
      refine ⟨m * ∑' n : ℕ, (1 - m * f) ^ n, ?_⟩
      rw [← mul_assoc, mul_comm f]
      simpa only [sub_sub_cancel] using
        (isPositive_one_sub_monomial_mul hf).summable_pow.one_sub_mul_tsum_pow
  }

end Field

end Novikov.OneVarNovikovSeries
