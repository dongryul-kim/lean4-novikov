module

import Novikov.Series.Module -- shake: keep (action on constants)
public import Novikov.Series.Frobenius
public import Novikov.Series.Module.BaseChange

/-!
# Frobenius compatibility for Novikov module base change

This file proves that the canonical equivalence from scalar-extended modules to
module-valued real Novikov series intertwines Frobenius on the series factor
with coefficientwise Frobenius.

## Main results

* `novikovModuleBaseChangeEquiv_frobenius`: Frobenius compatibility for the
  Novikov-module base-change equivalence.
-/

public section

open TensorProduct

namespace Novikov

universe u v

variable {Λ : ℝ} [Fact (Λ > 0)]
variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]
  [Module.FinitePresentation A M]

/-- The Novikov-module base-change equivalence intertwines Frobenius on the
series factor with coefficientwise Frobenius on module-valued series. -/
lemma novikovModuleBaseChangeEquiv_frobenius
    (x : RealNovikovSeries A ⊗[A] M) :
    novikovModuleBaseChangeEquiv (A := A) (M := M) (ι := Unit)
        (⊤ : AddSubgroup ℝ)
        (TensorProduct.map
          (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x) =
      frobenius Λ
        (novikovModuleBaseChangeEquiv (A := A) (M := M) (ι := Unit)
          (⊤ : AddSubgroup ℝ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [novikovModuleBaseChangeEquiv_tmul, novikovModuleBaseChangeEquiv_tmul,
      NovikovSeries.smul_monomial_zero_eq_map, NovikovSeries.smul_monomial_zero_eq_map]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Novikov
