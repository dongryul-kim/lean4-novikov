import Novikov.Series.Frobenius
import Novikov.Series.Module

/-!
# Frobenius compatibility for Novikov module base change

This file proves that the canonical equivalence from scalar-extended modules to
module-valued real Novikov series intertwines Frobenius on the series factor
with coefficientwise Frobenius.

## Main results

* `novikovModule_base_change_equiv_frobenius`: Frobenius compatibility for the
  Novikov-module base-change equivalence.
-/

open TensorProduct

namespace Novikov

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]
  [Module.FinitePresentation A M]

/-- The Novikov-module base-change equivalence intertwines Frobenius on the
series factor with coefficientwise Frobenius on module-valued series. -/
lemma novikovModule_base_change_equiv_frobenius
    (x : RealNovikovSeries A ⊗[A] M) :
    novikovModule_base_change_equiv (A := A) (M := M) (ι := Unit)
        (⊤ : AddSubgroup ℝ)
        (TensorProduct.map
          (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x) =
      frobenius Λ
        (novikovModule_base_change_equiv (A := A) (M := M) (ι := Unit)
          (⊤ : AddSubgroup ℝ) x) := by
  let e := novikovModule_base_change_equiv
    (A := A) (M := M) (ι := Unit) (⊤ : AddSubgroup ℝ)
  let F := TensorProduct.map
    (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap
      (LinearMap.id (R := A) (M := M))
  change e (F x) = frobenius Λ (e x)
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [F.map_zero, e.map_zero, map_zero]
  | tmul r m =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change novikovSeriesMul (frobenius Λ r) (novikovMonomial m 0)
        (Novikov.smulAddHom (A := A) (M := M)) =
      frobenius Λ (novikovSeriesMul r (novikovMonomial m 0)
        (Novikov.smulAddHom (A := A) (M := M)))
    rw [frobenius_mul_bil, frobenius_monomial]
    congr 2
    ext
    simp
  | add x y hx hy =>
    rw [F.map_add, e.map_add, e.map_add, (frobenius Λ).map_add, hx, hy]

end Novikov
