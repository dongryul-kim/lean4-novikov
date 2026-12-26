module

import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
import Novikov.Series.Convolution -- shake: keep (convolution coefficient)
public import Novikov.Series.Ring
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Square-zero kernels for Novikov series

Coefficientwise extension of Novikov series preserves the square-zero property
of the kernel ideal.

## Main declaration

* `mapRingHom_ker_sq`: a coefficient map with square-zero kernel induces a
  Novikov-series ring map with square-zero kernel.
-/

public section

namespace Novikov

variable {ι A B : Type*} [Fintype ι] [CommRing A] [CommRing B]
variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}

/-- A coefficient ring map with square-zero kernel induces a Novikov series
ring map with square-zero kernel. -/
theorem mapRingHom_ker_sq (q : A →+* B)
    (hq_sq : RingHom.ker q ^ 2 = ⊥) :
    RingHom.ker (mapRingHom (Γ := Γ) (ι := ι) q) ^ 2 = ⊥ := by
  apply bot_unique
  rw [pow_two, Ideal.mul_le]
  intro x hx y hy
  change x * y = 0
  ext d
  rw [NovikovSeries.coeff_mul]
  unfold NovikovSeries.convolutionCoeff
  apply Finset.sum_eq_zero
  intro p _
  have hx_coeff : x p.1 ∈ RingHom.ker q := by
    change q (x p.1) = 0
    have h := congrArg (fun z : NovikovSeries Γ ι B => z p.1) hx
    simpa only [mapRingHom_apply, NovikovSeries.coeff_zero] using h
  have hy_coeff : y p.2 ∈ RingHom.ker q := by
    change q (y p.2) = 0
    have h := congrArg (fun z : NovikovSeries Γ ι B => z p.2) hy
    simpa only [mapRingHom_apply, NovikovSeries.coeff_zero] using h
  have hK : RingHom.ker q * RingHom.ker q = ⊥ := by
    simpa only [pow_two] using hq_sq
  have hprod : x p.1 * y p.2 ∈ RingHom.ker q * RingHom.ker q :=
    Ideal.mul_mem_mul hx_coeff hy_coeff
  rw [hK] at hprod
  simpa using hprod

end Novikov
