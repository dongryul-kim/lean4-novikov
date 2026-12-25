module

import Novikov.Series.OneVar.Basic -- shake: keep (coefficients and support)
import Novikov.Series.Exact -- shake: keep (coefficientwise maps)
import Novikov.Series.OneVar -- shake: keep (filtration and topology)
import Novikov.Series.Field
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-!
# One-variable API smoke tests

Use scalar exponents throughout. No isocrystal or descent imports should be necessary.
-/

namespace Novikov

variable {S : Type*} [SetLike S ℝ] {Γ : S}
variable {A : Type*} [AddCommGroup A]

example (f g : OneVarNovikovSeries Γ A) (h : ∀ d, f.coefficient d = g.coefficient d) :
    f - g = 0 := by
  ext d
  simp [h]

example [TopologicalSpace A] (d : Γ) :
    Continuous (fun f : OneVarNovikovSeries Γ A => f.coefficient d) := by
  fun_prop

example {B : Type*} [AddCommGroup B] (g : A →+ B) (hg : Function.Injective g) :
    Topology.IsClosedEmbedding (Novikov.map (Γ := Γ) (ι := Unit) g) :=
  isClosedEmbedding_map g hg

example {B : Type*} [AddCommGroup B] (g : A →+ B) (f : OneVarNovikovSeries Γ A) (d : Γ) :
    OneVarNovikovSeries.coefficient (Novikov.map g f) d = g (f.coefficient d) := by
  simp

example (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    f ∈ filtration Γ A D ↔ ∀ d ∈ f.support, D ≤ (d : ℝ) :=
  f.mem_filtration_iff_forall_mem_support D

example (a : A) (d : Γ) :
    (OneVarNovikovSeries.monomial a d).coefficient d = a := by
  simp

example (f : OneVarNovikovSeries Γ A) (d : Γ) :
    d ∈ f.support ↔ f.coefficient d ≠ 0 := by
  simp

example (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    f ∈ filtration Γ A D ↔
      ∀ d : Γ, (d : ℝ) < D → f.coefficient d = 0 := by
  simp

example {f g : OneVarNovikovSeries Γ A} {D : ℝ}
    (h : f - g ∈ filtration Γ A D) {d : Γ} (hd : (d : ℝ) < D) :
    f.coefficient d = g.coefficient d :=
  OneVarNovikovSeries.coefficient_eq_of_sub_mem_filtration h hd

example : TopologicalSpace (OneVarNovikovSeries Γ A) := inferInstance
example : UniformSpace (OneVarNovikovSeries Γ A) := inferInstance
example : NonarchimedeanAddGroup (OneVarNovikovSeries Γ A) := inferInstance
example : IsTopologicalAddGroup (OneVarNovikovSeries Γ A) := inferInstance
example : ContinuousAdd (OneVarNovikovSeries Γ A) := inferInstance
example : CompleteSpace (OneVarNovikovSeries Γ A) := inferInstance
example : T2Space (OneVarNovikovSeries Γ A) := inferInstance

example (f : OneVarNovikovSeries Γ A) (hf : f.IsPositive) :
    ∃ ε : ℝ, 0 < ε ∧ f ∈ filtration Γ A ε :=
  OneVarNovikovSeries.isPositive_iff_exists_mem_filtration.mp hf

section Scalars

variable [ZeroMemClass S ℝ] {R : Type*} [Semiring R] [Module R A]

example (f : OneVarNovikovSeries Γ A) (hf : f ≠ 0) : IsLeast f.support f.minExponent :=
  f.isLeast_minExponent hf

example (f : OneVarNovikovSeries Γ A) {d : Γ} (hd : d ∈ f.support) : f.minExponent ≤ d :=
  f.minExponent_le hd

example (f : OneVarNovikovSeries Γ A) (hf : f ≠ 0) : f.minExponent ∈ f.support :=
  f.minExponent_mem_support hf

example (f : OneVarNovikovSeries Γ A) (hf : f ≠ 0) : f.leadingCoeff ≠ 0 :=
  f.leadingCoeff_ne_zero hf

example (f : OneVarNovikovSeries Γ A) : f.coefficient f.minExponent = 0 ↔ f = 0 := by
  simp

example (f : OneVarNovikovSeries Γ A) :
    OneVarNovikovSeries.constantCoeffLinearMap R f = f.constantCoeff := by
  simp

end Scalars

section Rings

variable {K : Type*} [CommRing K]

example [AddSubmonoidClass S ℝ] : NonarchimedeanRing (OneVarNovikovSeries Γ K) := inferInstance
example [AddSubmonoidClass S ℝ] : IsTopologicalRing (OneVarNovikovSeries Γ K) := inferInstance

example [AddSubmonoidClass S ℝ] (f : OneVarNovikovSeries Γ K) (hf : f.IsPositive) :
    Summable (fun n : ℕ => f ^ n) :=
  hf.summable_pow

example [AddSubmonoidClass S ℝ] (a : K) :
    OneVarNovikovSeries.constantCoeff
      (algebraMap K (OneVarNovikovSeries Γ K) a) = a := by
  simp

example [AddSubgroupClass S ℝ] (a : K) (d e : Γ) (f : OneVarNovikovSeries Γ K) :
    (OneVarNovikovSeries.monomial a d * f).coefficient e = a * f.coefficient (e - d) :=
  OneVarNovikovSeries.coefficient_monomial_mul a d f e

end Rings

noncomputable example [AddSubgroupClass S ℝ] {K : Type*} [Field K] :
    Field (OneVarNovikovSeries Γ K) := inferInstance

end Novikov
