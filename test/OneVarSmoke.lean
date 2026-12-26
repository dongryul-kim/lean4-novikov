module

import Novikov.Series.OneVar.Basic -- shake: keep (coefficients and support)
import Novikov.Series.Map -- shake: keep (coefficientwise maps)
import Novikov.Series.OneVar -- shake: keep (filtration topology)
import Novikov.Series.OneVar.Filtration -- shake: keep (filtration)
import Novikov.Series.OneVar.Module -- shake: keep (continuous scalar action)
import Novikov.Series.Projective
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Novikov.Series.Convolution -- shake: keep (biadditive convolution)
import Novikov.Series.OneVar.Truncation -- shake: keep (truncation and summation)
import Novikov.Series.Finite -- shake: keep (one-variable sublevel sets)
import Novikov.Series.Field -- shake: keep (field structure)
import Novikov.Series.Frobenius -- shake: keep (one-variable Frobenius)
import Novikov.Series.Frobenius.Coordinate -- shake: keep (specialization to Unit)
import Novikov.Series.Module -- shake: keep (constant series)
import Novikov.Series.Module.BaseChange -- shake: keep (base-change equivalence)
import Novikov.Series.Module.Frobenius
import Novikov.Series.PowerSeries
import Mathlib.RingTheory.Ideal.Quotient.Defs -- shake: keep (positive ideal quotient)
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.LocalRing.Defs -- shake: keep (power series over a local ring)
import Mathlib.Topology.Algebra.MulAction -- shake: keep (joint continuity of scalar action)
import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-!
# One-variable API smoke tests

Use scalar exponents throughout. No isocrystal or descent imports should be necessary.
-/

namespace Novikov

variable {S : Type*} [SetLike S ℝ] {Γ : S}
variable {A : Type*} [AddCommGroup A]

example {R : Type*} [CommRing R] [Module R A] [Module.Finite R A] [Module.Projective R A]
    {Γ : AddSubgroup ℝ} :
    IsModuleTopology (OneVarNovikovSeries Γ R) (OneVarNovikovSeries Γ A) := inferInstance

example (f g : RealNovikovSeries A) (d : ℝ) :
    (f + g).coefficient d = f.coefficient d + g.coefficient d := by simp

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
example {R : Type*} [CommRing R] : IsLinearTopology R (OneVarNovikovSeries Γ R) := inferInstance

example (f : OneVarNovikovSeries Γ A) (hf : f.IsPositive) :
    ∃ ε : ℝ, 0 < ε ∧ f ∈ filtration Γ A ε :=
  OneVarNovikovSeries.isPositive_iff_exists_mem_filtration.mp hf

section Approximation

open Filter Topology OneVarNovikovSeries

example {T : Set (Unit → Γ)} : IsNovikovFinite T ↔
    ∀ D : ℝ, {d ∈ T | (d () : ℝ) ≤ D}.Finite :=
  isNovikovFinite_unit_iff_finite_le

example (f : OneVarNovikovSeries Γ A) (d : Γ) :
    (truncLT (d : ℝ) f).coefficient d = 0 := by simp

example (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    f - truncLT D f ∈ filtration Γ A D := f.sub_truncLT_mem_filtration D

example (f : OneVarNovikovSeries Γ A) : Tendsto (fun D => truncLT D f) atTop (𝓝 f) :=
  f.tendsto_truncLT

example (f : OneVarNovikovSeries Γ A) : ∑' d, monomial (f.coefficient d) d = f :=
  f.hasSum_monomial.tsum_eq

example {R : Type*} [Semiring R] [AddSubmonoidClass S ℝ] {I : Type*} [Finite I]
    {P : I → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] :
    Continuous (novikovPiEquiv (A := R) (ι := Unit) (P := P) Γ).symm :=
  (novikovPiContinuousLinearEquiv (A := R) (P := P) Γ).symm.continuous

end Approximation

section Scalars

variable [ZeroMemClass S ℝ] {R : Type*} [Semiring R] [Module R A]

example {a : A} (ha : a ≠ 0) (d : Γ) :
    (OneVarNovikovSeries.monomial a d).minExponent = d := by simp [ha]

example (a : A) (d : Γ) : (OneVarNovikovSeries.monomial a d).leadingCoeff = a := by simp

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

example (f : OneVarNovikovSeries Γ A) (hf : f ≠ 0) (D : ℝ) :
    f ∈ filtration Γ A D ↔ D ≤ (f.minExponent : ℝ) :=
  f.mem_filtration_iff_le_minExponent hf

end Scalars

section LeadingTerm

variable [AddSubmonoidClass S ℝ] {R : Type*} [Semiring R]

example (f g : OneVarNovikovSeries Γ R) :
    (f * g).coefficient (f.minExponent + g.minExponent) = f.leadingCoeff * g.leadingCoeff :=
  f.coefficient_mul_minExponent_add_minExponent g

example [NoZeroDivisors R] (f g : OneVarNovikovSeries Γ R) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).minExponent = f.minExponent + g.minExponent := by simp [hf, hg]

example [NoZeroDivisors R] (f g : OneVarNovikovSeries Γ R) :
    (f * g).leadingCoeff = f.leadingCoeff * g.leadingCoeff := by simp

example [NoZeroDivisors R] (f g : OneVarNovikovSeries Γ R) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coefficient (f * g).minExponent = f.leadingCoeff * g.leadingCoeff := by
  simp [hf, hg]

example [NoZeroDivisors R] : NoZeroDivisors (OneVarNovikovSeries Γ R) := inferInstance
example [IsCancelAdd R] : IsCancelAdd (OneVarNovikovSeries Γ R) := inferInstance
example [IsDomain R] [IsCancelAdd R] : IsDomain (OneVarNovikovSeries Γ R) := inferInstance
example : IsDomain (OneVarNovikovSeries Γ (OneVarNovikovSeries Γ ℕ)) := inferInstance

end LeadingTerm

example [AddSubgroupClass S ℝ] {R : Type*} [NonUnitalNonAssocSemiring R]
    (a : R) (d e : Γ) (f : OneVarNovikovSeries Γ R) :
    (f * OneVarNovikovSeries.monomial a d).coefficient e = f.coefficient (e - d) * a :=
  f.coefficient_mul_monomial a d e

example [AddSubmonoidClass S ℝ] {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (α : A →+ B →+ C) :
    Continuous (fun p : OneVarNovikovSeries Γ A × OneVarNovikovSeries Γ B =>
      p.1.convolution p.2 α) := by fun_prop

example [AddSubmonoidClass S ℝ] {R : Type*} [Ring R] [Module R A] :
    ContinuousSMul (OneVarNovikovSeries Γ R) (OneVarNovikovSeries Γ A) := inferInstance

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

section RealExponents

open Filter Topology

example {Λ : ℝ} [Fact (Λ > 1)] (s : RealNovikovSeries A) (hs : s.IsPositive) :
    Tendsto (fun k => (frobenius Λ)^[k] s) atTop (𝓝 0) :=
  frobenius_iterate_tendsto_zero s hs

example {Λ : ℝ} [Fact (Λ > 0)] (s : RealNovikovSeries A) :
    (frobenius Λ s).leadingCoeff = s.leadingCoeff := by simp

open OneVarNovikovSeries in
example {Λ : ℝ} [Fact (Λ > 0)] (D : ℝ) (s : RealNovikovSeries A) :
    frobenius Λ (truncLT D s) = truncLT (Λ * D) (frobenius Λ s) :=
  RealNovikovSeries.frobenius_truncLT D s

example {B : Type*} [Zero B] (Λ : ℝ) (f : RealNovikovSeries B) :
    frobeniusFun Λ f = coordinateFrobeniusFun (Λ := Λ) () f := rfl

example {B : Type*} [AddCommMonoid B] {Λ : ℝ} [Fact (Λ > 1)] (f : RealNovikovSeries B) :
    frobenius Λ f = f ↔ ∃ b : B, f = NovikovSeries.monomial b 0 :=
  frobenius_fixed_points f

example {T : Type*} [Semiring T] {Λ : ℝ} [Fact (Λ > 0)] (f : RealNovikovSeries T) :
    (frobeniusRingEquiv (Λ := Λ)).symm (frobeniusRingEquiv (Λ := Λ) f) = f :=
  RingEquiv.symm_apply_apply _ _

variable {R : Type*} [CommRing R]

noncomputable example {Λ : ℝ} [h : Fact (1 / Λ > 0)] :
    RealNovikovSeries R →+* RealNovikovSeries R :=
  letI : Fact (Λ > 0) := ⟨one_div_pos.mp h.out⟩
  frobeniusRingHomInv (Λ := Λ)

variable {Λ : ℝ} [Fact (Λ > 0)]

example : IsTopologicalRing (RealNovikovSeries R) := inferInstance

example (f : RealNovikovSeries R) :
    frobeniusRingEquiv (Λ := Λ) f = frobeniusRingHom (Λ := Λ) f := by simp

example : RealNovikovPowerSeries.positiveIdeal (A := R) =
    RingHom.ker RealNovikovPowerSeries.constantCoeff := rfl

example : IsLocalHom (RealNovikovPowerSeries.constantCoeff (A := R)) := inferInstance

example [IsLocalRing R] : IsLocalRing (RealNovikovPowerSeries R) := inferInstance

example (x : RealNovikovPowerSeries R) :
    IsUnit x ↔ IsUnit (RealNovikovPowerSeries.constantCoeff x) :=
  RealNovikovPowerSeries.isUnit_iff_constantCoeff

open RealNovikovPowerSeries in
example (x : RealNovikovPowerSeries R) :
    quotientPositiveIdealEquiv (Ideal.Quotient.mk (positiveIdeal (A := R)) x) =
      constantCoeff x := by simp

example (f : RealNovikovSeries R) (d : ℝ) : R := f.coefficient d

example (f : RealNovikovSeries R) :
    OneVarNovikovSeries.constantCoeff (frobeniusRingHom (Λ := Λ) (A := R) f) =
      OneVarNovikovSeries.constantCoeff f := by simp

open TensorProduct

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]

example : IsBaseChange (RealNovikovSeries R)
    (toNovikovSeriesLinear (⊤ : AddSubgroup ℝ) (ι := Unit) (A := R) (M := M)) :=
  isBaseChange_toNovikovSeriesLinear _

example (x : RealNovikovSeries R ⊗[R] M) :
    novikovModuleBaseChangeEquiv (A := R) (M := M) (ι := Unit)
        (⊤ : AddSubgroup ℝ)
        (TensorProduct.map
          (frobeniusAlgHom (Λ := Λ) (A := R)).toLinearMap LinearMap.id x) =
      frobenius Λ
        (novikovModuleBaseChangeEquiv (A := R) (M := M) (ι := Unit)
          (⊤ : AddSubgroup ℝ) x) :=
  novikovModuleBaseChangeEquiv_frobenius x

end RealExponents

end Novikov
