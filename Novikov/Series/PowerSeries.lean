module

public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Ring -- shake: keep (series ring and coefficients)
public import Novikov.Series.Field
public import Novikov.Series.Frobenius
public import Novikov.Series.Module
public import Novikov.Series.OneVar -- shake: keep (filtration topology)
public import Novikov.Series.OneVar.Filtration -- shake: keep (filtration depths)
public import Novikov.Series.OneVar.Basic -- shake: keep (positive series)
public import Mathlib.Algebra.Group.Units.Hom -- shake: keep (local homomorphisms)
import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs -- shake: keep (ideal quotients)
import Mathlib.RingTheory.Ideal.Quotient.Operations -- shake: keep (quotient equivalence)
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.Defs -- shake: keep (local rings)
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Real Novikov power series

This file defines the filtration-zero subring `RealNovikovPowerSeries`, monomial
shifts of its submodules, and the constant coefficient ring homomorphism. Its
kernel is the ideal of series supported in strictly positive degrees. This ideal
lies in the Jacobson radical by the geometric-series inverse. Constant-coefficient
evaluation therefore detects units, and the power series ring is local when `A` is.
-/

@[expose] public section

open Finset Topology

namespace Novikov

variable {A : Type*} [CommRing A]

/-- The subring of real Novikov series supported in nonnegative degrees. -/
def RealNovikovPowerSeries (A : Type*) [CommRing A] : Subring (RealNovikovSeries A) where
  carrier := filtration (⊤ : AddSubgroup ℝ) A 0
  zero_mem' := (filtration (⊤ : AddSubgroup ℝ) A 0).zero_mem
  one_mem' := one_mem_filtration_zero
  add_mem' := (filtration (⊤ : AddSubgroup ℝ) A 0).add_mem
  neg_mem' := (filtration (⊤ : AddSubgroup ℝ) A 0).neg_mem
  mul_mem' := mul_mem_filtration_zero

@[simp]
lemma mem_realNovikovPowerSeries {f : RealNovikovSeries A} :
    f ∈ RealNovikovPowerSeries A ↔
      f ∈ filtration (⊤ : AddSubgroup ℝ) A 0 :=
  Iff.rfl

/-- The scalar monomial `t^d` in the real Novikov ring. -/
noncomputable def realNovikovMonomial (A : Type*) [CommRing A] (d : ℝ) :
    RealNovikovSeries A :=
  NovikovSeries.monomial 1 (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩)

@[simp]
lemma realNovikovMonomial_zero : realNovikovMonomial A 0 = 1 := by
  rfl

lemma realNovikovMonomial_mul (d e : ℝ) :
    realNovikovMonomial A d * realNovikovMonomial A e =
      realNovikovMonomial A (d + e) := by
  unfold realNovikovMonomial
  rw [NovikovSeries.monomial_mul_monomial, one_mul]
  rfl

@[simp]
lemma realNovikovMonomial_neg_mul (d : ℝ) :
    realNovikovMonomial A (-d) * realNovikovMonomial A d = 1 := by
  rw [realNovikovMonomial_mul, neg_add_cancel, realNovikovMonomial_zero]

@[simp]
lemma realNovikovMonomial_mul_neg (d : ℝ) :
    realNovikovMonomial A d * realNovikovMonomial A (-d) = 1 := by
  rw [realNovikovMonomial_mul, add_neg_cancel, realNovikovMonomial_zero]

lemma frobenius_realNovikovMonomial {Λ : ℝ} [Fact (Λ > 0)] (d : ℝ) :
    frobenius Λ (realNovikovMonomial A d) =
      realNovikovMonomial A (Λ * d) := by
  rw [realNovikovMonomial, frobenius_monomial]
  congr 1
  funext i
  apply Subtype.ext
  simp [mul_comm]

lemma realNovikovMonomial_mem_filtration (d : ℝ) :
    realNovikovMonomial A d ∈ filtration (⊤ : AddSubgroup ℝ) A d :=
  OneVarNovikovSeries.monomial_mem_filtration 1 ⟨d, AddSubgroup.mem_top _⟩

namespace RealNovikovPowerSeries

/-- A nonnegative monomial, regarded as a real Novikov power series. -/
noncomputable def monomial (d : ℝ) (hd : 0 ≤ d) : RealNovikovPowerSeries A :=
  ⟨realNovikovMonomial A d, filtration_antitone hd (realNovikovMonomial_mem_filtration d)⟩

@[simp]
lemma coe_monomial (d : ℝ) (hd : 0 ≤ d) :
    ((monomial (A := A) d hd : RealNovikovPowerSeries A) : RealNovikovSeries A) =
      realNovikovMonomial A d :=
  rfl

end RealNovikovPowerSeries

section ModuleShift

variable {M : Type*} [AddCommGroup M] [Module A M]

/-- Multiplication by `t^d` shifts filtration depth by `d`. -/
lemma realNovikovMonomial_smul_mem_filtration (x : RealNovikovSeries M)
    (d D : ℝ) (hx : x ∈ filtration (⊤ : AddSubgroup ℝ) M D) :
    realNovikovMonomial A d • x ∈
      filtration (⊤ : AddSubgroup ℝ) M (d + D) :=
  filtration_convolution (smulAddHom A M)
    (realNovikovMonomial_mem_filtration d) hx

/-- A module-valued series lies in filtration `d` iff it is `t^d` times a
series in filtration zero. -/
lemma mem_filtration_iff_exists_realNovikovMonomial_smul
    (x : RealNovikovSeries M) (d : ℝ) :
    x ∈ filtration (⊤ : AddSubgroup ℝ) M d ↔
      ∃ y : RealNovikovSeries M,
        y ∈ filtration (⊤ : AddSubgroup ℝ) M 0 ∧
          x = realNovikovMonomial A d • y := by
  constructor
  · intro hx
    refine ⟨realNovikovMonomial A (-d) • x, ?_, ?_⟩
    · simpa using realNovikovMonomial_smul_mem_filtration
        (A := A) x (-d) d hx
    · rw [smul_smul, realNovikovMonomial_mul_neg, one_smul]
  · rintro ⟨y, hy, rfl⟩
    simpa using realNovikovMonomial_smul_mem_filtration
      (A := A) y d 0 hy

variable {N : Type*} [AddCommGroup N] [Module (RealNovikovSeries A) N]

open scoped Pointwise

/-- The shift `t^d L` of a power-series submodule inside a Novikov-series
module. -/
noncomputable def _root_.Submodule.realNovikovShift
    (L : Submodule (RealNovikovPowerSeries A) N) (d : ℝ) :
    Submodule (RealNovikovPowerSeries A) N :=
  realNovikovMonomial A d • L

lemma _root_.Submodule.mem_realNovikovShift
    {L : Submodule (RealNovikovPowerSeries A) N} {d : ℝ} {x : N} :
    x ∈ L.realNovikovShift d ↔
      ∃ y : N, y ∈ L ∧ realNovikovMonomial A d • y = x :=
  Submodule.mem_smul_pointwise_iff_exists x (realNovikovMonomial A d) L

@[simp]
lemma _root_.Submodule.realNovikovShift_zero
    (L : Submodule (RealNovikovPowerSeries A) N) :
    L.realNovikovShift 0 = L := by
  rw [Submodule.realNovikovShift, realNovikovMonomial_zero, one_smul]

lemma _root_.Submodule.realNovikovShift_add
    (L : Submodule (RealNovikovPowerSeries A) N) (d e : ℝ) :
    (L.realNovikovShift d).realNovikovShift e =
      L.realNovikovShift (d + e) := by
  unfold Submodule.realNovikovShift
  rw [← mul_smul, realNovikovMonomial_mul, add_comm e d]

lemma _root_.Submodule.realNovikovShift_le
    (L : Submodule (RealNovikovPowerSeries A) N) {d : ℝ} (hd : 0 ≤ d) :
    L.realNovikovShift d ≤ L :=
  Submodule.smul_le_self_of_tower (RealNovikovPowerSeries.monomial (A := A) d hd) L

lemma _root_.Submodule.realNovikovShift_mono
    (L : Submodule (RealNovikovPowerSeries A) N) {d e : ℝ} (hde : d ≤ e) :
    L.realNovikovShift e ≤ L.realNovikovShift d := by
  have h := (L.realNovikovShift d).realNovikovShift_le (sub_nonneg.mpr hde)
  rwa [Submodule.realNovikovShift_add, add_sub_cancel] at h

lemma _root_.Submodule.mem_realNovikovShift_iff
    (L : Submodule (RealNovikovPowerSeries A) N) (d : ℝ) (x : N) :
    x ∈ L.realNovikovShift d ↔ realNovikovMonomial A (-d) • x ∈ L := by
  rw [Submodule.mem_realNovikovShift]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [smul_smul] using hy
  · intro hx
    exact ⟨_, hx, by simp [smul_smul]⟩

end ModuleShift

/-- The geometric inverse of a positive series is supported in nonnegative
degrees. -/
lemma OneVarNovikovSeries.IsPositive.tsum_pow_mem_realNovikovPowerSeries
    {g : RealNovikovSeries A} (hg : OneVarNovikovSeries.IsPositive g) :
    (∑' n : ℕ, g ^ n) ∈ RealNovikovPowerSeries A := by
  have hclosed : IsClosed (RealNovikovPowerSeries A : Set (RealNovikovSeries A)) :=
    (filtration (⊤ : AddSubgroup ℝ) A 0).isClosed_of_isOpen (isOpen_filtration 0)
  apply hclosed.mem_of_tendsto hg.summable_pow.hasSum
  exact Filter.Eventually.of_forall fun _ => Subring.sum_mem _ fun i _ =>
    (RealNovikovPowerSeries A).pow_mem (OneVarNovikovSeries.isPositive_iff.mp hg).1 i

namespace RealNovikovPowerSeries

/-- Evaluation at exponent zero is multiplicative on real Novikov power series. -/
noncomputable def constantCoeff : RealNovikovPowerSeries A →+* A where
  toFun x := (x : RealNovikovSeries A) 0
  map_zero' := rfl
  map_one' := by
    change (1 : RealNovikovSeries A) 0 = 1
    simp
  map_add' _ _ := rfl
  map_mul' x y := filtration_zero_mul_val x.property y.property

@[simp]
lemma constantCoeff_apply (x : RealNovikovPowerSeries A) :
    constantCoeff x = (x : RealNovikovSeries A) 0 := rfl

lemma constantCoeff_surjective : Function.Surjective (constantCoeff (A := A)) := by
  intro a
  refine ⟨⟨algebraMap A (RealNovikovSeries A) a, ?_⟩, ?_⟩
  · exact OneVarNovikovSeries.monomial_mem_filtration a (0 : (⊤ : AddSubgroup ℝ))
  · exact OneVarNovikovSeries.constantCoeff_algebraMap (Γ := (⊤ : AddSubgroup ℝ)) a

/-- The ideal of real Novikov power series supported in strictly positive degrees. -/
noncomputable def positiveIdeal : Ideal (RealNovikovPowerSeries A) :=
  RingHom.ker constantCoeff

lemma mem_positiveIdeal_iff_isPositive {x : RealNovikovPowerSeries A} :
    x ∈ positiveIdeal (A := A) ↔ OneVarNovikovSeries.IsPositive (x : RealNovikovSeries A) := by
  rw [positiveIdeal, RingHom.mem_ker, OneVarNovikovSeries.isPositive_iff]
  exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩

@[simp]
lemma mem_positiveIdeal {x : RealNovikovPowerSeries A} :
    x ∈ positiveIdeal (A := A) ↔
      ∃ ε : ℝ, 0 < ε ∧
        (x : RealNovikovSeries A) ∈ filtration (⊤ : AddSubgroup ℝ) A ε :=
  mem_positiveIdeal_iff_isPositive.trans OneVarNovikovSeries.isPositive_iff_exists_mem_filtration

/-- Frobenius minus the identity has strictly positive support on real Novikov
power series. -/
lemma frobenius_sub_self_isPositive {Λ : ℝ} [Fact (Λ > 0)]
    (x : RealNovikovPowerSeries A) :
    OneVarNovikovSeries.IsPositive (frobenius Λ (x : RealNovikovSeries A) -
      (x : RealNovikovSeries A)) := by
  have hF : frobenius Λ (x : RealNovikovSeries A) ∈
      filtration (⊤ : AddSubgroup ℝ) A 0 := by
    have h := frobenius_filtration (Λ := Λ)
      (x : RealNovikovSeries A) 0 x.property
    simpa using h
  refine OneVarNovikovSeries.isPositive_iff.mpr ⟨(filtration _ _ _).sub_mem hF x.property, ?_⟩
  change (frobenius Λ (x : RealNovikovSeries A)) 0 - (x : RealNovikovSeries A) 0 = 0
  rw [frobenius_apply_zero, sub_self]

lemma monomial_mem_positiveIdeal (d : ℝ) (hd : 0 < d) :
    monomial (A := A) d hd.le ∈ positiveIdeal (A := A) :=
  mem_positiveIdeal.mpr ⟨d, hd, realNovikovMonomial_mem_filtration d⟩

lemma positiveIdeal_factorization {x : RealNovikovPowerSeries A}
    (hx : x ∈ positiveIdeal (A := A)) :
    ∃ d : ℝ, 0 < d ∧ ∃ y : RealNovikovPowerSeries A,
      (x : RealNovikovSeries A) =
        realNovikovMonomial A d * (y : RealNovikovSeries A) := by
  obtain ⟨d, hd, hx⟩ := mem_positiveIdeal.mp hx
  obtain ⟨y, hy, hxy⟩ :=
    (mem_filtration_iff_exists_realNovikovMonomial_smul
      (A := A) (M := A) (x : RealNovikovSeries A) d).mp hx
  refine ⟨d, hd, ⟨y, hy⟩, ?_⟩
  calc
    (x : RealNovikovSeries A) = realNovikovMonomial A d • y := hxy
    _ = realNovikovMonomial A d * y := by
      ext e
      rfl

/-- The strictly positive ideal lies in the Jacobson radical. -/
theorem positiveIdeal_le_jacobson :
    positiveIdeal (A := A) ≤
      (⊥ : Ideal (RealNovikovPowerSeries A)).jacobson := by
  intro x hx
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  intro y
  let z : RealNovikovSeries A := (x : RealNovikovSeries A) * y
  have hxy : -(x * y) ∈ positiveIdeal (A := A) :=
    (positiveIdeal (A := A)).neg_mem (Ideal.mul_mem_right y _ hx)
  have hneg : OneVarNovikovSeries.IsPositive (-z) := mem_positiveIdeal_iff_isPositive.mp hxy
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hneg.tsum_pow_mem_realNovikovPowerSeries⟩, ?_⟩
  apply Subtype.ext
  change (z + 1) * (∑' n : ℕ, (-z) ^ n) = 1
  rw [add_comm z, ← sub_neg_eq_add]
  exact hneg.summable_pow.one_sub_mul_tsum_pow

instance : IsLocalHom (constantCoeff (A := A)) := by
  rw [RingHom.isLocalHom_iff_ker_le_jacobson constantCoeff_surjective, ← Ideal.jacobson_bot]
  exact positiveIdeal_le_jacobson

lemma isUnit_iff_constantCoeff {x : RealNovikovPowerSeries A} :
    IsUnit x ↔ IsUnit (constantCoeff x) :=
  (isUnit_map_iff constantCoeff x).symm

/-- Constant-coefficient evaluation identifies the quotient by the strictly positive ideal with
the coefficient ring `A`. -/
noncomputable def quotientPositiveIdealEquiv :
    (RealNovikovPowerSeries A ⧸ positiveIdeal (A := A)) ≃+* A :=
  RingHom.quotientKerEquivOfSurjective constantCoeff_surjective

@[simp]
lemma quotientPositiveIdealEquiv_apply_mk (x : RealNovikovPowerSeries A) :
    quotientPositiveIdealEquiv (Ideal.Quotient.mk _ x) = constantCoeff x :=
  RingHom.quotientKerEquivOfSurjective_apply_mk constantCoeff_surjective x

instance [IsLocalRing A] : IsLocalRing (RealNovikovPowerSeries A) :=
  (constantCoeff (A := A)).domain_isLocalRing

end RealNovikovPowerSeries

section PositiveShift

variable {N : Type*} [AddCommGroup N] [Module (RealNovikovSeries A) N]

lemma _root_.Submodule.realNovikovShift_le_positiveIdeal_smul
    (L : Submodule (RealNovikovPowerSeries A) N) {d : ℝ} (hd : 0 < d) :
    L.realNovikovShift d ≤ RealNovikovPowerSeries.positiveIdeal (A := A) • L := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_realNovikovShift.mp hx
  exact Submodule.smul_mem_smul
    (RealNovikovPowerSeries.monomial_mem_positiveIdeal (A := A) d hd) hy

/-- An element is in the positive-ideal multiple of a power-series submodule
iff it belongs to some strictly positive shift of that submodule. -/
lemma _root_.Submodule.mem_positiveIdeal_smul_iff_exists_realNovikovShift
    (L : Submodule (RealNovikovPowerSeries A) N) (x : N) :
    x ∈ RealNovikovPowerSeries.positiveIdeal (A := A) • L ↔
      ∃ d : ℝ, 0 < d ∧ x ∈ L.realNovikovShift d := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro p hp y hy
      obtain ⟨d, hd, z, hz⟩ :=
        RealNovikovPowerSeries.positiveIdeal_factorization hp
      refine ⟨d, hd, ?_⟩
      rw [Submodule.mem_realNovikovShift]
      refine ⟨z • y, L.smul_mem z hy, ?_⟩
      change realNovikovMonomial A d • ((z : RealNovikovSeries A) • y) =
        (p : RealNovikovSeries A) • y
      rw [smul_smul, hz.symm]
    · intro x y hx hy
      obtain ⟨d, hd, hxd⟩ := hx
      obtain ⟨e, he, hye⟩ := hy
      refine ⟨min d e, lt_min hd he, ?_⟩
      apply (L.realNovikovShift (min d e)).add_mem
      · exact L.realNovikovShift_mono (min_le_left d e) hxd
      · exact L.realNovikovShift_mono (min_le_right d e) hye
  · rintro ⟨d, hd, hx⟩
    exact L.realNovikovShift_le_positiveIdeal_smul hd hx

end PositiveShift

end Novikov
