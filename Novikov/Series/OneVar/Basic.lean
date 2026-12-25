module

public import Novikov.Series.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.Exact -- shake: keep (direct API dependency)
public import Novikov.Series.Ring
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic

/-!
# One-variable Novikov series

`OneVarNovikovSeries` and `RealNovikovSeries` specialize Novikov series to one
variable. This file provides coefficients, support, and monomials indexed by
individual exponents rather than exponent vectors on `Unit`.
-/

@[expose] public section

namespace Novikov

variable {A : Type*}
variable {S : Type*} [SetLike S ℝ] {Γ : S}

/-- Novikov series in one variable. -/
abbrev OneVarNovikovSeries (Γ : S) (A : Type*) [AddCommGroup A] :=
  NovikovSeries Γ Unit A

/-- The special case `Γ = ⊤ : AddSubgroup ℝ`, i.e. real-exponent Novikov series. -/
abbrev RealNovikovSeries (A : Type*) [AddCommGroup A] : Type _ :=
  OneVarNovikovSeries (⊤ : AddSubgroup ℝ) A

/-- Regard a one-variable exponent as an exponent vector on `Unit`. -/
def oneVarExponent {G : Type*} (d : G) : Unit → G := fun _ => d

@[simp]
lemma oneVarExponent_apply {G : Type*} (d : G) (u : Unit) :
    oneVarExponent d u = d := rfl

lemma oneVarExponent_injective {G : Type*} :
    Function.Injective (oneVarExponent : G → Unit → G) := by
  intro d e h
  exact congrFun h ()

section OneVarHelpers

variable [AddCommGroup A]

/-- The coefficient of a one-variable Novikov series at an exponent. -/
def oneVarCoefficient (x : OneVarNovikovSeries Γ A) (d : Γ) : A :=
  x.val (oneVarExponent d)

@[simp]
lemma oneVarCoefficient_apply (x : OneVarNovikovSeries Γ A) (d : Γ) :
    oneVarCoefficient x d = x.val (fun _ => d) := rfl

/-- A one-variable monomial indexed directly by its exponent. -/
noncomputable def oneVarMonomial (a : A) (d : Γ) : OneVarNovikovSeries Γ A :=
  novikovMonomial a (oneVarExponent d)

@[simp]
lemma oneVarMonomial_apply (a : A) (d e : Γ) :
    (oneVarMonomial a d).val (fun _ => e) = if e = d then a else 0 := by
  simp only [oneVarMonomial, novikovMonomial]
  change (if oneVarExponent e = oneVarExponent d then a else 0) = _
  rw [if_congr (oneVarExponent_injective.eq_iff) rfl rfl]

namespace OneVarNovikovSeries

/-- The coefficient of a one-variable Novikov series at a direct exponent. -/
def coefficient (f : OneVarNovikovSeries Γ A) (d : Γ) : A :=
  f (oneVarExponent d)

/-- Evaluation at a one-variable exponent normalizes to direct coefficient
notation. -/
@[simp]
lemma apply_oneVarExponent (f : OneVarNovikovSeries Γ A) (d : Γ) :
    f (oneVarExponent d) = f.coefficient d :=
  rfl

/-- Applying an additive map to a series acts on its coefficients. -/
@[simp]
lemma coefficient_map {B : Type*} [AddCommGroup B] (g : A →+ B)
    (f : OneVarNovikovSeries Γ A) (d : Γ) :
    coefficient (Novikov.map g f) d = g (f.coefficient d) :=
  map_apply g f (oneVarExponent d)

/-- The direct set of exponents with nonzero coefficient. -/
def support (f : OneVarNovikovSeries Γ A) : Set Γ :=
  {d | f.coefficient d ≠ 0}

@[simp]
lemma mem_support (f : OneVarNovikovSeries Γ A) (d : Γ) :
    d ∈ f.support ↔ f.coefficient d ≠ 0 :=
  Iff.rfl

/-- Direct one-variable support is the preimage of vector-valued support. -/
lemma support_eq_preimage (f : OneVarNovikovSeries Γ A) :
    f.support = oneVarExponent ⁻¹' NovikovSeries.support f :=
  rfl

/-- Membership bridge between vector-valued and direct one-variable support.
Both membership expressions simplify independently to coefficient
nonvanishing. -/
lemma oneVarExponent_mem_support (f : OneVarNovikovSeries Γ A) (d : Γ) :
    oneVarExponent d ∈ NovikovSeries.support f ↔ d ∈ f.support :=
  Iff.rfl

/-- Compatibility between the legacy flat coefficient name and the canonical
namespaced coefficient. -/
lemma oneVarCoefficient_eq_coefficient (f : OneVarNovikovSeries Γ A) (d : Γ) :
    oneVarCoefficient f d = coefficient f d :=
  rfl

/-- The coefficient of a one-variable monomial at a direct exponent. -/
@[simp]
lemma coefficient_oneVarMonomial (a : A) (d e : Γ) :
    coefficient (oneVarMonomial a d) e = if e = d then a else 0 :=
  oneVarMonomial_apply a d e

/-- Direct coefficient evaluation as a linear map. -/
def coefficientLinearMap (R : Type*) [Semiring R] [Module R A] (d : Γ) :
    OneVarNovikovSeries Γ A →ₗ[R] A :=
  NovikovSeries.coefficientLinearMap R (oneVarExponent d)

@[simp]
lemma coefficientLinearMap_apply (R : Type*) [Semiring R] [Module R A]
    (d : Γ) (f : OneVarNovikovSeries Γ A) :
    coefficientLinearMap R d f = coefficient f d :=
  rfl

variable [AddSubmonoidClass S ℝ]

/-- The coefficient of a one-variable Novikov series at exponent zero. -/
def constantCoeff (f : OneVarNovikovSeries Γ A) : A :=
  coefficient f 0

/-- Coefficient-at-zero evaluation as a linear map. -/
def constantCoeffLinearMap (R : Type*) [Semiring R] [Module R A] :
    OneVarNovikovSeries Γ A →ₗ[R] A :=
  coefficientLinearMap R 0

@[simp]
lemma constantCoeffLinearMap_apply (R : Type*) [Semiring R] [Module R A]
    (f : OneVarNovikovSeries Γ A) :
    constantCoeffLinearMap R f = constantCoeff f :=
  rfl

end OneVarNovikovSeries

namespace RealNovikovSeries

/-- The coefficient of a real-exponent Novikov series at a real exponent. -/
def coefficient (f : RealNovikovSeries A) (d : ℝ) : A :=
  OneVarNovikovSeries.coefficient f ⟨d, AddSubgroup.mem_top d⟩

end RealNovikovSeries

end OneVarHelpers

section OneVarRingHelpers
variable [AddSubmonoidClass S ℝ] [CommRing A]

namespace OneVarNovikovSeries

/-- The constant coefficient of a constant series is its defining coefficient. -/
@[simp]
lemma constantCoeff_algebraMap (a : A) :
    constantCoeff (algebraMap A (OneVarNovikovSeries Γ A) a) = a := by
  change (algebraMapNovikov (Γ := Γ) (ι := Unit) a :
    OneVarNovikovSeries Γ A) (oneVarExponent 0) = a
  rw [algebraMapNovikov_apply]
  simp only [show oneVarExponent (0 : Γ) = (0 : Unit → Γ) from rfl, ite_eq_left]

/-- Constant-coefficient evaluation splits the constant-series embedding. -/
lemma constantCoeffLinearMap_comp_algebraMap :
    (constantCoeffLinearMap A).comp
      (Algebra.linearMap A (OneVarNovikovSeries Γ A)) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  change constantCoeff (algebraMap A (OneVarNovikovSeries Γ A) a) = a
  exact constantCoeff_algebraMap a

end OneVarNovikovSeries

end OneVarRingHelpers

end Novikov
