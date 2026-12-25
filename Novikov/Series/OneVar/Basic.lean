module

public import Novikov.Series.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.Exact -- shake: keep (direct API dependency)
import Novikov.Series.Finite -- shake: keep (direct API dependency)
import Novikov.Series.Multiplication -- shake: keep (direct API dependency)
public import Novikov.Series.Ring
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs

/-!
# One-variable Novikov series

`OneVarNovikovSeries` and `RealNovikovSeries` specialize Novikov series to one variable.
Coefficients, monomials and support use exponents in `Γ`, not exponent vectors on `Unit`.
The least exponent of a nonzero series only requires a zero in the coefficient type.
-/

@[expose] public section

namespace Novikov

variable {A : Type*} {S : Type*} [SetLike S ℝ] {Γ : S}

/-- Novikov series in one variable. -/
abbrev OneVarNovikovSeries (Γ : S) (A : Type*) [Zero A] :=
  NovikovSeries Γ Unit A

/-- The special case `Γ = ⊤ : AddSubgroup ℝ`, i.e. real-exponent Novikov series. -/
abbrev RealNovikovSeries (A : Type*) [Zero A] : Type _ :=
  OneVarNovikovSeries (⊤ : AddSubgroup ℝ) A

/-- Regard a one-variable exponent as an exponent vector on `Unit`. -/
def oneVarExponent {G : Type*} (d : G) : Unit → G := fun _ => d

@[simp]
lemma oneVarExponent_apply {G : Type*} (d : G) (u : Unit) :
    oneVarExponent d u = d := rfl

namespace OneVarNovikovSeries

section Zero

variable [Zero A]

/-- The coefficient at exponent `d`. -/
def coefficient (f : OneVarNovikovSeries Γ A) (d : Γ) : A :=
  f (oneVarExponent d)

@[ext]
lemma ext {f g : OneVarNovikovSeries Γ A} (h : ∀ d, f.coefficient d = g.coefficient d) :
    f = g :=
  NovikovSeries.ext fun d => h (d ())

@[simp]
lemma apply_oneVarExponent (f : OneVarNovikovSeries Γ A) (d : Γ) :
    f (oneVarExponent d) = f.coefficient d := rfl

@[simp]
lemma coefficient_zero (d : Γ) : (0 : OneVarNovikovSeries Γ A).coefficient d = 0 := rfl

end Zero

@[simp]
lemma coefficient_add [AddZeroClass A] (f g : OneVarNovikovSeries Γ A) (d : Γ) :
    (f + g).coefficient d = f.coefficient d + g.coefficient d := rfl

@[simp]
lemma coefficient_neg [SubtractionMonoid A] (f : OneVarNovikovSeries Γ A) (d : Γ) :
    (-f).coefficient d = -f.coefficient d := rfl

@[simp]
lemma coefficient_sub [SubtractionMonoid A] (f g : OneVarNovikovSeries Γ A) (d : Γ) :
    (f - g).coefficient d = f.coefficient d - g.coefficient d := rfl

@[simp]
lemma coefficient_smul {R : Type*} [Zero A] [SMulZeroClass R A] (r : R)
    (f : OneVarNovikovSeries Γ A) (d : Γ) :
    (r • f).coefficient d = r • f.coefficient d := rfl

@[simp]
lemma coefficient_map {B : Type*} [AddMonoid A] [AddMonoid B] (g : A →+ B)
    (f : OneVarNovikovSeries Γ A) (d : Γ) :
    coefficient (Novikov.map g f) d = g (f.coefficient d) :=
  map_apply g f (oneVarExponent d)

section Zero

variable [Zero A]

/-- The set of exponents with nonzero coefficient. -/
def support (f : OneVarNovikovSeries Γ A) : Set Γ :=
  {d | f.coefficient d ≠ 0}

@[simp]
lemma mem_support (f : OneVarNovikovSeries Γ A) (d : Γ) :
    d ∈ f.support ↔ f.coefficient d ≠ 0 := Iff.rfl

lemma support_eq_preimage (f : OneVarNovikovSeries Γ A) :
    f.support = oneVarExponent ⁻¹' NovikovSeries.support f := rfl

@[simp]
lemma support_nonempty {f : OneVarNovikovSeries Γ A} : f.support.Nonempty ↔ f ≠ 0 := by
  simp only [Set.Nonempty, mem_support, ne_eq, OneVarNovikovSeries.ext_iff, coefficient_zero,
    not_forall]

/-- The support of a nonzero series has a least element, even if `0 ∉ Γ`. -/
lemma exists_isLeast_support {f : OneVarNovikovSeries Γ A} (hf : f ≠ 0) :
    ∃ d, IsLeast f.support d := by
  obtain ⟨d, hd⟩ := support_nonempty.mpr hf
  obtain ⟨e, he, hle⟩ := f.isNovikovFinite_support.exists_min_unit ⟨oneVarExponent d, hd⟩
  exact ⟨e (), he, fun a ha => hle (oneVarExponent a) ha⟩

/-- A series is positive if its support is contained in the strictly positive exponents. -/
def IsPositive (f : OneVarNovikovSeries Γ A) : Prop :=
  ∀ d : Γ, (d : ℝ) ≤ 0 → f.coefficient d = 0

/-- A monomial supported at the single exponent `d`. -/
noncomputable def monomial (a : A) (d : Γ) : OneVarNovikovSeries Γ A :=
  NovikovSeries.monomial a (oneVarExponent d)

@[simp]
lemma coefficient_monomial (a : A) (d e : Γ) :
    (monomial a d).coefficient e = if e = d then a else 0 := by
  have hinj : Function.Injective (oneVarExponent : Γ → Unit → Γ) := Function.const_injective
  unfold coefficient monomial
  rw [NovikovSeries.coeff_monomial, if_congr hinj.eq_iff rfl rfl]

/-- The coefficient at exponent zero. -/
def constantCoeff [ZeroMemClass S ℝ] (f : OneVarNovikovSeries Γ A) : A := f.coefficient 0

end Zero

section Linear

variable [AddCommMonoid A]

/-- Coefficient evaluation as a linear map. -/
def coefficientLinearMap (R : Type*) [Semiring R] [Module R A] (d : Γ) :
    OneVarNovikovSeries Γ A →ₗ[R] A :=
  NovikovSeries.coefficientLinearMap R (oneVarExponent d)

@[simp]
lemma coefficientLinearMap_apply (R : Type*) [Semiring R] [Module R A]
    (d : Γ) (f : OneVarNovikovSeries Γ A) :
    coefficientLinearMap R d f = f.coefficient d := rfl

variable [ZeroMemClass S ℝ]

/-- Coefficient-at-zero evaluation as a linear map. -/
def constantCoeffLinearMap (R : Type*) [Semiring R] [Module R A] :
    OneVarNovikovSeries Γ A →ₗ[R] A :=
  coefficientLinearMap R 0

@[simp]
lemma constantCoeffLinearMap_apply (R : Type*) [Semiring R] [Module R A]
    (f : OneVarNovikovSeries Γ A) :
    constantCoeffLinearMap R f = f.constantCoeff := rfl

end Linear

section Zero

variable [Zero A] [ZeroMemClass S ℝ]

/-- The least supported exponent, or zero for the zero series. -/
noncomputable def minExponent (f : OneVarNovikovSeries Γ A) : Γ :=
  open Classical in
  if hf : f = 0 then 0 else (exists_isLeast_support hf).choose

@[simp]
lemma minExponent_zero : (0 : OneVarNovikovSeries Γ A).minExponent = 0 := by
  simp [minExponent]

lemma isLeast_minExponent {f : OneVarNovikovSeries Γ A} (hf : f ≠ 0) :
    IsLeast f.support f.minExponent := by
  rw [minExponent, dite_eq_right hf]
  exact (exists_isLeast_support hf).choose_spec

lemma minExponent_mem_support {f : OneVarNovikovSeries Γ A} (hf : f ≠ 0) :
    f.minExponent ∈ f.support :=
  (isLeast_minExponent hf).1

lemma minExponent_le {f : OneVarNovikovSeries Γ A} {d : Γ} (hd : d ∈ f.support) :
    f.minExponent ≤ d :=
  (isLeast_minExponent (support_nonempty.mp ⟨d, hd⟩)).2 hd

lemma coefficient_eq_zero_of_lt_minExponent {f : OneVarNovikovSeries Γ A} {d : Γ}
    (hd : d < f.minExponent) : f.coefficient d = 0 :=
  not_ne_iff.mp fun h => hd.not_ge (minExponent_le ((mem_support f d).mpr h))

/-- The coefficient at the least exponent. -/
noncomputable def leadingCoeff (f : OneVarNovikovSeries Γ A) : A :=
  f.coefficient f.minExponent

@[simp]
lemma coefficient_minExponent (f : OneVarNovikovSeries Γ A) :
    f.coefficient f.minExponent = f.leadingCoeff := rfl

@[simp]
lemma leadingCoeff_eq_zero {f : OneVarNovikovSeries Γ A} : f.leadingCoeff = 0 ↔ f = 0 := by
  constructor
  · exact fun h => not_ne_iff.mp fun hf => (mem_support f _).mp (minExponent_mem_support hf) h
  · rintro rfl
    rfl

lemma leadingCoeff_ne_zero {f : OneVarNovikovSeries Γ A} (hf : f ≠ 0) : f.leadingCoeff ≠ 0 :=
  mt leadingCoeff_eq_zero.mp hf

end Zero

@[simp]
lemma coefficient_one [ZeroMemClass S ℝ] [Zero A] [One A] (d : Γ) :
    (1 : OneVarNovikovSeries Γ A).coefficient d = if d = 0 then 1 else 0 :=
  coefficient_monomial (1 : A) 0 d

section CommSemiring

variable [AddSubmonoidClass S ℝ] [CommSemiring A]

@[simp]
lemma constantCoeff_algebraMap (a : A) :
    constantCoeff (algebraMap A (OneVarNovikovSeries Γ A) a) = a := by
  change (monomial a (0 : Γ)).coefficient 0 = a
  simp

/-- Constant-coefficient evaluation splits the constant-series embedding. -/
lemma constantCoeffLinearMap_comp_algebraMap :
    (constantCoeffLinearMap A).comp
      (Algebra.linearMap A (OneVarNovikovSeries Γ A)) = LinearMap.id :=
  LinearMap.ext fun a => constantCoeff_algebraMap a

end CommSemiring

/-- Multiplication by a monomial shifts the coefficients and scales them. -/
lemma coefficient_monomial_mul [AddSubgroupClass S ℝ] [Semiring A] (a : A) (d : Γ)
    (f : OneVarNovikovSeries Γ A) (e : Γ) :
    (monomial a d * f).coefficient e = a * f.coefficient (e - d) := by
  have h : (monomial a d * f).coefficient (d + (e - d)) = a * f.coefficient (e - d) :=
    NovikovSeries.monomial_convolution a f AddMonoidHom.mul (oneVarExponent d)
      (oneVarExponent (e - d))
  rwa [add_sub_cancel] at h

end OneVarNovikovSeries

/-- The coefficient of a real-exponent Novikov series at a real exponent. -/
def RealNovikovSeries.coefficient [Zero A] (f : RealNovikovSeries A) (d : ℝ) : A :=
  OneVarNovikovSeries.coefficient f ⟨d, AddSubgroup.mem_top d⟩

end Novikov
