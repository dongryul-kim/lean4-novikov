module

public import Novikov.Series.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.Map -- shake: keep (coefficient maps)
import Novikov.Series.Finite -- shake: keep (direct API dependency)
import Novikov.Series.Convolution -- shake: keep (monomial shifts and cancellation)
public import Novikov.Series.Ring
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Ring.Basic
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
The leading term of a product is the product of the leading terms whenever the latter
is nonzero. Over a domain with cancellative addition, the series form a domain.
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

/-- There are only finitely many supported exponents below any real cutoff. -/
lemma finite_support_lt (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    {d ∈ f.support | (d : ℝ) < D}.Finite :=
  (isNovikovFinite_unit_iff_finite_lt.mp f.isNovikovFinite_support D).preimage
    (show Function.Injective (oneVarExponent : Γ → Unit → Γ) from Function.const_injective).injOn

lemma finite_support_le (f : OneVarNovikovSeries Γ A) (D : ℝ) :
    {d ∈ f.support | (d : ℝ) ≤ D}.Finite :=
  (isNovikovFinite_unit_iff_finite_le.mp f.isNovikovFinite_support D).preimage
    (show Function.Injective (oneVarExponent : Γ → Unit → Γ) from Function.const_injective).injOn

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

@[simp]
lemma minExponent_monomial {a : A} (ha : a ≠ 0) (d : Γ) : (monomial a d).minExponent = d := by
  have h : d ∈ (monomial a d).support := by simp [ha]
  have hs := minExponent_mem_support (support_nonempty.mp ⟨_, h⟩)
  simpa [ha] using hs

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
lemma leadingCoeff_zero : (0 : OneVarNovikovSeries Γ A).leadingCoeff = 0 := rfl

@[simp]
lemma leadingCoeff_eq_zero {f : OneVarNovikovSeries Γ A} : f.leadingCoeff = 0 ↔ f = 0 := by
  constructor
  · exact fun h => not_ne_iff.mp fun hf => (mem_support f _).mp (minExponent_mem_support hf) h
  · rintro rfl
    rfl

lemma leadingCoeff_ne_zero {f : OneVarNovikovSeries Γ A} (hf : f ≠ 0) : f.leadingCoeff ≠ 0 :=
  mt leadingCoeff_eq_zero.mp hf

@[simp]
lemma leadingCoeff_monomial (a : A) (d : Γ) : (monomial a d).leadingCoeff = a := by
  rw [leadingCoeff, coefficient_monomial]
  by_cases ha : a = 0
  · simp [ha]
  · rw [minExponent_monomial ha, ite_eq_left rfl]

end Zero

@[simp]
lemma coefficient_one [ZeroMemClass S ℝ] [Zero A] [One A] (d : Γ) :
    (1 : OneVarNovikovSeries Γ A).coefficient d = if d = 0 then 1 else 0 :=
  coefficient_monomial (1 : A) 0 d

section Multiplication

variable [AddSubmonoidClass S ℝ] [NonUnitalNonAssocSemiring A]
variable {f g : OneVarNovikovSeries Γ A}

/-- At the sum of two lower bounds on support, only the two boundary terms contribute. -/
lemma coefficient_mul_of_le {a b : Γ} (hf : ∀ d ∈ f.support, a ≤ d)
    (hg : ∀ d ∈ g.support, b ≤ d) :
    (f * g).coefficient (a + b) = f.coefficient a * g.coefficient b := by
  refine (NovikovSeries.convolutionCoeff_eq_sum_of_subset f g AddMonoidHom.mul
    (oneVarExponent (a + b)) {(oneVarExponent a, oneVarExponent b)} ?_ ?_).trans ?_
  · rintro ⟨x, y⟩ h
    obtain ⟨he, hx, hy⟩ := (Set.Finite.mem_toFinset _).mp h
    obtain ⟨ha, hb⟩ := (add_eq_add_iff_eq_and_eq (hf (x ()) hx) (hg (y ()) hy)).mp
      (congrFun he ()).symm
    exact Finset.mem_singleton.mpr (Prod.ext (funext fun _ => ha.symm) (funext fun _ => hb.symm))
  · simp only [Finset.mem_singleton, forall_eq]
    rfl
  · rw [Finset.sum_singleton]
    rfl

@[simp]
lemma coefficient_mul_minExponent_add_minExponent (f g : OneVarNovikovSeries Γ A) :
    (f * g).coefficient (f.minExponent + g.minExponent) = f.leadingCoeff * g.leadingCoeff :=
  coefficient_mul_of_le (fun _ => minExponent_le) (fun _ => minExponent_le)

lemma minExponent_mul_of_ne_zero (h : f.leadingCoeff * g.leadingCoeff ≠ 0) :
    (f * g).minExponent = f.minExponent + g.minExponent := by
  have hn : f.minExponent + g.minExponent ∈ (f * g).support :=
    (mem_support _ _).mpr ((coefficient_mul_minExponent_add_minExponent f g).trans_ne h)
  refine le_antisymm (minExponent_le hn) ?_
  have hs := minExponent_mem_support (support_nonempty.mp ⟨_, hn⟩)
  obtain ⟨x, hx, y, hy, he⟩ := NovikovSeries.support_mul_subset f g hs
  exact (add_le_add (minExponent_le (d := x ()) hx) (minExponent_le (d := y ()) hy)).trans_eq
    (congrFun he ())

variable [NoZeroDivisors A]

instance : NoZeroDivisors (OneVarNovikovSeries Γ A) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    have h' := coefficient_mul_minExponent_add_minExponent f g
    simpa [h] using h'.symm

@[simp]
lemma minExponent_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).minExponent = f.minExponent + g.minExponent :=
  minExponent_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero hf) (leadingCoeff_ne_zero hg))

@[simp]
lemma leadingCoeff_mul (f g : OneVarNovikovSeries Γ A) :
    (f * g).leadingCoeff = f.leadingCoeff * g.leadingCoeff := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  rw [leadingCoeff, minExponent_mul hf hg, coefficient_mul_minExponent_add_minExponent]

end Multiplication

section Cancellation

variable [AddSubmonoidClass S ℝ] [Semiring A] [IsCancelAdd A]

/-- The first coefficient where two series differ is detected by convolution with `f`
if the action of the leading coefficient of `f` is injective. -/
private lemma convolution_injective (f : OneVarNovikovSeries Γ A) (hf : f ≠ 0)
    (α : A →+ A →+ A) (hα : Function.Injective (α f.leadingCoeff)) :
    Function.Injective (fun g => NovikovSeries.convolution f g α) := by
  intro g h he
  by_contra hne
  let T := {d : Unit → Γ | g d ≠ h d}
  have ht : T ⊆ NovikovSeries.support g ∪ NovikovSeries.support h := by
    intro d hd
    by_cases hg : g d = 0
    · exact Or.inr fun hh => hd (hg.trans hh.symm)
    · exact Or.inl hg
  have hT := g.isNovikovFinite_support.union h.isNovikovFinite_support
  have hne' : T.Nonempty := not_forall.mp fun he => hne (NovikovSeries.ext he)
  obtain ⟨d, hd, hmin⟩ := (hT.subset ht).exists_min_unit hne'
  let a := oneVarExponent f.minExponent
  let s := (finite_pair_sum_eq f.isNovikovFinite_support hT (a + d)).toFinset
  have hs : ∀ p ∈ s, p.1 + p.2 = a + d := fun _ hp => ((Set.Finite.mem_toFinset _).mp hp).1
  have he' := DFunLike.congr_fun he (a + d)
  change NovikovSeries.convolutionCoeff f g α _ = NovikovSeries.convolutionCoeff f h α _ at he'
  rw [NovikovSeries.convolutionCoeff_eq_sum_of_subset f g α _ s ?_ hs,
    NovikovSeries.convolutionCoeff_eq_sum_of_subset f h α _ s ?_ hs] at he'
  · apply hd
    apply hα
    refine (Finset.sum_eq_sum_iff_single (i := (a, d)) ?_ ?_).mp he'
    · exact (Set.Finite.mem_toFinset _).mpr ⟨rfl, minExponent_mem_support hf, ht hd⟩
    · rintro ⟨x, y⟩ hp hne
      obtain ⟨heq, hx, -⟩ := (Set.Finite.mem_toFinset _).mp hp
      apply congrArg (α (f x))
      by_contra hy
      obtain ⟨h₁, h₂⟩ := (add_eq_add_iff_eq_and_eq (minExponent_le (f := f) (d := x ()) hx)
        (show d () ≤ y () from hmin y hy)).mp (congrFun heq ()).symm
      exact hne (Prod.ext (funext fun _ => h₁.symm) (funext fun _ => h₂.symm))
  · intro p hp
    obtain ⟨hp, hx, hy⟩ := (Set.Finite.mem_toFinset _).mp hp
    exact (Set.Finite.mem_toFinset _).mpr ⟨hp, hx, Or.inr hy⟩
  · intro p hp
    obtain ⟨hp, hx, hy⟩ := (Set.Finite.mem_toFinset _).mp hp
    exact (Set.Finite.mem_toFinset _).mpr ⟨hp, hx, Or.inl hy⟩

instance [IsDomain A] : IsDomain (OneVarNovikovSeries Γ A) where
  mul_left_cancel_of_ne_zero {f} hf :=
    convolution_injective f hf AddMonoidHom.mul (mul_right_injective₀ (leadingCoeff_ne_zero hf))
  mul_right_cancel_of_ne_zero {f} hf g h he := by
    apply convolution_injective f hf AddMonoidHom.mul.flip (mul_left_injective₀
      (leadingCoeff_ne_zero hf))
    simp only [NovikovSeries.convolution_flip]
    exact he

end Cancellation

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

@[simp]
lemma monomial_mul_monomial [AddSubmonoidClass S ℝ] [NonUnitalNonAssocSemiring A]
    (a b : A) (d e : Γ) : monomial a d * monomial b e = monomial (a * b) (d + e) :=
  NovikovSeries.monomial_mul_monomial a b (oneVarExponent d) (oneVarExponent e)

/-- Left multiplication by a monomial shifts the coefficients and scales them on the left. -/
lemma coefficient_monomial_mul [AddSubgroupClass S ℝ] [NonUnitalNonAssocSemiring A]
    (a : A) (d : Γ)
    (f : OneVarNovikovSeries Γ A) (e : Γ) :
    (monomial a d * f).coefficient e = a * f.coefficient (e - d) := by
  have h : (monomial a d * f).coefficient (d + (e - d)) = a * f.coefficient (e - d) :=
    NovikovSeries.monomial_convolution a f AddMonoidHom.mul (oneVarExponent d)
      (oneVarExponent (e - d))
  rwa [add_sub_cancel] at h

/-- Right multiplication by a monomial scales the shifted coefficients on the right. -/
lemma coefficient_mul_monomial [AddSubgroupClass S ℝ] [NonUnitalNonAssocSemiring A]
    (f : OneVarNovikovSeries Γ A) (a : A) (d e : Γ) :
    (f * monomial a d).coefficient e = f.coefficient (e - d) * a := by
  have h : (f * monomial a d).coefficient (e - d + d) = f.coefficient (e - d) * a :=
    NovikovSeries.convolution_monomial f a AddMonoidHom.mul (oneVarExponent d)
      (oneVarExponent (e - d))
  rwa [sub_add_cancel] at h

end OneVarNovikovSeries

/-- The coefficient of a real-exponent Novikov series at a real exponent. -/
def RealNovikovSeries.coefficient [Zero A] (f : RealNovikovSeries A) (d : ℝ) : A :=
  OneVarNovikovSeries.coefficient f ⟨d, AddSubgroup.mem_top d⟩

@[simp]
lemma RealNovikovSeries.coefficient_eq [Zero A] (f : RealNovikovSeries A) (d : ℝ) :
    f.coefficient d = OneVarNovikovSeries.coefficient f ⟨d, AddSubgroup.mem_top d⟩ := rfl

end Novikov
