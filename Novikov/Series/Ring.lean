module

public import Novikov.Series.Basic -- shake: keep (monomials and coefficients)
public import Novikov.Series.Multiplication
public import Novikov.Series.Exact
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs

@[expose] public section

open CategoryTheory Pointwise

/-! # Ring and algebra structure on multivariable Novikov series

The series inherit the semiring, ring and commutative ring structures of `A`.
For a commutative semiring `A`, constant series give an `A`-algebra structure.

Multiplication is defined by the Cauchy product (convolution):
`(f * g)(d) = ∑_{d1 + d2 = d} f(d1) · g(d2)`.

The key difficulty is proving that for each `d`, this sum is finite, and that the
product satisfies the Novikov finiteness condition.
-/

namespace Novikov

variable {ι A : Type*} [Fintype ι]
variable {S : Type*} [SetLike S ℝ] {Γ : S}

namespace NovikovSeries

noncomputable instance [ZeroMemClass S ℝ] [Zero A] [One A] : One (NovikovSeries Γ ι A) :=
  ⟨monomial 1 0⟩

lemma one_def [ZeroMemClass S ℝ] [Zero A] [One A] :
    (1 : NovikovSeries Γ ι A) = monomial 1 0 := rfl

@[simp]
lemma coeff_one [ZeroMemClass S ℝ] [Zero A] [One A] (d : ι → Γ) :
    (1 : NovikovSeries Γ ι A) d = if d = 0 then 1 else 0 := rfl

section Casts

variable [ZeroMemClass S ℝ]

noncomputable instance [Zero A] [NatCast A] : NatCast (NovikovSeries Γ ι A) where
  natCast n := monomial n 0

noncomputable instance [Zero A] [IntCast A] : IntCast (NovikovSeries Γ ι A) where
  intCast z := monomial z 0

@[simp]
lemma coeff_natCast [Zero A] [NatCast A] (n : ℕ) (d : ι → Γ) :
    (n : NovikovSeries Γ ι A) d = if d = 0 then (n : A) else 0 := rfl

@[simp]
lemma coeff_intCast [Zero A] [IntCast A] (z : ℤ) (d : ι → Γ) :
    (z : NovikovSeries Γ ι A) d = if d = 0 then (z : A) else 0 := rfl

noncomputable instance [AddCommMonoidWithOne A] : AddCommMonoidWithOne (NovikovSeries Γ ι A) where
  natCast_zero := by ext d; simp
  natCast_succ n := by
    ext d
    by_cases hd : d = 0 <;> simp [hd]

noncomputable instance [AddCommGroupWithOne A] : AddCommGroupWithOne (NovikovSeries Γ ι A) where
  intCast_ofNat n := by ext d; simp
  intCast_negSucc n := by
    ext d
    by_cases hd : d = 0 <;> simp [hd]

end Casts

variable [AddSubmonoidClass S ℝ]

/-- The coefficient of the Cauchy product at `d`, summed over the contributing pairs. -/
noncomputable def mulCoeff [NonUnitalNonAssocSemiring A]
    (f g : NovikovSeries Γ ι A) (d : ι → Γ) : A :=
  ∑ p ∈ (f.finite_pairs g d).toFinset, f p.1 * g p.2

noncomputable instance [NonUnitalNonAssocSemiring A] : Mul (NovikovSeries Γ ι A) where
  mul f g := convolution f g AddMonoidHom.mul

@[simp]
lemma coeff_mul [NonUnitalNonAssocSemiring A] (f g : NovikovSeries Γ ι A) (d : ι → Γ) :
    (f * g) d = mulCoeff f g d := rfl

noncomputable instance [NonUnitalNonAssocSemiring A] :
    NonUnitalNonAssocSemiring (NovikovSeries Γ ι A) where
  left_distrib f g h := convolution_add f g h AddMonoidHom.mul
  right_distrib f g h := add_convolution f g h AddMonoidHom.mul
  zero_mul f := zero_convolution f AddMonoidHom.mul
  mul_zero f := convolution_zero f AddMonoidHom.mul

noncomputable instance [Semiring A] : Semiring (NovikovSeries Γ ι A) where
  mul_assoc f g h := convolution_assoc f g h AddMonoidHom.mul AddMonoidHom.mul
    AddMonoidHom.mul AddMonoidHom.mul mul_assoc
  one_mul f := by
    ext d
    change convolution (monomial 1 0) f AddMonoidHom.mul d = f d
    simpa only [zero_add, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft, one_mul] using
      monomial_convolution 1 f AddMonoidHom.mul 0 d
  mul_one f := by
    ext d
    change convolution f (monomial 1 0) AddMonoidHom.mul d = f d
    simpa only [add_zero, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft, mul_one] using
      convolution_monomial f 1 AddMonoidHom.mul 0 d

noncomputable instance [CommSemiring A] : CommSemiring (NovikovSeries Γ ι A) where
  mul_comm f g := convolution_comm f g AddMonoidHom.mul AddMonoidHom.mul mul_comm

noncomputable instance [Ring A] : Ring (NovikovSeries Γ ι A) where

noncomputable instance [CommRing A] : CommRing (NovikovSeries Γ ι A) where

lemma support_pow_subset [Semiring A] (f : NovikovSeries Γ ι A) (n : ℕ) :
    (f ^ n).support ⊆ n • f.support := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    intro d hd
    rw [NovikovSeries.mem_support] at hd
    have h1 : (1 : NovikovSeries Γ ι A) d = if d = 0 then 1 else 0 := rfl
    rw [h1] at hd
    by_cases h0 : d = 0
    · subst h0; exact Set.mem_singleton 0
    · rw [ite_eq_right h0] at hd; contradiction
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    refine (support_convolution_subset (f ^ n) f (AddMonoidHom.mul)).trans ?_
    exact Set.add_subset_add ih (Set.Subset.refl _)

end NovikovSeries

open NovikovSeries

variable [AddSubmonoidClass S ℝ]

section Semiring

variable [Semiring A]

/-- The ring homomorphism `NovikovSeries Γ ι A → NovikovSeries Γ ι B`
induced by a ring homomorphism `f : A →+* B` on coefficients. -/
noncomputable def mapRingHom {B : Type*} [Semiring B] (f : A →+* B) :
    NovikovSeries Γ ι A →+* NovikovSeries Γ ι B :=
  let φ_add : NovikovSeries Γ ι A →+ NovikovSeries Γ ι B :=
    map f.toAddMonoidHom
  { φ_add with
    map_one' := by
      ext d
      simp [φ_add, apply_ite f]
    map_mul' := by
      intro s t; ext d
      have h := convolution_map (A := A) (B := A) (C := A)
        (A' := B) (B' := B) (C' := B)
        (φa := f.toAddMonoidHom) (φb := f.toAddMonoidHom) (φc := f.toAddMonoidHom)
        (α := AddMonoidHom.mul) (α' := AddMonoidHom.mul)
        (hcompat := fun a b => by simp [map_mul]) s t
        (map f.toAddMonoidHom s)
        (map f.toAddMonoidHom t)
        (hf := fun _ => rfl) (hs := fun _ => rfl) d
      change f ((s * t) d) =
        ((map f.toAddMonoidHom s) * (map f.toAddMonoidHom t)) d
      exact h
  }

@[simp]
lemma mapRingHom_apply {B : Type*} [Semiring B] (f : A →+* B)
    (s : NovikovSeries Γ ι A) (d : ι → Γ) :
    (mapRingHom f s) d = f (s d) := map_apply _ _ _

/-- An injective coefficient ring map induces an injective map on Novikov
series rings. -/
theorem mapRingHom_injective {B : Type*} [Semiring B]
    (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (mapRingHom (Γ := Γ) (ι := ι) f) :=
  map_injective f.toAddMonoidHom hf

/-- A surjective coefficient ring map induces a surjective map on Novikov
series rings. -/
theorem mapRingHom_surjective {B : Type*} [Semiring B]
    (q : A →+* B) (hq : Function.Surjective q) :
    Function.Surjective (mapRingHom (Γ := Γ) (ι := ι) q) :=
  map_surjective q.toAddMonoidHom hq

/-- The canonical ring homomorphism `A → NovikovSeries Γ ι A` sending `a`
to the series with `a` at the zero exponent and `0` elsewhere. -/
noncomputable def algebraMapNovikov :
    A →+* NovikovSeries Γ ι A where
  toFun a := monomial a 0
  map_one' := by
    rfl
  map_mul' := by
    intros x y
    change monomial (x * y) (0 : ι → Γ) = convolution
        (monomial x (0 : ι → Γ)) (monomial y (0 : ι → Γ)) AddMonoidHom.mul
    rw [monomial_convolution_monomial]
    simp
  map_zero' := by
    ext d
    simp
  map_add' x y := by
    ext d
    simp only [coeff_monomial, coeff_add]
    split <;> simp

/-- The coefficient of a constant series at an exponent vector. -/
@[simp]
lemma algebraMapNovikov_apply (a : A) (d : ι → Γ) :
    algebraMapNovikov a d = if d = 0 then a else 0 :=
  rfl

/-- The constant-series embedding is injective for every finite variable type. -/
theorem algebraMapNovikov_injective :
    Function.Injective
      (algebraMapNovikov (Γ := Γ) (ι := ι) (A := A)) := by
  intro a b h
  have h₀ := congrArg
    (fun f : NovikovSeries Γ ι A => f (0 : ι → Γ)) h
  simpa using h₀

/-- Coefficientwise maps on Novikov rings commute with constant coefficients.
This is the pointwise naturality law for `algebraMapNovikovNatTrans`. -/
lemma mapRingHom_comp_algebraMapNovikov {B : Type*} [Semiring B]
    (q : A →+* B) :
    (mapRingHom (Γ := Γ) (ι := ι) q).comp algebraMapNovikov =
      algebraMapNovikov.comp q := by
  ext a d
  simp only [RingHom.coe_comp, Function.comp_apply, mapRingHom_apply, algebraMapNovikov_apply]
  split_ifs <;> simp only [map_zero]

/-- Applying two coefficient maps successively agrees with applying their
composite. -/
lemma mapRingHom_comp {B C : Type*} [Semiring B] [Semiring C]
    (f : A →+* B) (g : B →+* C) :
    mapRingHom (Γ := Γ) (ι := ι) (g.comp f) =
      (mapRingHom (Γ := Γ) (ι := ι) g).comp
        (mapRingHom (Γ := Γ) (ι := ι) f) := by
  ext x d
  rfl

end Semiring

universe uι uA

/-- Novikov series with fixed exponent and variable sets, functorial in the
commutative coefficient ring. -/
noncomputable def novikovSeriesRingFunctor (Γ : S) (ι : Type uι) [Fintype ι] :
    CommRingCat.{uA} ⥤ CommRingCat.{max uA uι} where
  obj A := CommRingCat.of (NovikovSeries Γ ι A)
  map f := CommRingCat.ofHom (mapRingHom (Γ := Γ) (ι := ι) f.hom)
  map_id A := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    ext d
    rfl
  map_comp f g := by
    apply CommRingCat.hom_ext
    exact mapRingHom_comp (Γ := Γ) (ι := ι) f.hom g.hom

@[simp]
lemma novikovSeriesRingFunctor_obj_coe
    (Γ : S) (ι : Type uι) [Fintype ι] (A : CommRingCat.{uA}) :
    ((novikovSeriesRingFunctor Γ ι).obj A : Type (max uA uι)) =
      NovikovSeries Γ ι A := rfl

@[simp]
lemma novikovSeriesRingFunctor_map_hom
    (Γ : S) (ι : Type uι) [Fintype ι]
    {A B : CommRingCat.{uA}} (f : A ⟶ B) :
    ((novikovSeriesRingFunctor Γ ι).map f).hom =
      mapRingHom (Γ := Γ) (ι := ι) f.hom := rfl

/-- The constant-series embeddings form a natural transformation from the
identity functor to the coefficient-ring Novikov-series functor. -/
noncomputable def algebraMapNovikovNatTrans (Γ : S) (ι : Type uA) [Fintype ι] :
    𝟭 CommRingCat.{uA} ⟶
      (novikovSeriesRingFunctor Γ ι : CommRingCat.{uA} ⥤ CommRingCat.{uA}) where
  app A := CommRingCat.ofHom (algebraMapNovikov (Γ := Γ) (ι := ι) (A := A))
  naturality := by
    intro A B f
    apply CommRingCat.hom_ext
    exact (mapRingHom_comp_algebraMapNovikov
      (Γ := Γ) (ι := ι) f.hom).symm

@[simp]
lemma algebraMapNovikovNatTrans_app_hom
    (Γ : S) (ι : Type uA) [Fintype ι] (A : CommRingCat.{uA}) :
    ((algebraMapNovikovNatTrans Γ ι).app A).hom =
      algebraMapNovikov (Γ := Γ) (ι := ι) (A := A) := rfl

/-- Novikov series form an `A`-algebra. -/
noncomputable instance novikovAlgebra [CommSemiring A] :
    Algebra A (NovikovSeries Γ ι A) where
  smul_def' r f := by
    ext d
    change r * f d =
      convolution (monomial r (0 : ι → Γ)) f AddMonoidHom.mul d
    simpa only [zero_add, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft] using
      (monomial_convolution r f AddMonoidHom.mul 0 d).symm
  commutes' r f := mul_comm _ _
  algebraMap := algebraMapNovikov

end Novikov

