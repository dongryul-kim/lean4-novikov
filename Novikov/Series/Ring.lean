module

public import Novikov.Series.Multiplication
public import Novikov.Series.Exact
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

open CategoryTheory Pointwise

/-! # Ring and algebra structure on multivariable Novikov series

This file shows that `NovikovSeries Γ ι A` is a commutative ring when `A` is a
commutative ring, and an `A`-algebra.

Multiplication is defined by the Cauchy product (convolution):
`(f * g)(d) = ∑_{d1 + d2 = d} f(d1) · g(d2)`.

The key difficulty is proving that for each `d`, this sum is finite, and that the
product satisfies the Novikov finiteness condition.
-/

namespace Novikov

variable {ι A : Type*} [Fintype ι] [CommRing A]
variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}

section RingStructure

/-- The underlying function of the convolution product (without the Novikov proof). -/
noncomputable def novikovMulFun
    (f g : NovikovSeries Γ ι A) (d : ι → Γ) : A :=
  let S : Finset ((ι → Γ) × (ι → Γ)) :=
    (finite_pair_sum_eq (T1 := fnSupport f.val) (T2 := fnSupport g.val) f.prop g.prop d).toFinset
  Finset.sum S fun p : (ι → Γ) × (ι → Γ) => f p.1 * g p.2

/-- The Novikov finiteness condition for the convolution product. -/
lemma is_novikov_series_novikovMulFun (f g : NovikovSeries Γ ι A) :
    isNovikovSeries (novikovMulFun f g) :=
  isNovikovSeries_mul f g AddMonoidHom.mul

/-- The multiplicative identity element. -/
noncomputable def novikovOne :
    NovikovSeries Γ ι A := novikovMonomial 1 0

@[simp]
lemma novikovOne_val (d : ι → Γ) :
    (novikovOne d) = if d = 0 then (1 : A) else (0 : A) := rfl

/-- The convolution product of two Novikov series.
`(f * g)(d) = ∑_{d1 + d2 = d} f(d1) * g(d2)`.
The sum is finite by `finite_pair_sum_eq`. -/
noncomputable def novikovMul
    (f g : NovikovSeries Γ ι A) : NovikovSeries Γ ι A :=
  novikovSeriesMul f g AddMonoidHom.mul

noncomputable instance : Mul (NovikovSeries Γ ι A) where
  mul := novikovMul

@[simp]
lemma novikovMul_val {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
    {Γ : S} {ι A : Type*} [Fintype ι] [CommRing A]
    (f g : NovikovSeries Γ ι A) (d : ι → Γ) :
    (f * g) d = novikovMulFun f g d := rfl

instance : AddCommGroup (NovikovSeries Γ ι A) := inferInstance

lemma novikovMul_zero_mul
    (f : NovikovSeries Γ ι A) : novikovMul 0 f = 0 :=
    novikovSeriesMul_zero_mul f AddMonoidHom.mul

lemma novikovMul_mul_zero
    (f : NovikovSeries Γ ι A) : novikovMul f 0 = 0 :=
    novikovSeriesMul_mul_zero f AddMonoidHom.mul

lemma novikovMul_one_mul
    (f : NovikovSeries Γ ι A) : novikovMul novikovOne f = f := by
  ext d
  rw [novikovOne, novikovMul]
  let mul := Novikov.novikovSeriesMul_left_monomial 1 f AddMonoidHom.mul 0 d
  simp only [zero_add] at mul
  simp_all only [AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft, one_mul]

lemma novikovMul_mul_one
    (f : NovikovSeries Γ ι A) : novikovMul f novikovOne = f := by
  ext d
  rw [novikovOne, novikovMul]
  let mul := Novikov.novikovSeriesMul_right_monomial f 1 AddMonoidHom.mul 0 d
  simp only [add_zero] at mul
  simp_all only [AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft, mul_one]

lemma novikovMul_mul_comm
    (f g : NovikovSeries Γ ι A) : novikovMul f g = novikovMul g f :=
  novikovSeriesMul_comm f g AddMonoidHom.mul AddMonoidHom.mul mul_comm

lemma novikovMul_right_distrib
    (f g h : NovikovSeries Γ ι A) :
    novikovMul (f + g) h = novikovMul f h + novikovMul g h := by
  exact novikovSeriesMul_right_distrib f g h AddMonoidHom.mul

lemma novikovMul_left_distrib
    (f g h : NovikovSeries Γ ι A) :
    novikovMul f (g + h) = novikovMul f g + novikovMul f h := by
  exact novikovSeriesMul_left_distrib f g h AddMonoidHom.mul

lemma novikovMul_mul_assoc
    (f g h : NovikovSeries Γ ι A) :
    novikovMul (novikovMul f g) h = novikovMul f (novikovMul g h) := by
  exact novikovSeriesMul_assoc f g h AddMonoidHom.mul AddMonoidHom.mul
    AddMonoidHom.mul AddMonoidHom.mul mul_assoc

/-- Novikov series form a commutative ring. -/
noncomputable instance NovikovSeriesRing : CommRing (NovikovSeries Γ ι A) where
  mul := novikovMul
  mul_assoc := novikovMul_mul_assoc
  one := novikovOne
  one_mul := novikovMul_one_mul
  mul_one := novikovMul_mul_one
  mul_comm := novikovMul_mul_comm
  left_distrib := novikovMul_left_distrib
  right_distrib := novikovMul_right_distrib
  zero_mul := novikovMul_zero_mul
  mul_zero := novikovMul_mul_zero

lemma support_pow_subset {A : Type*} [CommRing A] (f : NovikovSeries Γ ι A) (n : ℕ) :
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
    refine (support_mul_subset (f ^ n) f (AddMonoidHom.mul)).trans ?_
    exact Set.add_subset_add ih (Set.Subset.refl _)

end RingStructure

/-- The ring homomorphism `NovikovSeries Γ ι A → NovikovSeries Γ ι B`
induced by a ring homomorphism `f : A →+* B` on coefficients. -/
noncomputable def mapRingHom {B : Type*} [CommRing B] (f : A →+* B) :
    NovikovSeries Γ ι A →+* NovikovSeries Γ ι B :=
  let φ_add : NovikovSeries Γ ι A →+ NovikovSeries Γ ι B :=
    map f.toAddMonoidHom
  { φ_add with
    map_one' := by
      ext d
      dsimp [φ_add]
      have h1 : ((1 : NovikovSeries Γ ι A) : (ι → Γ) → A) d =
          (if d = (0 : ι → Γ) then (1 : A) else (0 : A)) := rfl
      have h2 : ((1 : NovikovSeries Γ ι B) : (ι → Γ) → B) d =
          (if d = (0 : ι → Γ) then (1 : B) else (0 : B)) := rfl
      rw [h1, h2]
      split_ifs <;> simp
    map_mul' := by
      intro s t; ext d
      have h := novikovSeriesMul_map (A := A) (B := A) (C := A)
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
lemma mapRingHom_apply {B : Type*} [CommRing B] (f : A →+* B)
    (s : NovikovSeries Γ ι A) (d : ι → Γ) :
    (mapRingHom f s) d = f (s d) := map_apply _ _ _

/-- An injective coefficient ring map induces an injective map on Novikov
series rings. -/
theorem mapRingHom_injective {B : Type*} [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (mapRingHom (Γ := Γ) (ι := ι) f) :=
  map_injective f.toAddMonoidHom hf

/-- A surjective coefficient ring map induces a surjective map on Novikov
series rings. -/
theorem mapRingHom_surjective {B : Type*} [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q) :
    Function.Surjective (mapRingHom (Γ := Γ) (ι := ι) q) :=
  map_surjective q.toAddMonoidHom hq

/-- The canonical ring homomorphism `A → NovikovSeriesMultivar Γ ι A` sending `a`
to the series with `a` at the zero exponent and `0` elsewhere. -/
noncomputable def algebraMapNovikov :
    A →+* NovikovSeries Γ ι A where
  toFun a := ⟨fun d => if d = (0 : ι → Γ) then a else 0, is_novikov_series_monomial a 0⟩
  map_one' := by
    rfl
  map_mul' := by
    intros x y
    change novikovMonomial (x * y) (0 : ι → Γ) = novikovSeriesMul
        (novikovMonomial x (0 : ι → Γ)) (novikovMonomial y (0 : ι → Γ)) AddMonoidHom.mul
    rw [novikovSeriesMul_monomial]
    simp
  map_zero' := by
    ext d
    dsimp
    split_ifs <;> rfl
  map_add' := by
    intros x y
    ext d
    dsimp
    split_ifs <;> simp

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
lemma mapRingHom_comp_algebraMapNovikov {B : Type*} [CommRing B]
    (q : A →+* B) :
    (mapRingHom (Γ := Γ) (ι := ι) q).comp algebraMapNovikov =
      algebraMapNovikov.comp q := by
  ext a d
  simp only [RingHom.coe_comp, Function.comp_apply, mapRingHom_apply, algebraMapNovikov_apply]
  split_ifs <;> simp only [map_zero]

/-- Applying two coefficient maps successively agrees with applying their
composite. -/
lemma mapRingHom_comp {B C : Type*} [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    mapRingHom (Γ := Γ) (ι := ι) (g.comp f) =
      (mapRingHom (Γ := Γ) (ι := ι) g).comp
        (mapRingHom (Γ := Γ) (ι := ι) f) := by
  ext x d
  rfl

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
noncomputable instance novikovAlgebra :
    Algebra A (NovikovSeries Γ ι A) where
  smul r f := ⟨r • f.val, is_novikov_series_smul r f.prop⟩
  smul_def' r f := by
    ext d
    change r * f d =
      novikovSeriesMul (novikovMonomial r (0 : ι → Γ)) f AddMonoidHom.mul d
    simpa only [zero_add, AddMonoidHom.coe_mul, AddMonoidHom.coe_mulLeft] using
      (novikovSeriesMul_left_monomial r f AddMonoidHom.mul 0 d).symm
  commutes' r f := novikovMul_mul_comm _ _
  algebraMap := algebraMapNovikov

end Novikov

