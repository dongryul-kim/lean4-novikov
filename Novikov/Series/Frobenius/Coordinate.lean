module

public import Novikov.Series.Basic -- shake: keep (exponent vectors and monomials)
public import Novikov.Series.Convolution -- shake: keep (convolution)
public import Novikov.Series.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Coordinate Frobenius on multivariable Novikov series

Scaling one exponent coordinate by `Λ > 0` induces `coordinateFrobeniusAddHom` on
series over an additive commutative monoid. It preserves convolution, giving the
semiring automorphism `coordinateFrobeniusRingEquiv`. Its inverse uses `1 / Λ`.

For `Λ > 1`, a nonzero coefficient off the fixed hyperplane cannot persist along the
whole scaling orbit. This argument only needs a zero in the coefficient type.

See `Novikov.Series.Frobenius.Substitute` for compatibility with changes of variables
and `Novikov.Series.Frobenius` for the one-variable specialization.
-/

@[expose] public section

namespace Novikov

/-- A real number greater than one is positive. -/
instance hΛ {Λ : ℝ} [hΛ1 : Fact (Λ > 1)] : Fact (Λ > 0) :=
  ⟨lt_trans zero_lt_one hΛ1.out⟩

/-- The reciprocal of a real number greater than one is positive. -/
instance hΛinv {Λ : ℝ} [hΛ1 : Fact (Λ > 1)] : Fact (1 / Λ > 0) :=
  ⟨one_div_pos.mpr (lt_trans zero_lt_one hΛ1.out)⟩

variable {Λ : ℝ} [hΛ : Fact (Λ > 0)]

section CoordinateScaling

/-! ## Scaling exponent vectors -/

variable {ι : Type*} [DecidableEq ι]

/-- Scale the `j`-th exponent by `1 / Λ`. This is the coefficient-level
function underlying Frobenius in one coordinate. -/
noncomputable def scaleCoordinate (j : ι) (d : ι → ↥(⊤ : AddSubgroup ℝ)) :
    ι → ↥(⊤ : AddSubgroup ℝ) :=
  fun i => if i = j then ⟨(d i : ℝ) / Λ, AddSubgroup.mem_top _⟩ else d i

lemma scaleCoordinate_one (j : ι) (d : ι → ↥(⊤ : AddSubgroup ℝ)) :
    scaleCoordinate (Λ := 1) j d = d := by
  ext i
  by_cases hij : i = j <;> simp [scaleCoordinate, hij]

lemma scaleCoordinate_scaleCoordinate {a b : ℝ} (j : ι)
    (d : ι → ↥(⊤ : AddSubgroup ℝ)) :
    scaleCoordinate (Λ := b) j (scaleCoordinate (Λ := a) j d) =
      scaleCoordinate (Λ := a * b) j d := by
  ext i
  by_cases hij : i = j <;> simp [scaleCoordinate, hij, div_div]

/-- Scaling one exponent coordinate by `1 / Λ` is an additive equivalence. -/
noncomputable def scaleCoordinateAddEquiv (j : ι) :
    (ι → ↥(⊤ : AddSubgroup ℝ)) ≃+ (ι → ↥(⊤ : AddSubgroup ℝ)) where
  toFun := scaleCoordinate (Λ := Λ) j
  invFun := scaleCoordinate (Λ := 1 / Λ) j
  left_inv d := by
    rw [scaleCoordinate_scaleCoordinate, mul_one_div_cancel hΛ.out.ne', scaleCoordinate_one]
  right_inv d := by
    rw [scaleCoordinate_scaleCoordinate, one_div_mul_cancel hΛ.out.ne', scaleCoordinate_one]
  map_add' d d' := by
    ext i
    by_cases hij : i = j <;> simp [scaleCoordinate, hij, add_div]

/-- Coordinate scaling preserves and reflects the zero exponent vector. -/
lemma scaleCoordinate_eq_zero_iff (j : ι) (d : ι → ↥(⊤ : AddSubgroup ℝ)) :
    scaleCoordinate (Λ := Λ) j d = 0 ↔ d = 0 :=
  (scaleCoordinateAddEquiv (Λ := Λ) j).map_eq_zero_iff

end CoordinateScaling

section CoordinateSeries

/-! ## Preservation of Novikov finiteness -/

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Zero A]

/-- The function underlying coordinate Frobenius on multivariable Novikov series. -/
noncomputable def coordinateFrobeniusFun (j : ι)
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A) :
    (ι → ↥(⊤ : AddSubgroup ℝ)) → A :=
  fun d => f (scaleCoordinate (Λ := Λ) j d)

/-- Coordinate Frobenius preserves the Novikov finiteness condition. -/
lemma isNovikovSeries_coordinateFrobenius (j : ι)
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A) :
    IsNovikovSeries (coordinateFrobeniusFun (Λ := Λ) j f) := by
  intro s hs C
  let s' : ι → ℝ := fun i => if i = j then s i * Λ else s i
  have hs' : ∀ i, 0 < s' i := by
    intro i
    dsimp only [s']
    split
    · exact mul_pos (hs i) hΛ.out
    · exact hs i
  have hinj : Function.Injective (scaleCoordinate (Λ := Λ) j) :=
    (scaleCoordinateAddEquiv (Λ := Λ) j).injective
  refine ((f.isNovikovSeries s' hs' C).preimage hinj.injOn).subset ?_
  rintro d ⟨hd, hlt⟩
  refine ⟨hd, lt_of_eq_of_lt (Finset.sum_congr rfl ?_) hlt⟩
  intro i _
  by_cases hij : i = j
  · simp [s', scaleCoordinate, hij, mul_assoc, mul_div_cancel₀ _ hΛ.out.ne']
  · simp [s', scaleCoordinate, hij]

end CoordinateSeries

section OrbitVanishing

/-! ## Vanishing along scaling orbits -/

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Zero A]

omit hΛ in
/-- Orbit vanishing principle.  If a multivariable Novikov series `g` satisfies
the implication `g (scaleCoordinate k d) = 0 → g d = 0`, then every coefficient
at an exponent whose `k`-th coordinate is nonzero vanishes: such an exponent
would otherwise generate an infinite orbit `(d k) / Λ^n` inside a fixed
half-space, contradicting Novikov finiteness. -/
lemma coordinateFrobenius_vanish_of_scale_preserves_nonzero [hΛ1 : Fact (Λ > 1)]
    (k : ι) {g : (ι → ↥(⊤ : AddSubgroup ℝ)) → A} (hg : IsNovikovSeries g)
    (h : ∀ d, g (scaleCoordinate (Λ := Λ) k d) = 0 → g d = 0)
    {d : ι → ↥(⊤ : AddSubgroup ℝ)} (hdk : d k ≠ 0) : g d = 0 := by
  by_contra hgd
  let orbit (n : ℕ) := scaleCoordinate (Λ := Λ ^ n) k d
  have hnonzero (n : ℕ) : g (orbit n) ≠ 0 := by
    induction n with
    | zero => simpa only [orbit, pow_zero, scaleCoordinate_one] using hgd
    | succ n ih =>
      simpa only [orbit, scaleCoordinate_scaleCoordinate, pow_succ] using mt (h (orbit n)) ih
  have hinj : Function.Injective orbit := by
    intro m n hmn
    have hdk' : (d k : ℝ) ≠ 0 := fun h0 => hdk (Subtype.ext h0)
    apply (pow_right_strictMono₀ hΛ1.out).injective
    simpa only [orbit, scaleCoordinate, ↓reduceIte, div_eq_mul_inv, mul_right_inj' hdk',
      inv_inj] using congrArg Subtype.val (congr_fun hmn k)
  -- Every coordinate of the orbit is bounded above by its original absolute value.
  apply Set.infinite_range_of_injective hinj
  refine (hg (fun _ => 1) (fun _ => zero_lt_one) ((∑ i, |(d i : ℝ)|) + 1)).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨hnonzero n, lt_of_le_of_lt (Finset.sum_le_sum ?_) (lt_add_one _)⟩
  intro i _
  simp only [one_mul, orbit, scaleCoordinate]
  split
  · have hpow : 1 ≤ Λ ^ n := one_le_pow₀ hΛ1.out.le
    exact (div_le_div_of_nonneg_right (le_abs_self _) (zero_le_one.trans hpow)).trans
      (div_le_self (abs_nonneg _) hpow)
  · exact le_abs_self _

omit hΛ in
/-- Coefficient-level fixed-point vanishing principle.  If a multivariable
Novikov series `g` is invariant under scaling the `k`-th exponent coordinate by
`1/Λ` (with `Λ > 1`), then every coefficient at an exponent whose `k`-th
coordinate is nonzero vanishes: such an exponent would otherwise generate an
infinite orbit `(d k) / Λ^n` inside a fixed half-space, contradicting Novikov
finiteness.  The one-variable case is `frobenius_fixed_points`. -/
lemma coordinateFrobenius_fixed_vanish [hΛ1 : Fact (Λ > 1)] (k : ι)
    {g : (ι → ↥(⊤ : AddSubgroup ℝ)) → A} (hg : IsNovikovSeries g)
    (hrel : ∀ d, g (scaleCoordinate (Λ := Λ) k d) = g d)
    {d : ι → ↥(⊤ : AddSubgroup ℝ)} (hdk : d k ≠ 0) : g d = 0 :=
  coordinateFrobenius_vanish_of_scale_preserves_nonzero (Λ := Λ) k hg
    (fun d hd => (hrel d).symm.trans hd) hdk

end OrbitVanishing

section CoordinateFrobenius

/-! ## Coordinate Frobenius and convolution -/

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid A]

/-- Coordinate Frobenius as an additive endomorphism. -/
noncomputable def coordinateFrobeniusAddHom (j : ι) :
    NovikovSeries (⊤ : AddSubgroup ℝ) ι A →+ NovikovSeries (⊤ : AddSubgroup ℝ) ι A where
  toFun f := ⟨coordinateFrobeniusFun (Λ := Λ) j f,
    isNovikovSeries_coordinateFrobenius (Λ := Λ) j f⟩
  map_zero' := NovikovSeries.ext fun _ => rfl
  map_add' _ _ := NovikovSeries.ext fun _ => rfl

@[simp]
lemma coordinateFrobeniusAddHom_apply (j : ι)
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A) (d : ι → ↥(⊤ : AddSubgroup ℝ)) :
    coordinateFrobeniusAddHom (Λ := Λ) j f d = f (scaleCoordinate (Λ := Λ) j d) :=
  rfl

lemma coordinateFrobeniusAddHom_monomial_zero (j : ι) (a : A) :
    coordinateFrobeniusAddHom (Λ := Λ) j (NovikovSeries.monomial a 0) =
      NovikovSeries.monomial a 0 := by
  ext d
  simp [scaleCoordinate_eq_zero_iff]

/-- Coordinate Frobenius preserves convolution for any biadditive map on coefficients. -/
lemma coordinateFrobeniusAddHom_convolution {A B C : Type*} [AddCommMonoid A]
    [AddCommMonoid B] [AddCommMonoid C] (j : ι)
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A)
    (g : NovikovSeries (⊤ : AddSubgroup ℝ) ι B) (α : A →+ B →+ C) :
    coordinateFrobeniusAddHom (Λ := Λ) j (NovikovSeries.convolution f g α) =
      NovikovSeries.convolution (coordinateFrobeniusAddHom (Λ := Λ) j f)
        (coordinateFrobeniusAddHom (Λ := Λ) j g) α := by
  let e := scaleCoordinateAddEquiv (Λ := Λ) j
  ext d
  symm
  refine Finset.sum_equiv (Equiv.prodCongr e.toEquiv e.toEquiv) ?_ (fun _ _ => rfl)
  intro p
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Equiv.prodCongr_apply]
  change (_ ∧ _ ∧ _) ↔ (e p.1 + e p.2 = e d ∧ _ ∧ _)
  rw [← map_add, e.injective.eq_iff]
  rfl

section Ring

/-! ## Coordinate Frobenius as a ring endomorphism -/

variable {R : Type*} [Semiring R]

lemma coordinateFrobenius_mul (j : ι)
    (f g : NovikovSeries (⊤ : AddSubgroup ℝ) ι R) :
    coordinateFrobeniusAddHom (Λ := Λ) j (f * g) =
      coordinateFrobeniusAddHom (Λ := Λ) j f * coordinateFrobeniusAddHom (Λ := Λ) j g :=
  coordinateFrobeniusAddHom_convolution (Λ := Λ) j f g AddMonoidHom.mul

/-- Coordinate Frobenius as a ring endomorphism. -/
noncomputable def coordinateFrobeniusRingHom (j : ι) :
    NovikovSeries (⊤ : AddSubgroup ℝ) ι R →+* NovikovSeries (⊤ : AddSubgroup ℝ) ι R :=
  { coordinateFrobeniusAddHom (Λ := Λ) j with
    map_one' := by
      exact coordinateFrobeniusAddHom_monomial_zero (Λ := Λ) j (1 : R)
    map_mul' := coordinateFrobenius_mul (Λ := Λ) j }

@[simp]
lemma coordinateFrobeniusRingHom_apply (j : ι)
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι R) (d : ι → ↥(⊤ : AddSubgroup ℝ)) :
    coordinateFrobeniusRingHom (Λ := Λ) j f d = f (scaleCoordinate (Λ := Λ) j d) :=
  rfl

/-- The inverse coordinate Frobenius, obtained by replacing `Λ` with `1 / Λ`. -/
noncomputable def coordinateFrobeniusRingHomInv (j : ι) :
    NovikovSeries (⊤ : AddSubgroup ℝ) ι R →+* NovikovSeries (⊤ : AddSubgroup ℝ) ι R :=
  letI : Fact (1 / Λ > 0) := ⟨one_div_pos.mpr hΛ.out⟩
  coordinateFrobeniusRingHom (Λ := 1 / Λ) (R := R) j

/-- Coordinate Frobenius and its inverse form an inverse pair of ring homomorphisms. -/
noncomputable instance coordinateFrobeniusRingHom_invPair (j : ι) :
    RingHomInvPair (coordinateFrobeniusRingHom (Λ := Λ) (R := R) j)
      (coordinateFrobeniusRingHomInv (Λ := Λ) (R := R) j) where
  comp_eq := by
    ext f d
    exact congrArg f.coeff ((scaleCoordinateAddEquiv (Λ := Λ) j).apply_symm_apply d)
  comp_eq₂ := by
    ext f d
    exact congrArg f.coeff ((scaleCoordinateAddEquiv (Λ := Λ) j).symm_apply_apply d)

noncomputable instance coordinateFrobeniusRingHom_invPair_symm (j : ι) :
    RingHomInvPair (coordinateFrobeniusRingHomInv (Λ := Λ) (R := R) j)
      (coordinateFrobeniusRingHom (Λ := Λ) (R := R) j) :=
  RingHomInvPair.symm _ _

/-- Coordinate Frobenius bundled with its inverse as a ring equivalence. -/
noncomputable def coordinateFrobeniusRingEquiv (j : ι) :
    NovikovSeries (⊤ : AddSubgroup ℝ) ι R ≃+*
      NovikovSeries (⊤ : AddSubgroup ℝ) ι R :=
  RingHomInvPair.toRingEquiv
    (coordinateFrobeniusRingHom (Λ := Λ) (R := R) j)
    (coordinateFrobeniusRingHomInv (Λ := Λ) (R := R) j)

@[simp]
lemma coordinateFrobeniusRingEquiv_toRingHom (j : ι) :
    (↑(coordinateFrobeniusRingEquiv (Λ := Λ) (R := R) j) :
      NovikovSeries (⊤ : AddSubgroup ℝ) ι R →+*
        NovikovSeries (⊤ : AddSubgroup ℝ) ι R) =
      coordinateFrobeniusRingHom (Λ := Λ) (R := R) j := rfl

@[simp]
lemma coordinateFrobeniusRingEquiv_symm_toRingHom (j : ι) :
    (↑(coordinateFrobeniusRingEquiv (Λ := Λ) (R := R) j).symm :
      NovikovSeries (⊤ : AddSubgroup ℝ) ι R →+*
        NovikovSeries (⊤ : AddSubgroup ℝ) ι R) =
      coordinateFrobeniusRingHomInv (Λ := Λ) (R := R) j := rfl

@[simp]
lemma coordinateFrobeniusRingEquiv_apply (j : ι)
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι R) :
    coordinateFrobeniusRingEquiv (Λ := Λ) (R := R) j f =
      coordinateFrobeniusRingHom (Λ := Λ) (R := R) j f := rfl

@[simp]
lemma coordinateFrobeniusRingEquiv_symm_apply (j : ι)
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι R) :
    (coordinateFrobeniusRingEquiv (Λ := Λ) (R := R) j).symm f =
      coordinateFrobeniusRingHomInv (Λ := Λ) (R := R) j f := rfl

end Ring

end CoordinateFrobenius

end Novikov
