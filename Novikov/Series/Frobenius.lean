module

public import Novikov.Series.Basic -- shake: keep (exponent vectors and monomials)
public import Novikov.Series.Convolution -- shake: keep (convolution)
public import Novikov.Series.Frobenius.Coordinate
public import Novikov.Series.Map -- shake: keep (coefficientwise maps)
public import Novikov.Series.OneVar -- shake: keep (filtration topology)
public import Novikov.Series.OneVar.Basic -- shake: keep (coefficients and leading terms)
public import Novikov.Series.OneVar.Filtration -- shake: keep (filtration depths)
public import Novikov.Series.OneVar.Truncation
public import Novikov.Series.Ring -- shake: keep (series semiring)
import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Frobenius on one-variable Novikov series

The maps `frobenius` and `frobeniusRingHom` specialize the coordinate Frobenius of
`Novikov.Series.Frobenius.Coordinate` to the unique coordinate of `Unit`. Composition
multiplies the scaling factors. Frobenius scales the least exponent and truncation cutoffs
and preserves the leading coefficient. When `Λ > 1`, its iterates take positive series
to zero in the filtration topology.
-/

@[expose] public section

open Filter Topology

namespace Novikov

variable {Λ : ℝ} [hΛ : Fact (Λ > 0)]

section OneVariable

/-! ## One-variable Frobenius -/

variable {A : Type*}

/-- The coefficient function underlying one-variable Frobenius. Positivity of `Λ` is needed
for `isNovikovSeries_frobenius`, not for this specialization of `coordinateFrobeniusFun`. -/
noncomputable def frobeniusFun [Zero A] (Λ : ℝ) (f : RealNovikovSeries A) :
    (Unit → ↥(⊤ : AddSubgroup ℝ)) → A :=
  coordinateFrobeniusFun (Λ := Λ) () f

/-- The one-variable Frobenius preserves the Novikov finiteness condition. -/
lemma isNovikovSeries_frobenius [Zero A] (f : RealNovikovSeries A) :
    IsNovikovSeries (frobeniusFun Λ f) :=
  isNovikovSeries_coordinateFrobenius (Λ := Λ) () f

variable [AddCommMonoid A]

/-- The Frobenius endomorphism on one-variable real Novikov series. -/
noncomputable def frobenius (Λ : ℝ) [Fact (Λ > 0)] :
    RealNovikovSeries A →+ RealNovikovSeries A :=
  coordinateFrobeniusAddHom (Λ := Λ) ()

@[simp]
lemma frobenius_apply_val (f : RealNovikovSeries A) (d : Unit → ↥(⊤ : AddSubgroup ℝ)) :
    (frobenius Λ f) d = f (fun _ => ⟨(d () : ℝ) / Λ, AddSubgroup.mem_top _⟩) := by
  change f (scaleCoordinate (Λ := Λ) () d) = f (fun _ => ⟨(d () : ℝ) / Λ, AddSubgroup.mem_top _⟩)
  apply congrArg f
  ext x
  cases x
  simp [scaleCoordinate]

/-- Scaling exponents by one gives the identity endomorphism. -/
@[simp]
lemma frobenius_one : @frobenius A _ 1 ⟨zero_lt_one⟩ = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun f => NovikovSeries.ext fun d =>
    congrArg f.coeff (scaleCoordinate_one () d)

/-- Composing Frobenius endomorphisms multiplies their scaling factors. -/
lemma frobenius_comp {a b : ℝ} [ha : Fact (a > 0)] [hb : Fact (b > 0)] :
    (frobenius a : RealNovikovSeries A →+ RealNovikovSeries A).comp (frobenius b) =
      @frobenius A _ (a * b) ⟨mul_pos ha.out hb.out⟩ :=
  AddMonoidHom.ext fun f => NovikovSeries.ext fun d =>
    congrArg f.coeff (scaleCoordinate_scaleCoordinate (a := a) (b := b) () d)

/-- Iteration of the Frobenius map: `(F^k s).coeff d = s.coeff (d / Λ^k)`. -/
lemma frobenius_iterate_val {M₀ : Type*} [AddCommMonoid M₀]
    (s : RealNovikovSeries M₀) (k : ℕ)
    (d : Unit → (⊤ : AddSubgroup ℝ)) :
    (frobenius Λ)^[k] s d = s (fun _ : Unit => ⟨(d () : ℝ) / Λ ^ k, AddSubgroup.mem_top _⟩) := by
  induction k generalizing d with
  | zero => simp [Function.iterate_zero_apply, pow_zero, div_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', frobenius_apply_val, ih]
    apply congrArg s.coeff
    funext i
    exact Subtype.ext (by simp only [div_div, pow_succ'])

/-- The `k`-fold Frobenius is Frobenius with scaling factor `Λ^k`. -/
lemma frobenius_iterate_eq (k : ℕ) :
    (frobenius Λ : RealNovikovSeries A →+ RealNovikovSeries A)^[k] =
      ⇑(@frobenius A _ (Λ ^ k) ⟨pow_pos hΛ.out k⟩) := by
  let : Fact (Λ ^ k > 0) := ⟨pow_pos hΛ.out k⟩
  funext f
  exact NovikovSeries.ext fun d =>
    (frobenius_iterate_val f k d).trans (frobenius_apply_val f d).symm

lemma frobenius_monomial (a : A) (d : Unit → ↥(⊤ : AddSubgroup ℝ)) :
    frobenius Λ (NovikovSeries.monomial a d) =
      NovikovSeries.monomial a (fun _ => ⟨(d () : ℝ) * Λ, AddSubgroup.mem_top _⟩) := by
  let e := scaleCoordinateAddEquiv (Λ := Λ) ()
  have hinv : e.symm d = fun _ => ⟨(d () : ℝ) * Λ, AddSubgroup.mem_top _⟩ := by
    change scaleCoordinate (Λ := 1 / Λ) () d = _
    ext i
    cases i
    simp [scaleCoordinate]
  rw [← hinv]
  refine NovikovSeries.ext fun d' => ?_
  change NovikovSeries.monomial a d (e d') = _
  simp only [NovikovSeries.coeff_monomial, e.eq_symm_apply]

/-- The Frobenius endomorphism preserves the degree-0 coefficient. -/
lemma frobenius_apply_zero (f : RealNovikovSeries A) :
    (frobenius Λ f) 0 = f 0 :=
  congrArg f.coeff (scaleCoordinateAddEquiv (Λ := Λ) ()).map_zero

namespace RealNovikovSeries

open OneVarNovikovSeries

/-- The coefficient at `d` after Frobenius is the original coefficient at `d / Λ`. -/
@[simp]
lemma coefficient_frobenius (f : RealNovikovSeries A) (d : ↥(⊤ : AddSubgroup ℝ)) :
    OneVarNovikovSeries.coefficient (frobenius Λ f) d =
      OneVarNovikovSeries.coefficient f ⟨(d : ℝ) / Λ, AddSubgroup.mem_top _⟩ :=
  frobenius_apply_val f (oneVarExponent d)

/-- Frobenius scales the least supported exponent by `Λ`, also for the zero series. -/
@[simp]
lemma minExponent_frobenius (f : RealNovikovSeries A) :
    ((frobenius Λ f).minExponent : ℝ) = Λ * (f.minExponent : ℝ) := by
  by_cases hf : f = 0
  · simp [hf]
  let m : (⊤ : AddSubgroup ℝ) := ⟨Λ * (f.minExponent : ℝ), AddSubgroup.mem_top _⟩
  have hm : m ∈ (frobenius Λ f).support := by
    rw [mem_support, coefficient_frobenius]
    change OneVarNovikovSeries.coefficient f ⟨Λ * (f.minExponent : ℝ) / Λ, _⟩ ≠ 0
    rw [mul_div_cancel_left₀ _ hΛ.out.ne']
    exact f.leadingCoeff_ne_zero hf
  have hleast : IsLeast (frobenius Λ f).support m := by
    refine ⟨hm, fun d hd => ?_⟩
    change Λ * (f.minExponent : ℝ) ≤ (d : ℝ)
    apply (le_div_iff₀' hΛ.out).mp
    have hd' : (⟨(d : ℝ) / Λ, AddSubgroup.mem_top _⟩ : (⊤ : AddSubgroup ℝ)) ∈ f.support := by
      simpa only [mem_support, coefficient_frobenius] using hd
    exact minExponent_le hd'
  have hne : frobenius Λ f ≠ 0 := support_nonempty.mp ⟨m, hm⟩
  exact congrArg Subtype.val ((isLeast_minExponent hne).unique hleast)

/-- Frobenius preserves the leading coefficient. -/
@[simp]
lemma leadingCoeff_frobenius (f : RealNovikovSeries A) :
    (frobenius Λ f).leadingCoeff = f.leadingCoeff := by
  rw [← coefficient_minExponent, coefficient_frobenius]
  rw [minExponent_frobenius, mul_div_cancel_left₀ _ hΛ.out.ne']
  rfl

/-- Frobenius sends a truncation at `D` to the truncation at the scaled cutoff `Λ * D`. -/
lemma frobenius_truncLT (D : ℝ) (f : RealNovikovSeries A) :
    frobenius Λ (truncLT D f) = truncLT (Λ * D) (frobenius Λ f) := by
  apply OneVarNovikovSeries.ext
  intro d
  simp only [coefficient_frobenius, coefficient_truncLT, div_lt_iff₀' hΛ.out]

/-- Frobenius preserves the constant coefficient. -/
@[simp]
lemma constantCoeff_frobenius (f : RealNovikovSeries A) :
    OneVarNovikovSeries.constantCoeff (frobenius Λ f) =
      OneVarNovikovSeries.constantCoeff f := by
  change (frobenius Λ f) 0 = f 0
  exact frobenius_apply_zero f

end RealNovikovSeries

/-- Iterating the Frobenius endomorphism preserves the degree-0 coefficient. -/
lemma frobenius_iterate_apply_zero (f : RealNovikovSeries A) (k : ℕ) :
    (frobenius Λ)^[k] f 0 = f 0 := by
  rw [frobenius_iterate_val]
  congr 1
  ext u
  simp

/-- The Frobenius iterated `k` times scales the exponent of a monomial `t^d`
to `t^{Λ^k * d}`. -/
lemma frobenius_iterate_monomial_one [One A] (d : ℝ) (k : ℕ) :
    (Novikov.frobenius Λ)^[k]
        (NovikovSeries.monomial (1 : A) (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩)) =
      NovikovSeries.monomial (1 : A) (fun _ : Unit => ⟨Λ ^ k * d, AddSubgroup.mem_top _⟩) := by
  let : Fact (Λ ^ k > 0) := ⟨pow_pos hΛ.out k⟩
  rw [frobenius_iterate_eq, frobenius_monomial]
  simp only [mul_comm d]

variable {B : Type*} [AddCommMonoid B]

/-- The one-variable Frobenius commutes with applying an additive map to
coefficients. -/
lemma frobenius_comp_map (g : A →+ B) (f : RealNovikovSeries A) :
    frobenius Λ (Novikov.map g f) = Novikov.map g (frobenius Λ f) := rfl

/-- If `Λ > 1`, the fixed points of the one-variable Frobenius are exactly the
constant Novikov series. -/
lemma frobenius_fixed_points {Λ : ℝ} [hΛ1 : Fact (Λ > 1)] (f : RealNovikovSeries A) :
    frobenius Λ f = f ↔ ∃ a : A, f = NovikovSeries.monomial a 0 := by
  constructor
  · intro h
    refine ⟨f 0, NovikovSeries.ext fun d => ?_⟩
    by_cases hd : d = 0
    · rw [hd, NovikovSeries.coeff_monomial, ite_eq_left rfl]
    · -- `frobenius Λ f = f` is the fixed-point relation for the `()`-coordinate;
      -- the coefficient at any `d` with `d () ≠ 0` vanishes.
      have hrel : ∀ e, f.coeff (scaleCoordinate (Λ := Λ) () e) = f.coeff e :=
        DFunLike.congr_fun h
      have hd' : d () ≠ 0 := fun h0 => hd (funext fun _ => h0)
      have hfd : f d = 0 := coordinateFrobenius_fixed_vanish () f.isNovikovSeries hrel hd'
      rw [NovikovSeries.coeff_monomial, ite_eq_right hd, hfd]
  · rintro ⟨a, rfl⟩
    exact coordinateFrobeniusAddHom_monomial_zero (Λ := Λ) () a

/-- One-variable Frobenius preserves convolution for any biadditive map on coefficients. -/
lemma frobenius_convolution {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] (f : RealNovikovSeries A) (g : RealNovikovSeries B) (α : A →+ B →+ C) :
    frobenius Λ (NovikovSeries.convolution f g α) =
      NovikovSeries.convolution (frobenius Λ f) (frobenius Λ g) α :=
  coordinateFrobeniusAddHom_convolution (Λ := Λ) () f g α

end OneVariable

section OneVariableRing

/-! ## One-variable Frobenius as a ring endomorphism -/

variable {A : Type*} [Semiring A]

lemma frobenius_mul (f g : RealNovikovSeries A) :
    frobenius Λ (f * g) = frobenius Λ f * frobenius Λ g :=
  frobenius_convolution f g AddMonoidHom.mul

/-- The Frobenius ring homomorphism on one-variable real Novikov series, as the
`Unit`-coordinate specialization of `coordinateFrobeniusRingHom`. -/
noncomputable def frobeniusRingHom : RealNovikovSeries A →+* RealNovikovSeries A :=
  coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := Unit) ()

/-- The `Unit`-coordinate Frobenius ring homomorphism is the one-variable
Frobenius ring homomorphism. -/
lemma coordinateFrobeniusRingHom_unit_eq :
    coordinateFrobeniusRingHom (Λ := Λ) (R := A) (ι := Unit) () =
      frobeniusRingHom (Λ := Λ) (A := A) :=
  rfl

/-- The inverse of the one-variable Frobenius ring homomorphism. -/
noncomputable def frobeniusRingHomInv : RealNovikovSeries A →+* RealNovikovSeries A :=
  coordinateFrobeniusRingHomInv (Λ := Λ) (R := A) (ι := Unit) ()

/-- The one-variable Frobenius bundled with its inverse as a ring equivalence. -/
noncomputable def frobeniusRingEquiv :
    RealNovikovSeries A ≃+* RealNovikovSeries A :=
  coordinateFrobeniusRingEquiv (Λ := Λ) (R := A) (ι := Unit) ()

@[simp]
lemma frobeniusRingEquiv_toRingHom :
    (↑(frobeniusRingEquiv (Λ := Λ) (A := A)) :
      RealNovikovSeries A →+* RealNovikovSeries A) =
      frobeniusRingHom (Λ := Λ) (A := A) := rfl

@[simp]
lemma frobeniusRingEquiv_symm_toRingHom :
    (↑(frobeniusRingEquiv (Λ := Λ) (A := A)).symm :
      RealNovikovSeries A →+* RealNovikovSeries A) =
      frobeniusRingHomInv (Λ := Λ) (A := A) := rfl

@[simp]
lemma frobeniusRingEquiv_apply (f : RealNovikovSeries A) :
    frobeniusRingEquiv (Λ := Λ) (A := A) f =
      frobeniusRingHom (Λ := Λ) (A := A) f := rfl

@[simp]
lemma frobeniusRingEquiv_symm_apply (f : RealNovikovSeries A) :
    (frobeniusRingEquiv (Λ := Λ) (A := A)).symm f =
      frobeniusRingHomInv (Λ := Λ) (A := A) f := rfl

noncomputable instance frobeniusRingHom_invPair :
    RingHomInvPair (frobeniusRingHom (Λ := Λ) (A := A))
      (frobeniusRingHomInv (Λ := Λ) (A := A)) := by
  let e := frobeniusRingEquiv (Λ := Λ) (A := A)
  change RingHomInvPair e.toRingHom e.symm.toRingHom
  exact RingHomInvPair.of_ringEquiv e

noncomputable instance frobeniusRingHom_invPair_symm :
    RingHomInvPair (frobeniusRingHomInv (Λ := Λ) (A := A))
      (frobeniusRingHom (Λ := Λ) (A := A)) := by
  let e := frobeniusRingEquiv (Λ := Λ) (A := A)
  change RingHomInvPair e.symm.toRingHom e.toRingHom
  exact RingHomInvPair.of_ringEquiv_symm e

/-- The Frobenius ring homomorphism preserves the degree-0 coefficient. -/
lemma frobeniusRingHom_apply_zero (f : RealNovikovSeries A) :
    (frobeniusRingHom (Λ := Λ) (A := A)) f 0 = f 0 :=
  frobenius_apply_zero f

namespace RealNovikovSeries

/-- The bundled Frobenius ring homomorphism preserves the constant coefficient. -/
@[simp]
lemma constantCoeff_frobeniusRingHom (f : RealNovikovSeries A) :
    OneVarNovikovSeries.constantCoeff
        (frobeniusRingHom (Λ := Λ) (A := A) f) =
      OneVarNovikovSeries.constantCoeff f := by
  change (frobenius Λ f) 0 = f 0
  exact frobenius_apply_zero f

end RealNovikovSeries

/-- Iterating the Frobenius ring homomorphism preserves the degree-0 coefficient. -/
lemma frobeniusRingHom_iterate_apply_zero (f : RealNovikovSeries A) (k : ℕ) :
    (frobeniusRingHom (Λ := Λ) (A := A))^[k] f 0 = f 0 :=
  frobenius_iterate_apply_zero f k

end OneVariableRing

section OneVariableAlgebra

/-! ## One-variable Frobenius as an algebra endomorphism -/

variable {A : Type*} [CommSemiring A]

lemma frobenius_algebraMap (a : A) :
    frobeniusRingHom (Λ := Λ) (algebraMap A (RealNovikovSeries A) a) =
      algebraMap A (RealNovikovSeries A) a :=
  coordinateFrobeniusAddHom_monomial_zero (Λ := Λ) () a

/-- The Frobenius endomorphism on one-variable real Novikov series as an algebra homomorphism. -/
noncomputable def frobeniusAlgHom : RealNovikovSeries A →ₐ[A] RealNovikovSeries A where
  toRingHom := frobeniusRingHom (Λ := Λ)
  commutes' := frobenius_algebraMap

end OneVariableAlgebra

section OneVariableTopology

/-! ## Filtration and continuity in one variable -/

variable {A : Type*}

/-- The Frobenius endomorphism scales the filtration by `Λ`. -/
lemma frobenius_filtration [AddCommGroup A] (f : RealNovikovSeries A) (D : ℝ)
    (hf : f ∈ filtration (⊤ : AddSubgroup ℝ) A D) :
    frobenius Λ f ∈ filtration (⊤ : AddSubgroup ℝ) A (Λ * D) := by
  intro d hd
  rw [frobenius_apply_val]
  apply hf
  exact (div_lt_iff₀' hΛ.out).mpr hd

/-- Iterating the Frobenius `k` times scales the filtration by `Λ^k`. -/
lemma frobenius_iterate_filtration [AddCommGroup A] (f : RealNovikovSeries A) (D : ℝ)
    (hf : f ∈ filtration (⊤ : AddSubgroup ℝ) A D) (k : ℕ) :
    (frobenius Λ)^[k] f ∈ filtration (⊤ : AddSubgroup ℝ) A (Λ ^ k * D) := by
  intro d hd
  rw [frobenius_iterate_val]
  exact hf _ ((div_lt_iff₀' (pow_pos hΛ.out k)).mpr hd)

/-- Iterating the Frobenius ring homomorphism `k` times scales the filtration by `Λ^k`. -/
lemma frobeniusRingHom_iterate_filtration [Ring A] (f : RealNovikovSeries A) (D : ℝ)
    (hf : f ∈ filtration (⊤ : AddSubgroup ℝ) A D) (k : ℕ) :
    (frobeniusRingHom (Λ := Λ) (A := A))^[k] f ∈
      filtration (⊤ : AddSubgroup ℝ) A (Λ ^ k * D) :=
  frobenius_iterate_filtration (Λ := Λ) f D hf k

/-- The one-variable Frobenius is continuous for the filtration topology. -/
lemma frobenius_continuous [AddCommGroup A] :
    Continuous (frobenius Λ : RealNovikovSeries A → RealNovikovSeries A) := by
  apply continuous_of_continuousAt_zero
  let FB := filtrationBasis (⊤ : AddSubgroup ℝ) A
  rw [ContinuousAt, map_zero, FB.nhds_zero_hasBasis.tendsto_iff FB.nhds_zero_hasBasis]
  intro V ⟨D, hV⟩
  subst hV
  refine ⟨filtration (⊤ : AddSubgroup ℝ) A (D / Λ), ⟨D / Λ, rfl⟩, ?_⟩
  intro f hf
  have h := frobenius_filtration (Λ := Λ) f (D / Λ) hf
  rwa [mul_div_cancel₀ _ hΛ.out.ne'] at h

/-- When `Λ > 1`, iterates of Frobenius on a positive series converge to zero. -/
lemma frobenius_iterate_tendsto_zero {Λ : ℝ} [hΛ1 : Fact (Λ > 1)] [AddCommGroup A]
    (s : RealNovikovSeries A) (hs : s.IsPositive) :
    Tendsto (fun k => (frobenius Λ)^[k] s) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hfil⟩ := OneVarNovikovSeries.isPositive_iff_exists_mem_filtration.mp hs
  have hgrowth : Tendsto (fun k : ℕ => Λ ^ k * ε) atTop atTop :=
    Tendsto.atTop_mul_const hε (tendsto_pow_atTop_atTop_of_one_lt hΛ1.out)
  rw [OneVarNovikovSeries.hasBasis_nhds_zero.tendsto_right_iff]
  intro D _
  exact (hgrowth.eventually_ge_atTop D).mono fun k hk =>
    filtration_antitone hk (frobenius_iterate_filtration s ε hfil k)

/-- For `Λ > 1`, iterates of Frobenius on a series in filtration zero converge to the
constant series with the same degree-zero coefficient. -/
lemma frobenius_iterate_tendsto_const {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
    {M₀ : Type*} [AddCommGroup M₀]
    (s : RealNovikovSeries M₀) (h_filt : s ∈ filtration (⊤ : AddSubgroup ℝ) M₀ 0) :
    Tendsto (fun k => (frobenius Λ)^[k] s) atTop
      (𝓝 (NovikovSeries.monomial (s.coeff 0) 0)) := by
  let c : RealNovikovSeries M₀ := OneVarNovikovSeries.monomial (s.coeff 0) 0
  have hpos : (s - c).IsPositive := by
    rw [OneVarNovikovSeries.isPositive_iff]
    refine ⟨(filtration _ _ _).sub_mem h_filt ?_, ?_⟩
    · exact OneVarNovikovSeries.monomial_mem_filtration (s.coeff 0) 0
    · change OneVarNovikovSeries.coefficient
        (s - OneVarNovikovSeries.monomial (s.coeff 0) 0) 0 = 0
      rw [OneVarNovikovSeries.coefficient_sub, OneVarNovikovSeries.coefficient_monomial,
        ite_eq_left rfl, sub_eq_zero]
      rfl
  have hfix : frobenius Λ c = c := coordinateFrobeniusAddHom_monomial_zero () (s.coeff 0)
  have h := frobenius_iterate_tendsto_zero (Λ := Λ) (s - c) hpos
  simp only [iterate_map_sub, Function.iterate_fixed hfix] at h
  change Tendsto _ _ (𝓝 c)
  rwa [← tendsto_sub_const_iff c, sub_self]

end OneVariableTopology

end Novikov
