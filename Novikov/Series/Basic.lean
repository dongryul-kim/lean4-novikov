module

public import Novikov.Series.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Unique
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Novikov series

A `NovikovSeries Γ ι A` bundles a coefficient function with Novikov finiteness of its
support. Only a zero in `A` is needed to speak of support. We write `f d` for `f.coeff d`.

Addition and scalar multiplication are coefficientwise, so the exponent set need not be
closed under addition. Convolution is defined separately in `Novikov.Series.Convolution`.
-/

@[expose] public section

namespace Novikov

variable {ι A : Type*} [Fintype ι]
variable {S : Type*} [SetLike S ℝ] {Γ : S}

/-- A coefficient function is a Novikov series if its support has Novikov finiteness. -/
def IsNovikovSeries [Zero A] (f : (ι → Γ) → A) : Prop :=
  IsNovikovFinite (Function.support f)

/-- Novikov series with coefficients in `A` and exponent vectors in `ι → Γ`. -/
structure NovikovSeries (Γ : S) (ι A : Type*) [Fintype ι] [Zero A] where
  /-- The coefficient at each exponent vector. -/
  coeff : (ι → Γ) → A
  /-- Only finitely many supported exponents lie below each positive-weight cutoff. -/
  isNovikovFinite_support : IsNovikovFinite (Function.support coeff)

section Zero

variable [Zero A]

lemma IsNovikovSeries.monomial (a : A) (d₀ : ι → Γ) :
    IsNovikovSeries (fun d : ι → Γ => if d = d₀ then a else 0) := by
  intro s hs C
  refine (Set.finite_singleton d₀).subset ?_
  rintro d ⟨hd, -⟩
  exact of_not_not fun h => hd (ite_eq_right h)

lemma IsNovikovSeries.of_support_subset {B : Type*} [Zero B]
    {f : (ι → Γ) → A} {g : (ι → Γ) → B} (hg : IsNovikovSeries g)
    (h_sub : ∀ d, f d ≠ 0 → g d ≠ 0) : IsNovikovSeries f :=
  hg.subset h_sub

lemma IsNovikovSeries.zero : IsNovikovSeries (0 : (ι → Γ) → A) := by
  rw [IsNovikovSeries, Function.support_zero]
  exact IsNovikovFinite.empty

namespace NovikovSeries

@[macro_inline]
instance : FunLike (NovikovSeries Γ ι A) (ι → Γ) A :=
  ⟨coeff, by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl⟩

theorem coeff_injective : Function.Injective (coeff (Γ := Γ) (ι := ι) (A := A)) :=
  DFunLike.coe_injective

@[ext]
lemma ext {f g : NovikovSeries Γ ι A} (h : ∀ d, f d = g d) : f = g :=
  DFunLike.ext _ _ h

@[simp]
lemma coe_mk (f : (ι → Γ) → A) (hf : IsNovikovSeries f) :
    ⇑(⟨f, hf⟩ : NovikovSeries Γ ι A) = f := rfl

@[simp]
lemma coeff_apply (f : NovikovSeries Γ ι A) (d : ι → Γ) : f.coeff d = f d := rfl

/-- The set of exponent vectors at which `f` has a nonzero coefficient. -/
def support (f : NovikovSeries Γ ι A) : Set (ι → Γ) := Function.support f.coeff

@[simp]
lemma mem_support (f : NovikovSeries Γ ι A) (d : ι → Γ) :
    d ∈ f.support ↔ f d ≠ 0 := Function.mem_support

lemma isNovikovSeries (f : NovikovSeries Γ ι A) : IsNovikovSeries f :=
  f.isNovikovFinite_support

instance : Zero (NovikovSeries Γ ι A) := ⟨⟨0, IsNovikovSeries.zero⟩⟩

@[simp]
lemma coeff_zero (d : ι → Γ) : (0 : NovikovSeries Γ ι A) d = 0 := rfl

@[simp]
lemma support_zero : (0 : NovikovSeries Γ ι A).support = ∅ := Function.support_zero

/-- The monomial with coefficient `a` at `d₀` and zero elsewhere. -/
noncomputable def monomial (a : A) (d₀ : ι → Γ) : NovikovSeries Γ ι A :=
  ⟨fun d => if d = d₀ then a else 0, IsNovikovSeries.monomial a d₀⟩

@[simp]
lemma coeff_monomial (a : A) (d₀ d : ι → Γ) :
    monomial a d₀ d = if d = d₀ then a else 0 := rfl

lemma monomial_injective (d : ι → Γ) :
    Function.Injective (fun a : A => monomial a d) := by
  intro a b h
  simpa using DFunLike.congr_fun h d

@[simp]
lemma monomial_zero (d : ι → Γ) : monomial (0 : A) d = 0 := by
  ext
  simp

@[simp]
lemma monomial_eq_zero_iff {a : A} {d : ι → Γ} : monomial a d = 0 ↔ a = 0 := by
  rw [← monomial_zero d, (monomial_injective d).eq_iff]

lemma support_monomial_subset (a : A) (d : ι → Γ) : (monomial a d).support ⊆ {d} := by
  intro e he
  exact of_not_not fun h => he (ite_eq_right h)

@[simp]
lemma support_monomial_of_ne_zero {a : A} (ha : a ≠ 0) (d : ι → Γ) :
    (monomial a d).support = {d} :=
  Set.Subset.antisymm (support_monomial_subset a d) (Set.singleton_subset_iff.mpr (by simp [ha]))

instance [Subsingleton A] : Subsingleton (NovikovSeries Γ ι A) :=
  coeff_injective.subsingleton

instance [Finite Γ] [Finite A] : Finite (NovikovSeries Γ ι A) :=
  Finite.of_injective coeff coeff_injective

instance [Nontrivial A] [Nonempty (ι → Γ)] : Nontrivial (NovikovSeries Γ ι A) :=
  (monomial_injective (A := A) (Classical.arbitrary (ι → Γ))).nontrivial

end NovikovSeries

end Zero

lemma IsNovikovSeries.apply {ι' : Type*} {M : ι' → Type*} [∀ j, Zero (M j)]
    {f : (ι → Γ) → (∀ j, M j)} (hf : IsNovikovSeries f) (j : ι') :
    IsNovikovSeries (fun d => f d j) :=
  hf.subset (Function.support_comp_subset (g := fun x : ∀ i, M i => x j) rfl f)

lemma IsNovikovSeries.of_apply {ι' : Type*} [Finite ι'] {M : ι' → Type*}
    [∀ j, Zero (M j)] {f : ∀ j, (ι → Γ) → M j} (hf : ∀ j, IsNovikovSeries (f j)) :
    IsNovikovSeries (fun d j => f j d) := by
  refine (IsNovikovFinite.iUnion hf).subset ?_
  intro d hd
  by_contra h
  exact hd (funext fun j => not_ne_iff.mp fun hj => h (Set.mem_iUnion.mpr ⟨j, hj⟩))

lemma IsNovikovSeries.add [AddZeroClass A] {f g : (ι → Γ) → A}
    (hf : IsNovikovSeries f) (hg : IsNovikovSeries g) : IsNovikovSeries (f + g) :=
  (hf.union hg).subset (Function.support_add f g)

lemma IsNovikovSeries.neg [SubtractionMonoid A] {f : (ι → Γ) → A} (hf : IsNovikovSeries f) :
    IsNovikovSeries (-f) :=
  hf.subset (Function.support_neg f).subset

lemma IsNovikovSeries.sub [SubtractionMonoid A] {f g : (ι → Γ) → A}
    (hf : IsNovikovSeries f) (hg : IsNovikovSeries g) : IsNovikovSeries (f - g) :=
  (hf.union hg).subset (Function.support_sub f g)

lemma IsNovikovSeries.smul {R : Type*} [Zero A] [SMulZeroClass R A] (r : R)
    {f : (ι → Γ) → A} (hf : IsNovikovSeries f) : IsNovikovSeries (r • f) :=
  hf.subset (Function.support_const_smul_subset r f)

namespace NovikovSeries

instance [AddZeroClass A] : Add (NovikovSeries Γ ι A) where
  add f g := ⟨f.coeff + g.coeff, f.isNovikovSeries.add g.isNovikovSeries⟩

instance [SubtractionMonoid A] : Neg (NovikovSeries Γ ι A) where
  neg f := ⟨-f.coeff, f.isNovikovSeries.neg⟩

instance [SubtractionMonoid A] : Sub (NovikovSeries Γ ι A) where
  sub f g := ⟨f.coeff - g.coeff, f.isNovikovSeries.sub g.isNovikovSeries⟩

instance {R : Type*} [Zero A] [SMulZeroClass R A] : SMul R (NovikovSeries Γ ι A) where
  smul r f := ⟨r • f.coeff, f.isNovikovSeries.smul r⟩

@[simp]
lemma coeff_add [AddZeroClass A] (f g : NovikovSeries Γ ι A) (d : ι → Γ) :
    (f + g) d = f d + g d := rfl

@[simp]
lemma coeff_neg [SubtractionMonoid A] (f : NovikovSeries Γ ι A) (d : ι → Γ) :
    (-f) d = -f d := rfl

@[simp]
lemma coeff_sub [SubtractionMonoid A] (f g : NovikovSeries Γ ι A) (d : ι → Γ) :
    (f - g) d = f d - g d := rfl

@[simp]
lemma coeff_smul {R : Type*} [Zero A] [SMulZeroClass R A] (r : R)
    (f : NovikovSeries Γ ι A) (d : ι → Γ) : (r • f) d = r • f d := rfl

lemma support_add_subset [AddZeroClass A] (f g : NovikovSeries Γ ι A) :
    (f + g).support ⊆ f.support ∪ g.support :=
  Function.support_add f g

/-- Coefficientwise scalar multiplication cannot enlarge the support. -/
lemma support_smul_subset {R : Type*} [Zero A] [SMulZeroClass R A] (r : R)
    (f : NovikovSeries Γ ι A) : (r • f).support ⊆ f.support :=
  Function.support_const_smul_subset r f.coeff

lemma monomial_add [AddZeroClass A] (a b : A) (d : ι → Γ) :
    monomial (a + b) d = monomial a d + monomial b d := by
  ext e
  by_cases h : e = d <;> simp [h]

instance {R : Type*} [Zero A] [SMulZeroClass R A] : SMulZeroClass R (NovikovSeries Γ ι A) where
  smul_zero r := coeff_injective (smul_zero r)

instance {R T : Type*} [Zero A] [SMul R T] [SMulZeroClass R A] [SMulZeroClass T A]
    [IsScalarTower R T A] : IsScalarTower R T (NovikovSeries Γ ι A) where
  smul_assoc r t f := ext fun d => smul_assoc r t (f d)

instance {R T : Type*} [Zero A] [SMulZeroClass R A] [SMulZeroClass T A]
    [SMulCommClass R T A] : SMulCommClass R T (NovikovSeries Γ ι A) where
  smul_comm r t f := ext fun d => smul_comm r t (f d)

instance [AddZeroClass A] : AddZeroClass (NovikovSeries Γ ι A) :=
  coeff_injective.addZeroClass coeff rfl (fun _ _ => rfl)

instance [AddZeroClass A] [IsCancelAdd A] : IsCancelAdd (NovikovSeries Γ ι A) :=
  coeff_injective.isCancelAdd coeff (fun _ _ => rfl)

instance [AddMonoid A] : AddMonoid (NovikovSeries Γ ι A) :=
  coeff_injective.addMonoid coeff rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommMonoid A] : AddCommMonoid (NovikovSeries Γ ι A) :=
  coeff_injective.addCommMonoid coeff rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddGroup A] : AddGroup (NovikovSeries Γ ι A) :=
  coeff_injective.addGroup coeff rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommGroup A] : AddCommGroup (NovikovSeries Γ ι A) :=
  coeff_injective.addCommGroup coeff rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The coefficient function as an additive homomorphism. -/
def coeffAddMonoidHom [AddMonoid A] : NovikovSeries Γ ι A →+ ((ι → Γ) → A) where
  toFun := coeff
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma coeffAddMonoidHom_apply [AddMonoid A] (f : NovikovSeries Γ ι A) :
    coeffAddMonoidHom f = f.coeff := rfl

@[simp]
lemma coeff_sum [AddCommMonoid A] {α : Type*} (s : Finset α) (f : α → NovikovSeries Γ ι A)
    (d : ι → Γ) : (∑ a ∈ s, f a) d = ∑ a ∈ s, f a d :=
  (congrFun (map_sum coeffAddMonoidHom f s) d).trans (Finset.sum_apply ..)

instance {R : Type*} [Semiring R] [AddCommMonoid A] [Module R A] :
    Module R (NovikovSeries Γ ι A) :=
  Function.Injective.module R coeffAddMonoidHom coeff_injective (fun _ _ => rfl)

/-- Evaluation of a Novikov series at an exponent vector, as a linear map. -/
def coefficientLinearMap (R : Type*) [Semiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] (d : ι → Γ) :
    NovikovSeries Γ ι M →ₗ[R] M where
  toFun f := f d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma coefficientLinearMap_apply (R : Type*) [Semiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] (d : ι → Γ) (f : NovikovSeries Γ ι M) :
    coefficientLinearMap R d f = f d := rfl

end NovikovSeries

end Novikov
