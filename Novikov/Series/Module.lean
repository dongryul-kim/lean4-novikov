module

public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Convolution -- shake: keep (convolution on modules)
public import Novikov.Series.Map -- shake: keep (coefficientwise maps)
public import Novikov.Series.Ring
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Pi

/-!
# Module-valued Novikov series

Convolution makes series with coefficients in an `A`-module into a module over the series
semiring. If the coefficients already carry a series action (for instance for iterated
series), `•` prefers the coefficientwise action, consistently with `novikovAlgebra`.
Use `f.convolution g (smulAddHom A M)` to request convolution in the outer variables.

For the comparison with extension of scalars see `Novikov.Series.Module.BaseChange`.
-/

@[expose] public section

open Pointwise

namespace Novikov

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)
variable {ι A M N : Type*} [Fintype ι]

section Semiring

variable [Semiring A] [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]

noncomputable instance (priority := low) :
    SMul (NovikovSeries Γ ι A) (NovikovSeries Γ ι M) where
  smul f m := NovikovSeries.convolution f m (smulAddHom A M)

@[simp]
lemma NovikovSeries.coeff_smul_series (f : NovikovSeries Γ ι A) (m : NovikovSeries Γ ι M)
    (d : ι → Γ) : (f • m) d = NovikovSeries.convolutionCoeff f m (smulAddHom A M) d := rfl

/-- For the convolution action the support lies in the sum of the two supports. -/
lemma NovikovSeries.support_smul_series_subset {Γ : S} (f : NovikovSeries Γ ι A)
    (s : NovikovSeries Γ ι M) : (f • s).support ⊆ f.support + s.support :=
  support_convolution_subset f s (smulAddHom A M)

@[simp]
lemma NovikovSeries.monomial_smul_monomial {Γ : S} (a : A) (m : M) (d e : ι → Γ) :
    monomial a d • monomial m e = monomial (a • m) (d + e) :=
  monomial_convolution_monomial a m (smulAddHom A M) d e

noncomputable instance (priority := low) NovikovSeries.instModuleSeries :
    Module (NovikovSeries Γ ι A) (NovikovSeries Γ ι M) where
  smul_add f x y := NovikovSeries.convolution_add f x y (smulAddHom A M)
  add_smul f g x := NovikovSeries.add_convolution f g x (smulAddHom A M)
  mul_smul f g x := NovikovSeries.convolution_assoc f g x AddMonoidHom.mul
    (smulAddHom A M) (smulAddHom A M) (smulAddHom A M) mul_smul
  one_smul m := by
    ext d
    have h := NovikovSeries.monomial_convolution 1 m (smulAddHom A M) 0 d
    simp only [zero_add, smulAddHom_apply, one_smul] at h
    exact h
  zero_smul m := NovikovSeries.zero_convolution m (smulAddHom A M)
  smul_zero f := NovikovSeries.convolution_zero f (smulAddHom A M)

lemma algebraMapNovikov_smul (a : A) (z : NovikovSeries Γ ι M) :
    (algebraMapNovikov a : NovikovSeries Γ ι A) • z = a • z := by
  ext d
  have h := NovikovSeries.monomial_convolution a z (smulAddHom A M) 0 d
  rw [zero_add] at h
  exact h

/-- Acting on a constant series applies `c ↦ c • m` to each coefficient. -/
lemma NovikovSeries.smul_monomial_zero_eq_map (x : NovikovSeries Γ ι A) (m : M) :
    x • monomial m 0 = map ((smulAddHom A M).flip m) x := by
  ext d
  have h := convolution_monomial x m (smulAddHom A M) 0 d
  rw [add_zero] at h
  exact h

lemma lmap_smul_novikovSeries (f : M →ₗ[A] N) (x : NovikovSeries Γ ι A)
    (s : NovikovSeries Γ ι M) : lmap f (x • s) = x • lmap f s :=
  NovikovSeries.map_convolution (.id A) f.toAddMonoidHom f.toAddMonoidHom
    (smulAddHom A M) (smulAddHom A N) (fun a b => f.map_smul a b) x s

/-- `lmap` as a linear map over the series semiring. -/
def lmapNovikov (f : M →ₗ[A] N) :
    NovikovSeries Γ ι M →ₗ[NovikovSeries Γ ι A] NovikovSeries Γ ι N where
  toFun := lmap f
  map_add' := (lmap f).map_add
  map_smul' := lmap_smul_novikovSeries Γ f

/-- The projection of a convolution is the convolution with the projected series. -/
lemma NovikovSeries.convolutionCoeff_pi_apply {κ : Type*} {P : κ → Type*}
    [∀ j, AddCommMonoid (P j)] [∀ j, Module A (P j)] (f : NovikovSeries Γ ι A)
    (s : NovikovSeries Γ ι (∀ j, P j)) (j : κ) (d : ι → Γ) :
    convolutionCoeff f s (smulAddHom A (∀ j, P j)) d j =
      convolutionCoeff f ⟨fun e => s e j, s.isNovikovSeries.apply j⟩ (smulAddHom A (P j)) d :=
  DFunLike.congr_fun (lmap_smul_novikovSeries Γ (LinearMap.proj j) f s) d

variable {ι' : Type*} [Finite ι'] {P : ι' → Type*}
variable [∀ j, AddCommMonoid (P j)] [∀ j, Module A (P j)]

/-- Series with values in a finite dependent product are equivalent to a product of series. -/
def novikovPiEquiv : NovikovSeries Γ ι (∀ j, P j) ≃ₗ[NovikovSeries Γ ι A]
    (∀ j, NovikovSeries Γ ι (P j)) where
  toFun s j := lmap (LinearMap.proj j : (∀ i, P i) →ₗ[A] P j) s
  map_add' _ _ := rfl
  map_smul' f s := funext fun j => lmap_smul_novikovSeries Γ (LinearMap.proj j) f s
  invFun f := ⟨fun d j => f j d, IsNovikovSeries.of_apply fun j => (f j).isNovikovSeries⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma novikovPiEquiv_apply (s : NovikovSeries Γ ι (∀ j, P j)) (j : ι') (d : ι → Γ) :
    novikovPiEquiv (A := A) Γ s j d = s d j := rfl

@[simp]
lemma novikovPiEquiv_symm_apply (s : ∀ j, NovikovSeries Γ ι (P j)) (d : ι → Γ) (j : ι') :
    (novikovPiEquiv (A := A) Γ).symm s d j = s j d := rfl

end Semiring

instance [CommSemiring A] [AddCommMonoid M] [Module A M] :
    IsScalarTower A (NovikovSeries Γ ι A) (NovikovSeries Γ ι M) :=
  IsScalarTower.of_algebraMap_smul (algebraMapNovikov_smul Γ)

variable [Semiring A] [AddCommMonoid M] [Module A M]

/-- The linear inclusion of coefficients as constant series. -/
noncomputable def toNovikovSeriesLinear : M →ₗ[A] NovikovSeries Γ ι M where
  toFun m := NovikovSeries.monomial m 0
  map_add' x y := NovikovSeries.monomial_add x y _
  map_smul' a m := by
    ext d
    by_cases h : d = 0 <;> simp [h]

lemma toNovikovSeriesLinear_naturality [AddCommMonoid N] [Module A N]
    (f : M →ₗ[A] N) (m : M) :
    lmap f ((toNovikovSeriesLinear Γ : M →ₗ[A] NovikovSeries Γ ι M) m) =
      (toNovikovSeriesLinear Γ : N →ₗ[A] NovikovSeries Γ ι N) (f m) :=
  map_monomial f.toAddMonoidHom m 0

end Novikov
