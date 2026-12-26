module

import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
import Novikov.Series.Convolution -- shake: keep (biadditive convolution)
import Novikov.Series.Exponent
import Novikov.Series.Frobenius.Coordinate -- shake: keep (coordinate ring homomorphism)
import Novikov.Series.Frobenius.Substitute
import Novikov.Series.Map -- shake: keep (coefficientwise maps)
import Novikov.Series.Module -- shake: keep (series action)
import Novikov.Series.Restrict -- shake: keep (restriction to a subset of variables)
import Novikov.Series.Ring -- shake: keep (series semiring)
import Novikov.Series.Substitute -- shake: keep (substitution maps)

/-!
# Substitution and exponent change smoke tests

Substitution and coordinate Frobenius work without one-variable series or analytic limits.
-/

assert_not_imported Novikov.Series.OneVar.Basic
assert_not_imported Mathlib.Analysis.SpecificLimits.Basic

namespace Novikov

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']
variable {A : Type*} [AddCommMonoid A]

example (φ : ι → ι') (a : A) (d : ι → Γ) :
    substitute φ (NovikovSeries.monomial a d) = NovikovSeries.monomial a (pushExponents φ d) :=
  substitute_monomial φ a d

example (φ : ι → ι') (f : NovikovSeries Γ ι A) :
    substituteAddHom φ f = substitute φ f := by
  simp

example {B C : Type*} [AddCommMonoid B] [AddCommMonoid C] (α : A →+ B →+ C) (φ : ι → ι')
    (f : NovikovSeries Γ ι A) (g : NovikovSeries Γ ι B) :
    substitute φ (f.convolution g α) = (substitute φ f).convolution (substitute φ g) α :=
  substitute_convolution φ f g α

example {R : Type*} [Semiring R] [Module R A] (φ : ι → ι')
    (r : NovikovSeries Γ ι R) (x : NovikovSeries Γ ι A) :
    substituteLinearMap (A := R) φ (r • x) = substitute φ r • substitute φ x := by
  rw [map_smulₛₗ, substituteLinearMap_apply, substituteRingHom_apply]

example (φ : ι → ι') (hφ : Function.Injective φ) :
    Function.Injective (substitute (Γ := Γ) (A := A) φ) :=
  substitute_injective φ hφ

example (φ : ι ↪ ι') (f : NovikovSeries Γ ι A) :
    restrictVariables φ (substitute φ f) = f := by
  simp

example {R : Type*} [Semiring R] (φ : ι ↪ ι')
    (f : NovikovSeries Γ ι R) (g : NovikovSeries Γ ι' R) :
    restrictVariables φ (substitute φ f * g) = f * restrictVariables φ g :=
  restrictVariables_substitute_mul φ f g

example {R : Type*} [Semiring R] {Λ : ℝ} [Fact (Λ > 0)] [DecidableEq ι] [DecidableEq ι']
    (φ : ι ↪ ι') (i : ι) :
    (coordinateFrobeniusRingHom (Λ := Λ) (R := R) (φ i)).comp (substituteRingHom φ) =
      (substituteRingHom φ).comp (coordinateFrobeniusRingHom (Λ := Λ) (R := R) i) :=
  coordinateFrobenius_comp_substitute_of_injective R φ.injective i

example {Λ : ℝ} [Fact (Λ > 1)] {R : Type*} [Semiring R] [DecidableEq ι']
    (φ : ι ↪ ι') (k : ι') (hk : ∀ j, (∀ i, φ i ≠ j) ↔ j = k)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι' R) :
    coordinateFrobeniusRingHom (Λ := Λ) k x = x ↔ ∃ y, substitute φ y = x :=
  coordinateFrobenius_eq_self_iff_mem_range_substitute R φ.injective k hk x

-- The diagonal substitution identifies variables and need not be injective.
example {Δ Ω : AddSubmonoid ℝ} (h : Δ ≤ Ω) (f : NovikovSeries Δ (Fin 2) A) :
    extendExponents h (substitute (fun _ => ()) f) =
      substitute (fun _ => ()) (extendExponents h f) :=
  extendExponents_substitute h _ f

variable {T : Type*} [SetLike T ℝ] [AddSubmonoidClass T ℝ] {Δ : T} (h : (Γ : Set ℝ) ⊆ Δ)

example (f : NovikovSeries Γ ι A) :
    extendExponents (exponentsToReal Γ) f =
      extendExponents (exponentsToReal Δ) (extendExponents h f) :=
  extendExponents_trans h (exponentsToReal Δ) f

example (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A) :
    restrictExponents (exponentsToReal Γ) f =
      restrictExponents h (restrictExponents (exponentsToReal Δ) f) :=
  restrictExponents_trans h (exponentsToReal Δ) f

example {B : Type*} [AddMonoid B] (g : A →+ B) (x : NovikovSeries Γ ι A) :
    restrictExponents h (map g (extendExponents h x)) = map g x := by
  rw [map_extendExponents, restrictExponents_extendExponents]

example (f : NovikovSeries Δ ι A) (hf : HasExponentSupport Γ f) :
    extendExponents h (restrictExponents h f) = f :=
  extendExponents_restrictExponents h f hf

end Novikov
