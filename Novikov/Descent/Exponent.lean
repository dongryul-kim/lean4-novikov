module

public import Novikov.Descent.Basic -- shake: keep (constant functor)
public import Novikov.Descent.Exponent.FullFaithful
public import Novikov.Descent.Exponent.Ring -- shake: keep (comparison of constants)
public import Novikov.Descent.Real
public import Novikov.Series.Exponent -- shake: keep (inclusion into the reals)
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage

/-!
# Novikov descent for arbitrary exponent monoids

Extension to real exponents is fully faithful and commutes with constant descent. Thus
essential surjectivity for real exponents descends to every additive submonoid of `ℝ`.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent

universe u v w

variable {S : Type v} [SetLike S ℝ] [AddSubmonoidClass S ℝ]

/-- Constant Novikov descent for any additive exponent monoid is essentially surjective. -/
theorem vectToNovikovDescent_essSurj (Γ : S) (A : Type u) [CommRing A] :
    (vectToNovikovDescent.{v, u, u} Γ A).EssSurj := by
  let F := vectToNovikovDescent.{v, u, u} Γ A
  let G := exponentBaseChangeFunctor.{v, 0, u, u} (exponentsToReal Γ) A
  have := vectToNovikovDescent_isEquivalence_real A
  have : (F ⋙ G).EssSurj :=
    Functor.essSurj_of_iso (exponentConstantBaseChangeNatIso (exponentsToReal Γ) A).symm
  exact Functor.essSurj_of_comp_fully_faithful F G

/-- Constant Novikov descent is an equivalence for every additive exponent submonoid of `ℝ`
and every commutative coefficient ring. -/
theorem vectToNovikovDescent_isEquivalence (Γ : S) (A : Type u) [CommRing A] :
    (vectToNovikovDescent.{v, u, u} Γ A).IsEquivalence :=
  let ff := vectToNovikovDescentFullyFaithful.{v, u, u} Γ A
  ⟨ff.faithful, ff.full, vectToNovikovDescent_essSurj Γ A⟩

/-- The bundled equivalence for an arbitrary additive exponent submonoid of `ℝ`. -/
noncomputable def vectToNovikovDescentEquivalence (Γ : S) (A : Type u) [CommRing A] :
    FiniteProjectiveModule.{u, u} A ≌ NovikovDescentDatum.{v, u, u} Γ A :=
  let := vectToNovikovDescent_isEquivalence Γ A
  (vectToNovikovDescent Γ A).asEquivalence

/-- Enlarging the exponent monoid induces an equivalence on Novikov descent data. -/
theorem exponentBaseChangeFunctor_isEquivalence {T : Type w} [SetLike T ℝ]
    [AddSubmonoidClass T ℝ] {Γ : S} {Δ : T} (h : (Γ : Set ℝ) ⊆ Δ) (A : Type u) [CommRing A] :
    (exponentBaseChangeFunctor.{v, w, u, u} h A).IsEquivalence := by
  have := vectToNovikovDescent_isEquivalence Γ A
  have := vectToNovikovDescent_isEquivalence Δ A
  have := Functor.isEquivalence_of_iso (exponentConstantBaseChangeNatIso.{v, w, u, u} h A).symm
  exact Functor.isEquivalence_of_comp_left (vectToNovikovDescent Γ A) _

end Novikov.Descent
