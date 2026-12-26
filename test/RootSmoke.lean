module

import Novikov

/-!
# Main descent theorem through the public entry point

Keep `Novikov` as the sole import so that other modules cannot mask missing exports.
-/

open Novikov.Descent

example (A : Type) [CommRing A] :
    (vectToNovikovDescent.{0, 0, 0} (⊤ : AddSubgroup ℝ) A).IsEquivalence :=
  vectToNovikovDescent_isEquivalence _ _

open CategoryTheory Novikov.LinearAlgebra

universe u v

variable {S : Type v} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
variable (Γ : S) (A : Type u) [CommRing A]

example : (vectToNovikovDescent.{v, u, u} Γ A).IsEquivalence :=
  vectToNovikovDescent_isEquivalence Γ A

noncomputable example :
    FiniteProjectiveModule.{u, u} A ≌ NovikovDescentDatum.{v, u, u} Γ A :=
  vectToNovikovDescentEquivalence Γ A

universe w

example {T : Type w} [SetLike T ℝ] [AddSubmonoidClass T ℝ] (Δ : T) (h : (Γ : Set ℝ) ⊆ Δ) :
    (exponentBaseChangeFunctor.{v, w, u, u} h A).IsEquivalence :=
  exponentBaseChangeFunctor_isEquivalence h A
