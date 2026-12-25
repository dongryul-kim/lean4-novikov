module

public import Novikov.LinearAlgebra.Projective.HomBaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality for finite projective modules
-/

@[expose] public section

namespace Novikov.LinearAlgebra

open CategoryTheory LinearMap TensorProduct

universe u v

namespace FiniteProjectiveModule

/-- The ordinary linear dual of a finite projective module. -/
noncomputable def dual (A : Type*) [CommRing A] (P : FiniteProjectiveModule A) :
    FiniteProjectiveModule A :=
  FiniteProjectiveModule.homModule P (FiniteProjectiveModule.self A)

/-- A finite projective module is canonically isomorphic to its double dual. -/
noncomputable def doubleDualIso (A : Type*) [CommRing A]
    (P : FiniteProjectiveModule A) : P ≅ dual A (dual A P) :=
  isoOfLinearEquiv A (Module.evalEquiv A P.M)

/-- Taking ordinary duals sends an isomorphism of finite projective modules to
an isomorphism in the opposite direction. -/
noncomputable def dualIso (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P ≅ Q) : dual A Q ≅ dual A P :=
  isoOfLinearEquiv A (isoToLinearEquiv A e).dualMap

end FiniteProjectiveModule

namespace FiniteProjectiveModuleCat

variable (A : Type u) [CommRing A]

/-- The ground ring as a finite projective module object over itself. -/
noncomputable def self : FiniteProjectiveModuleCat.{u, u} A :=
  of A A

/-- The ordinary linear dual as a finite projective module object. -/
noncomputable def dual (P : FiniteProjectiveModuleCat.{u, v} A) :
    FiniteProjectiveModuleCat.{u, max u v} A :=
  of A (Module.Dual A P)

/-- The internal linear Hom as a finite projective module object. -/
noncomputable def hom (P Q : FiniteProjectiveModuleCat.{u, v} A) :
    FiniteProjectiveModuleCat.{u, v} A :=
  of A (P →ₗ[A] Q)

end FiniteProjectiveModuleCat

end Novikov.LinearAlgebra
