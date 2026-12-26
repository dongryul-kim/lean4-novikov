module

public import Novikov.LinearAlgebra.Projective
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Simps.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Hom modules and duality for finite projective modules

For finite projective `M`, the identification of `Hom(M, N)` with `Mᵛ ⊗ N` transfers
finiteness and projectivity separately from `N`. Taking the ground ring as target gives
the dual. For the scalar-extension comparisons see `Novikov.LinearAlgebra.BaseChange.Hom`.
-/

@[expose] public section

namespace Novikov.LinearAlgebra

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommMonoid N] [Module R N]

/-- Maps from a finite projective module to a finite module form a finite module. -/
instance linearMap_finite_of_finite_projective [Module.Finite R N] : Module.Finite R (M →ₗ[R] N) :=
  Module.Finite.equiv (dualTensorHomEquiv R M N)

/-- Maps from a finite projective module to a projective module form a projective module. -/
instance linearMap_projective_of_finite_projective [Module.Projective R N] :
    Module.Projective R (M →ₗ[R] N) :=
  Module.Projective.of_equiv (dualTensorHomEquiv R M N)

open CategoryTheory

namespace FiniteProjectiveModule

/-- The Hom between two finite projective modules as a finite projective module. -/
noncomputable def homModule {R : Type*} [CommRing R]
    (M N : FiniteProjectiveModule R) : FiniteProjectiveModule R where
  M := M.M →ₗ[R] N.M

/-- The ordinary linear dual of a finite projective module. -/
noncomputable def dual (A : Type*) [CommRing A] (P : FiniteProjectiveModule A) :
    FiniteProjectiveModule A :=
  FiniteProjectiveModule.homModule P (FiniteProjectiveModule.self A)

universe u v w

/-- Internal Hom on finite projectives acts by precomposition and postcomposition. -/
@[simps obj map]
noncomputable def internalHomFunctor (A : Type u) [CommRing A] :
    (FiniteProjectiveModule.{u, v} A)ᵒᵖ × FiniteProjectiveModule.{u, w} A ⥤
      FiniteProjectiveModule.{u, max v w} A where
  obj X := X.1.unop.homModule X.2
  map {X Y} f := (LinearMap.llcomp A Y.1.unop.M X.2.M Y.2.M f.2).comp
    (LinearMap.lcomp A X.2.M f.1.unop)
  map_id _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  map_comp _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

/-- Linear duality as a contravariant functor on finite projectives. -/
@[simps obj map]
noncomputable def dualFunctor (A : Type u) [CommRing A] :
    (FiniteProjectiveModule.{u, v} A)ᵒᵖ ⥤ FiniteProjectiveModule.{u, max u v} A where
  obj X := dual A X.unop
  map f := LinearMap.dualMap f.unop
  map_id _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  map_comp _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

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

end Novikov.LinearAlgebra
