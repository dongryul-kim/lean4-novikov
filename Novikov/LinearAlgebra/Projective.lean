module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.Simps.Basic

/-!
# Finite projective modules and their category

See `Projective.Hom` for Hom and duality and `Projective.BaseChange` for scalar extension.
-/

@[expose] public section

namespace Novikov.LinearAlgebra

open CategoryTheory LinearMap

/-- A bundled type for finite projective modules. -/
structure FiniteProjectiveModule (A : Type*) [CommRing A] where
  /-- The underlying type of the finite projective `A`-module. -/
  M : Type*
  [instAddCommGroup : AddCommGroup M]
  [instModule : Module A M]
  [instFinite : Module.Finite A M]
  [instProjective : Module.Projective A M]

attribute [instance] FiniteProjectiveModule.instAddCommGroup FiniteProjectiveModule.instModule
  FiniteProjectiveModule.instFinite FiniteProjectiveModule.instProjective

instance {A : Type*} [CommRing A] : CategoryTheory.Category (FiniteProjectiveModule A) where
  Hom M N := M.M →ₗ[A] N.M
  id _ := LinearMap.id
  comp f g := g.comp f
  id_comp f := LinearMap.comp_id f
  comp_id f := LinearMap.id_comp f
  assoc f g h := LinearMap.comp_assoc f g h

/-- The category of finite projective modules is preadditive. -/
instance {A : Type*} [CommRing A] : Preadditive (FiniteProjectiveModule A) where
  homGroup P Q := inferInstanceAs (AddCommGroup (P.M →ₗ[A] Q.M))
  add_comp _ _ _ _ _ _ := LinearMap.comp_add _ _ _
  comp_add _ _ _ _ _ _ := LinearMap.add_comp _ _ _

namespace FiniteProjectiveModule

section

universe u v

variable (A : Type u) [CommRing A]

/-- The forgetful functor from finite projective modules to all modules. -/
@[simps obj map]
def toModuleCat : FiniteProjectiveModule.{u, v} A ⥤ ModuleCat.{v} A where
  obj P := ModuleCat.of A P.M
  map f := ModuleCat.ofHom f

/-- The forgetful functor to `ModuleCat A` is fully faithful. -/
@[simps preimage]
def fullyFaithfulToModuleCat : (toModuleCat.{u, v} A).FullyFaithful where
  preimage f := f.hom

instance : (toModuleCat.{u, v} A).Full := (fullyFaithfulToModuleCat A).full

instance : (toModuleCat.{u, v} A).Faithful := (fullyFaithfulToModuleCat A).faithful

instance : (toModuleCat.{u, v} A).Additive where
  map_add := rfl

end

/-- Bundle a carrier linear equivalence as an isomorphism of finite projective
modules. -/
noncomputable def isoOfLinearEquiv (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P.M ≃ₗ[A] Q.M) : P ≅ Q where
  hom := e.toLinearMap
  inv := e.symm.toLinearMap
  hom_inv_id := by
    apply LinearMap.ext
    exact e.symm_apply_apply
  inv_hom_id := by
    apply LinearMap.ext
    exact e.apply_symm_apply

/-- Recover the carrier linear equivalence of an isomorphism of finite
projective modules. -/
noncomputable def isoToLinearEquiv (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P ≅ Q) : P.M ≃ₗ[A] Q.M :=
  LinearEquiv.ofLinearMap e.hom e.inv e.inv_hom_id e.hom_inv_id

@[simp]
lemma isoOfLinearEquiv_hom (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P.M ≃ₗ[A] Q.M) :
    (isoOfLinearEquiv A e).hom = e.toLinearMap :=
  rfl

@[simp]
lemma isoOfLinearEquiv_inv (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P.M ≃ₗ[A] Q.M) :
    (isoOfLinearEquiv A e).inv = e.symm.toLinearMap :=
  rfl

@[simp]
lemma isoToLinearEquiv_toLinearMap (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P ≅ Q) :
    (isoToLinearEquiv A e).toLinearMap = e.hom :=
  rfl

@[simp]
lemma isoToLinearEquiv_symm_toLinearMap (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P ≅ Q) :
    (isoToLinearEquiv A e).symm.toLinearMap = e.inv :=
  rfl

@[simp]
lemma isoToLinearEquiv_apply (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P ≅ Q) (x : P.M) :
    isoToLinearEquiv A e x = (show P.M →ₗ[A] Q.M from e.hom) x :=
  rfl

@[simp]
lemma isoToLinearEquiv_symm_apply (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P ≅ Q) (x : Q.M) :
    (isoToLinearEquiv A e).symm x = (show Q.M →ₗ[A] P.M from e.inv) x :=
  rfl

@[simp]
lemma isoToLinearEquiv_isoOfLinearEquiv (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P.M ≃ₗ[A] Q.M) :
    isoToLinearEquiv A (isoOfLinearEquiv A e) = e := by
  ext x
  rfl

@[simp]
lemma isoOfLinearEquiv_isoToLinearEquiv (A : Type*) [CommRing A]
    {P Q : FiniteProjectiveModule A} (e : P ≅ Q) :
    isoOfLinearEquiv A (isoToLinearEquiv A e) = e := by
  rfl

/-- The ground ring as a finite projective module over itself. -/
noncomputable def self (A : Type*) [CommRing A] : FiniteProjectiveModule A where
  M := A
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  instProjective := inferInstance

end FiniteProjectiveModule

end Novikov.LinearAlgebra
