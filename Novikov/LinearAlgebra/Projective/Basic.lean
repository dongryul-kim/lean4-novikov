module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Finite projective modules and their category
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

/-! ### The category of finite projective modules -/

universe u v w

/-- Finite projectivity as an object property on the category of modules. -/
def isFiniteProjectiveModule (A : Type u) [CommRing A] :
    ObjectProperty (ModuleCat.{v} A) :=
  fun P => Module.Finite A P ∧ Module.Projective A P

/-- The full subcategory of modules that are finite and projective. -/
abbrev FiniteProjectiveModuleCat (A : Type u) [CommRing A] :=
  (isFiniteProjectiveModule.{u, v} A).FullSubcategory

namespace FiniteProjectiveModuleCat

variable (A : Type u) [CommRing A]

/-- The carrier of a finite projective module object. -/
@[reducible]
def carrier (P : FiniteProjectiveModuleCat.{u, v} A) : Type v :=
  P.obj.carrier

instance : CoeSort (FiniteProjectiveModuleCat.{u, v} A) (Type v) :=
  ⟨carrier A⟩

instance (P : FiniteProjectiveModuleCat.{u, v} A) : AddCommGroup P :=
  P.obj.isAddCommGroup

instance (P : FiniteProjectiveModuleCat.{u, v} A) : Module A P :=
  P.obj.isModule

instance (P : FiniteProjectiveModuleCat.{u, v} A) : Module.Finite A P :=
  P.property.1

instance (P : FiniteProjectiveModuleCat.{u, v} A) : Module.Projective A P :=
  P.property.2

/-- Bundle an ordinary finite projective module. -/
abbrev of (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    FiniteProjectiveModuleCat.{u, v} A :=
  ⟨ModuleCat.of A M, ⟨inferInstance, inferInstance⟩⟩

@[simp]
lemma of_carrier (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    (of A M).carrier = M := rfl

/-- Recover the underlying linear map of a categorical morphism. -/
def homToLinearMap {P Q : FiniteProjectiveModuleCat.{u, v} A}
    (f : P ⟶ Q) : P →ₗ[A] Q :=
  f.hom.hom

/-- Bundle a linear map between arbitrary finite projective module objects. -/
def ofHom {P Q : FiniteProjectiveModuleCat.{u, v} A}
    (f : P →ₗ[A] Q) : P ⟶ Q :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

@[simp]
lemma homToLinearMap_ofHom {P Q : FiniteProjectiveModuleCat.{u, v} A}
    (f : P →ₗ[A] Q) : homToLinearMap A (ofHom A f) = f := rfl

@[simp]
lemma ofHom_homToLinearMap {P Q : FiniteProjectiveModuleCat.{u, v} A}
    (f : P ⟶ Q) : ofHom A (homToLinearMap A f) = f := by
  ext x
  rfl

/-- Categorical morphisms between finite projective modules are exactly linear maps. -/
def homEquiv (P Q : FiniteProjectiveModuleCat.{u, v} A) :
    (P ⟶ Q) ≃ (P →ₗ[A] Q) where
  toFun := homToLinearMap A
  invFun := ofHom A
  left_inv := ofHom_homToLinearMap A
  right_inv := homToLinearMap_ofHom A

/-- The categorical-morphism/linear-map correspondence is linear. -/
def homLinearEquiv (P Q : FiniteProjectiveModuleCat.{u, v} A) :
    (P ⟶ Q) ≃ₗ[A] (P →ₗ[A] Q) where
  toEquiv := homEquiv A P Q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma homToLinearMap_id (P : FiniteProjectiveModuleCat.{u, v} A) :
    homToLinearMap A (𝟙 P) = LinearMap.id := rfl

@[simp]
lemma homToLinearMap_comp {P Q T : FiniteProjectiveModuleCat.{u, v} A}
    (f : P ⟶ Q) (g : Q ⟶ T) :
    homToLinearMap A (f ≫ g) = (homToLinearMap A g).comp (homToLinearMap A f) := rfl

/-- Recover a linear equivalence from a categorical isomorphism. -/
def isoToLinearEquiv {P Q : FiniteProjectiveModuleCat.{u, v} A}
    (e : P ≅ Q) : P ≃ₗ[A] Q :=
  ((isFiniteProjectiveModule A).ι.mapIso e).toLinearEquiv

/-- Bundle a linear equivalence as a categorical isomorphism. -/
def isoOfLinearEquiv {P Q : FiniteProjectiveModuleCat.{u, v} A}
    (e : P ≃ₗ[A] Q) : P ≅ Q where
  hom := ofHom A e.toLinearMap
  inv := ofHom A e.symm.toLinearMap
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

@[simp]
lemma isoToLinearEquiv_isoOfLinearEquiv
    {P Q : FiniteProjectiveModuleCat.{u, v} A} (e : P ≃ₗ[A] Q) :
    isoToLinearEquiv A (isoOfLinearEquiv A e) = e := by
  ext x
  rfl

@[simp]
lemma isoOfLinearEquiv_isoToLinearEquiv
    {P Q : FiniteProjectiveModuleCat.{u, v} A} (e : P ≅ Q) :
    isoOfLinearEquiv A (isoToLinearEquiv A e) = e := by
  ext x
  rfl

/-- Regard an object of the original bundle as a finite projective category object. -/
abbrev ofFiniteProjectiveModule (P : FiniteProjectiveModule.{u, v} A) :
    FiniteProjectiveModuleCat.{u, v} A :=
  of A P.M

/-- Recover the original finite-projective bundle from a category object. -/
noncomputable def toFiniteProjectiveModule
    (P : FiniteProjectiveModuleCat.{u, v} A) : FiniteProjectiveModule.{u, v} A where
  M := P
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  instProjective := inferInstance

@[simp]
lemma toFiniteProjectiveModule_ofFiniteProjectiveModule
    (P : FiniteProjectiveModule.{u, v} A) :
    toFiniteProjectiveModule A (ofFiniteProjectiveModule A P) = P := by
  cases P
  rfl

@[simp]
lemma ofFiniteProjectiveModule_toFiniteProjectiveModule
    (P : FiniteProjectiveModuleCat.{u, v} A) :
    ofFiniteProjectiveModule A (toFiniteProjectiveModule A P) = P := by
  cases P
  rfl

end FiniteProjectiveModuleCat

namespace FiniteProjectiveModule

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
