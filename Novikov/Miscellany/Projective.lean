import Novikov.Miscellany.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.RingTheory.Flat.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Novikov.Miscellany

open CategoryTheory LinearMap TensorProduct

/-- A bundled type for finite projective modules. -/
structure FiniteProjectiveModule (A : Type*) [CommRing A] where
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

section

variable {R : Type*} [CommRing R]

/-- If fM : F -> M is a retraction with gM : M -> F its section,
    and fN : G -> N is a retraction with gN : N -> G its section,
    then Hom(M, N) is a retract of Hom(F, G). -/
private def homUP {M N F G : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (gN : N →ₗ[R] G) (fM : F →ₗ[R] M) : (M →ₗ[R] N) →ₗ[R] (F →ₗ[R] G) where
  toFun := fun f => gN.comp (f.comp fM)
  map_add' := fun f g => by ext; simp
  map_smul' := fun r f => by ext; simp

private def homDOWN {M N F G : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (fN : G →ₗ[R] N) (gM : M →ₗ[R] F) : (F →ₗ[R] G) →ₗ[R] (M →ₗ[R] N) where
  toFun := fun f => fN.comp (f.comp gM)
  map_add' := fun f g => by ext; simp
  map_smul' := fun r f => by ext; simp

private theorem homDOWN_homUP {M N F G : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (gN : N →ₗ[R] G) (fM : F →ₗ[R] M) (fN : G →ₗ[R] N) (gM : M →ₗ[R] F)
    (hM : fM.comp gM = .id) (hN : fN.comp gN = .id) (f : M →ₗ[R] N) :
    homDOWN fN gM (homUP gN fM f) = f := by
  apply LinearMap.ext; intro x
  simp only [homDOWN, homUP, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply fM gM x, hM, LinearMap.id_apply]
  rw [← LinearMap.comp_apply fN gN (f x), hN, LinearMap.id_apply]

private theorem homDOWN_comp_homUP {M N F G : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (gN : N →ₗ[R] G) (fM : F →ₗ[R] M) (fN : G →ₗ[R] N) (gM : M →ₗ[R] F)
    (hM : fM.comp gM = .id) (hN : fN.comp gN = .id) :
    (homDOWN fN gM).comp (homUP gN fM) = LinearMap.id :=
  LinearMap.ext (homDOWN_homUP gN fM fN gM hM hN)

/-- If M and N are finite projective over R, then Hom(M, N) is finite over R. -/
instance linearMap_finite_projective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] : Module.Finite R (M →ₗ[R] N) := by
  obtain ⟨nM, fM, gM, _, _, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨nN, fN, gN, _, _, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  exact Module.Finite.of_surjective (homDOWN fN gM)
    (fun f => ⟨homUP gN fM f, LinearMap.ext_iff.mp (homDOWN_comp_homUP gN fM fN gM hM hN) f⟩)

/-- If M and N are finite projective over R, then Hom(M, N) is projective over R. -/
instance linearMap_projective_projective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] : Module.Projective R (M →ₗ[R] N) := by
  obtain ⟨nM, fM, gM, _, _, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨nN, fN, gN, _, _, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  exact Module.Projective.of_split (homUP gN fM) (homDOWN fN gM)
    (homDOWN_comp_homUP gN fM fN gM hM hN)

/-- The Hom between two finite projective modules as a finite projective module. -/
noncomputable def FiniteProjectiveModule.homModule (M₀ N₀ : FiniteProjectiveModule R) :
    FiniteProjectiveModule R where
  M := M₀.M →ₗ[R] N₀.M
  instFinite := linearMap_finite_projective (M := M₀.M) (N := N₀.M)
  instProjective := linearMap_projective_projective (M := M₀.M) (N := N₀.M)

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
  LinearEquiv.ofLinear e.hom e.inv e.inv_hom_id e.hom_inv_id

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

/-- The natural map S ⊗[R] (M →ₗ[R] N) →ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) -/
def homBaseChangeMap {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] (M →ₗ[R] N) →ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  LinearMap.tensorProduct R S M N

/-- `homBaseChangeMap` is Mathlib's standard tensor-product map from a base
change of linear Hom to linear Hom between base changes. -/
lemma homBaseChangeMap_eq_tensorProduct {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    homBaseChangeMap (R := R) (M := M) (N := N) S =
      LinearMap.tensorProduct R S M N :=
  rfl

private theorem homBaseChangeMap_comp_homUP {M N F G : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (gN : N →ₗ[R] G) (fM : F →ₗ[R] M) (S : Type*) [CommRing S] [Algebra R S] :
    (homUP (LinearMap.baseChange S gN) (LinearMap.baseChange S fM)) ∘ₗ
      (homBaseChangeMap (R := R) (M := M) (N := N) S) =
    (homBaseChangeMap (R := R) (M := F) (N := G) S) ∘ₗ
      (LinearMap.baseChange S (homUP gN fM)) := by
  let up_hom := homUP (LinearMap.baseChange S gN) (LinearMap.baseChange S fM)
  let upS := LinearMap.baseChange S (homUP gN fM)
  apply LinearMap.ext_iff.mpr; intro f_tensor; apply LinearMap.ext_iff.mpr; intro m_tensor
  change (up_hom (homBaseChangeMap S f_tensor)) m_tensor =
    (homBaseChangeMap S (upS f_tensor)) m_tensor
  refine TensorProduct.induction_on (motive := fun x => (up_hom (homBaseChangeMap S x)) m_tensor =
    (homBaseChangeMap S (upS x)) m_tensor) f_tensor ?_ ?_ ?_
  · simp
  · intro s f
    refine TensorProduct.induction_on (motive := fun y => (up_hom (homBaseChangeMap S (s ⊗ₜ f))) y =
      (homBaseChangeMap S (upS (s ⊗ₜ f))) y) m_tensor ?_ ?_ ?_
    · simp
    · intro s' m; simp [homBaseChangeMap, LinearMap.tensorProduct, up_hom, upS, homUP,
        baseChangeHom, LinearMap.baseChange_tmul]
    · intro m1 m2 hm1 hm2; rw [map_add, map_add, hm1, hm2]
  · intro f1 f2 hf1 hf2
    simp only [map_add, LinearMap.add_apply]
    rw [hf1, hf2]

private theorem homBaseChangeMap_comp_homDOWN {M N F G : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (fN : G →ₗ[R] N) (gM : M →ₗ[R] F) (S : Type*) [CommRing S] [Algebra R S] :
    (homBaseChangeMap (R := R) (M := M) (N := N) S) ∘ₗ
      (LinearMap.baseChange S (homDOWN fN gM)) =
    (homDOWN (LinearMap.baseChange S fN) (LinearMap.baseChange S gM)) ∘ₗ
      (homBaseChangeMap (R := R) (M := F) (N := G) S) := by
  let down_hom := homDOWN (LinearMap.baseChange S fN) (LinearMap.baseChange S gM)
  let downS := LinearMap.baseChange S (homDOWN fN gM)
  apply LinearMap.ext_iff.mpr; intro f_tensor; apply LinearMap.ext_iff.mpr; intro m_tensor
  change (homBaseChangeMap S (downS f_tensor)) m_tensor =
    (down_hom (homBaseChangeMap S f_tensor)) m_tensor
  refine TensorProduct.induction_on (motive := fun x => (homBaseChangeMap S (downS x)) m_tensor =
    (down_hom (homBaseChangeMap S x)) m_tensor) f_tensor ?_ ?_ ?_
  · simp
  · intro s f
    refine TensorProduct.induction_on (motive := fun y => (homBaseChangeMap S (downS (s ⊗ₜ f))) y =
      (down_hom (homBaseChangeMap S (s ⊗ₜ f))) y) m_tensor ?_ ?_ ?_
    · simp
    · intro s' m; simp [homBaseChangeMap, LinearMap.tensorProduct, down_hom, downS, homDOWN,
        baseChangeHom, LinearMap.baseChange_tmul]
    · intro m1 m2 hm1 hm2; rw [map_add, map_add, hm1, hm2]
  · intro f1 f2 hf1 hf2
    simp only [map_add, LinearMap.add_apply]
    rw [hf1, hf2]

/-- Hom commutes with base change for finite projective modules. -/
theorem homBaseChange_bijective {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    Function.Bijective (homBaseChangeMap (R := R) (M := M) (N := N) S) := by
  obtain ⟨nM, fM, gM, _, _, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨nN, fN, gN, _, _, hN⟩ := Module.Finite.exists_comp_eq_id_of_projective R N
  let F := Fin nM → R
  let G := Fin nN → R
  let up := homUP gN fM
  let down := homDOWN fN gM
  let upS := LinearMap.baseChange S up
  let downS := LinearMap.baseChange S down
  let up_hom := homUP (LinearMap.baseChange S gN) (LinearMap.baseChange S fM)
  let down_hom := homDOWN (LinearMap.baseChange S fN) (LinearMap.baseChange S gM)
  have h_free : Function.Bijective (homBaseChangeMap (R := R) (M := F) (N := G) S) := by
    let jF : IsBaseChange S ((TensorProduct.mk R S F) 1) := TensorProduct.isBaseChange R F S
    let jG : IsBaseChange S ((TensorProduct.mk R S G) 1) := TensorProduct.isBaseChange R G S
    have h_ibc : IsBaseChange S (jF.linearMapLeftRightHom (β := (TensorProduct.mk R S G) 1)) :=
      jF.linearMapLeftRight jG
    have hbc_eq : ∀ f : F →ₗ[R] G, LinearMap.baseChange S f =
        jF.linearMapLeftRightHom (β := (TensorProduct.mk R S G) 1) f := by
      intro f
      apply LinearMap.ext
      intro y
      refine TensorProduct.induction_on (motive := fun y => LinearMap.baseChange S f y =
          jF.linearMapLeftRightHom (β := (TensorProduct.mk R S G) 1) f y) y ?_ ?_ ?_
      · simp
      · intro s' x
        rw [LinearMap.baseChange_tmul]
        have h1 : s' ⊗ₜ[R] x = s' • ((TensorProduct.mk R S F) 1 x) := by
          change s' ⊗ₜ[R] x = s' • (1 ⊗ₜ[R] x : S ⊗[R] F)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, LinearMap.map_smul]
        rw [IsBaseChange.linearMapLeftRightHom_comp_apply]
        change s' ⊗ₜ[R] f x = s' • (1 ⊗ₜ[R] f x : S ⊗[R] G)
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      · intro y1 y2 hy1 hy2
        rw [map_add, map_add, hy1, hy2]
    have hmap : (homBaseChangeMap (R := R) (M := F) (N := G) S) = h_ibc.equiv.toLinearMap := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro s f
      change homBaseChangeMap S (s ⊗ₜ f) = h_ibc.equiv (s ⊗ₜ f)
      rw [h_ibc.equiv_tmul]
      change s • LinearMap.baseChange S f =
          s • jF.linearMapLeftRightHom (β := (TensorProduct.mk R S G) 1) f
      rw [hbc_eq]
    rw [hmap]
    exact h_ibc.equiv.bijective
  have h_comm : up_hom ∘ₗ (homBaseChangeMap (M := M) (N := N) S) =
      (homBaseChangeMap (M := F) (N := G) S) ∘ₗ upS :=
    homBaseChangeMap_comp_homUP gN fM S
  have h_comm_down : (homBaseChangeMap (M := M) (N := N) S) ∘ₗ downS =
      down_hom ∘ₗ (homBaseChangeMap (M := F) (N := G) S) :=
    homBaseChangeMap_comp_homDOWN fN gM S
  let k := LinearEquiv.ofBijective _ h_free
  let inv : (S ⊗[R] M →ₗ[S] S ⊗[R] N) →ₗ[S] S ⊗[R] (M →ₗ[R] N) := downS ∘ₗ (k.symm.toLinearMap ∘ₗ up_hom)
  have hcomp_du : down.comp up = LinearMap.id := homDOWN_comp_homUP gN fM fN gM hM hN
  have h_dnS_upS : ∀ y, downS (upS y) = y := fun y => by
    change LinearMap.baseChange S down (LinearMap.baseChange S up y) = y
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp_du, LinearMap.baseChange_id]
    rfl
  have h_dn_up : ∀ h y, down_hom (up_hom h) y = h y := by
    intro h y
    change (LinearMap.baseChange S fN)
        ((LinearMap.baseChange S gN) (h ((LinearMap.baseChange S fM)
          ((LinearMap.baseChange S gM) y)))) = h y
    have e1 : (LinearMap.baseChange S fM) ((LinearMap.baseChange S gM) y) = y := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hM, LinearMap.baseChange_id]; rfl
    have e2 : ∀ z, (LinearMap.baseChange S fN) ((LinearMap.baseChange S gN) z) = z := fun z => by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hN, LinearMap.baseChange_id]; rfl
    rw [e1, e2]
  have h_left : ∀ x, inv (homBaseChangeMap S x) = x := fun x => by
    refine TensorProduct.induction_on (motive := fun x => inv (homBaseChangeMap S x) = x) x ?_ ?_ ?_
    · simp
    · intro s f
      change downS (k.symm (up_hom (homBaseChangeMap S (s ⊗ₜ[R] f)))) = s ⊗ₜ[R] f
      rw [← LinearMap.comp_apply up_hom (homBaseChangeMap S), h_comm, LinearMap.comp_apply]
      change downS (k.symm (k (upS (s ⊗ₜ[R] f)))) = s ⊗ₜ[R] f
      rw [k.symm_apply_apply, h_dnS_upS]
    · intro x y hx hy; rw [map_add, map_add, hx, hy]
  have h_right : ∀ x, homBaseChangeMap S (inv x) = x := fun x => by
    apply LinearMap.ext; intro m_S
    change homBaseChangeMap S (downS (k.symm (up_hom x))) m_S = x m_S
    rw [← LinearMap.comp_apply (homBaseChangeMap S) downS, h_comm_down, LinearMap.comp_apply]
    change down_hom (k (k.symm (up_hom x))) m_S = x m_S
    rw [k.apply_symm_apply, h_dn_up]
  exact ⟨Function.LeftInverse.injective h_left, Function.RightInverse.surjective h_right⟩

/-- Formula for `homBaseChangeMap` on a pure tensor. -/
@[simp]
theorem homBaseChangeMap_tmul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (S : Type*) [CommRing S] [Algebra R S] (s : S) (f : M →ₗ[R] N) :
    homBaseChangeMap (R := R) (M := M) (N := N) S (s ⊗ₜ[R] f) =
      s • LinearMap.baseChange S f :=
  rfl

/-- Hom commutes with base change for finite projective modules. -/
noncomputable def homBaseChangeEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    (S ⊗[R] (M →ₗ[R] N)) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  LinearEquiv.ofBijective (LinearMap.tensorProduct R S M N)
    (homBaseChange_bijective S)

/-- Formula for `homBaseChangeEquiv` on a pure tensor. -/
@[simp]
theorem homBaseChangeEquiv_tmul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] (s : S) (f : M →ₗ[R] N) :
    homBaseChangeEquiv (R := R) (M := M) (N := N) S (s ⊗ₜ[R] f) =
      s • LinearMap.baseChange S f :=
  homBaseChangeMap_tmul S s f

/-- Compatibility of `homBaseChangeEquiv` with precomposition. -/
lemma homBaseChangeEquiv_precomp {S M N P : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (f : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : N →ₗ[R] P => g.comp f
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (N →ₗ[R] P) →ₗ[R] (M →ₗ[R] P))) x) =
    (homBaseChangeEquiv (R := R) (M := N) (N := P) S x) ∘ₗ
      LinearMap.baseChange S f := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.add_comp]
  | tmul s g =>
      apply LinearMap.ext
      intro y
      simp [LinearMap.baseChange_tmul, LinearMap.baseChange_comp,
        LinearMap.smul_apply]

/-- Compatibility of `homBaseChangeEquiv` with postcomposition. -/
lemma homBaseChangeEquiv_postcomp {S M N P : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (f : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : M →ₗ[R] N => f.comp g
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] P))) x) =
    LinearMap.baseChange S f ∘ₗ
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.comp_add]
  | tmul s g =>
      apply LinearMap.ext
      intro y
      simp [LinearMap.baseChange_tmul, LinearMap.baseChange_comp,
        LinearMap.smul_apply]

/-- The Hom/base-change equivalence intertwines simultaneous precomposition
and postcomposition with the corresponding base-changed maps. -/
lemma homBaseChangeEquiv_internalHomMap
    {S M' M N N' : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M'] [Module R M'] [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup N'] [Module R N'] [Module.Finite R N'] [Module.Projective R N']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (x : TensorProduct R S (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M') (N := N') S)
        ((LinearMap.baseChange S
          ((LinearMap.llcomp R M' N N' g).comp
            (LinearMap.lcomp R N f))) x) =
      (LinearMap.baseChange S g).comp
        ((homBaseChangeEquiv (R := R) (M := M) (N := N) S x).comp
          (LinearMap.baseChange S f)) := by
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hpost :
      LinearMap.llcomp R M' N N' g =
        ({ toFun := fun h : M' →ₗ[R] N => g.comp h
           map_add' := by intro h k; ext m; simp
           map_smul' := by intro r h; ext m; simp } :
          (M' →ₗ[R] N) →ₗ[R] (M' →ₗ[R] N')) := by
    ext h m
    rfl
  rw [hpost, homBaseChangeEquiv_postcomp]
  have hpre :
      LinearMap.lcomp R N f =
        ({ toFun := fun h : M →ₗ[R] N => h.comp f
           map_add' := by intro h k; ext m; simp
           map_smul' := by intro r h; ext m; simp } :
          (M →ₗ[R] N) →ₗ[R] (M' →ₗ[R] N)) := by
    ext h m
    rfl
  rw [hpre, homBaseChangeEquiv_precomp]

/-- Precomposition with the identity is the identity on Hom spaces. -/
@[simp]
lemma lcomp_id (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext g x
  rfl

/-- Postcomposition with the identity is the identity on Hom spaces. -/
@[simp]
lemma llcomp_id (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    LinearMap.llcomp R M N N (LinearMap.id : N →ₗ[R] N) =
      (LinearMap.id : (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N)) := by
  ext g x
  rfl

/-- Precomposition with a composite is the composite of the precompositions,
in reverse order (precomposition is contravariant). -/
lemma lcomp_comp {M M₂ M₃ N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) :
    LinearMap.lcomp R N (g.comp f) =
      (LinearMap.lcomp R N f).comp (LinearMap.lcomp R N g) := by
  ext h x
  rfl

/-- Postcomposition with a composite is the composite of the postcompositions.
-/
lemma llcomp_comp {M N P Q : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    (f : N →ₗ[R] P) (g : P →ₗ[R] Q) :
    LinearMap.llcomp R M N Q (g.comp f) =
      ((LinearMap.llcomp R M P Q g).comp (LinearMap.llcomp R M N P f) :
        (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] Q)) := by
  ext h x
  rfl

/-- Precomposition and postcomposition on Hom spaces commute. -/
lemma llcomp_comp_lcomp_comm {M₂ M₃ N P : Type*} [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃]
    [Module R M₃] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] P) (g : M₃ →ₗ[R] M₂) :
    (LinearMap.llcomp R M₃ N P f).comp (LinearMap.lcomp R N g) =
      (LinearMap.lcomp R P g).comp (LinearMap.llcomp R M₂ N P f) := by
  ext h x
  rfl

/-- Precomposition with the identity is the identity on the Hom/base-change
equivalence. -/
lemma homBaseChangeEquiv_precomp_id
    {S : Type*} [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S)
      ((LinearMap.baseChange S (LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M))) x) =
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S) x := by
  rw [lcomp_id, LinearMap.baseChange_id]
  simp

/-- Postcomposition with the identity is the identity on the Hom/base-change
equivalence. -/
lemma homBaseChangeEquiv_postcomp_id
    {S : Type*} [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S)
      ((LinearMap.baseChange S (LinearMap.llcomp R M N N (LinearMap.id : N →ₗ[R] N))) x) =
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S) x := by
  rw [llcomp_id, LinearMap.baseChange_id]
  simp

/-- Precomposition by `f` at the level of `homBaseChangeEquiv`, in the
`LinearMap.lcomp` formulation. -/
lemma homBaseChangeEquiv_lcomp
    {S : Type*} [CommRing S] [Algebra R S]
    {M M' N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup M'] [Module R M']
    [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M' →ₗ[R] M) (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M') (N := N) S)
      ((LinearMap.baseChange S (LinearMap.lcomp R N f)) x) =
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) ∘ₗ
        LinearMap.baseChange S f := by
  change (homBaseChangeEquiv (R := R) (M := M') (N := N) S)
    ((LinearMap.baseChange S
      ({ toFun := fun g : M →ₗ[R] N => g.comp f
         map_add' := by intro g h; ext m; simp
         map_smul' := by intro r g; ext m; simp } :
        (M →ₗ[R] N) →ₗ[R] (M' →ₗ[R] N))) x) =
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) ∘ₗ
      LinearMap.baseChange S f
  exact homBaseChangeEquiv_precomp f x

/-- Postcomposition by `g` at the level of `homBaseChangeEquiv`, in the
`LinearMap.llcomp` formulation. -/
lemma homBaseChangeEquiv_llcomp
    {S : Type*} [CommRing S] [Algebra R S]
    {M N N' : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup N'] [Module R N'] [Module.Finite R N']
    [Module.Projective R N']
    (g : N →ₗ[R] N') (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N') S)
      ((LinearMap.baseChange S (LinearMap.llcomp R M N N' g)) x) =
      LinearMap.baseChange S g ∘ₗ
        (homBaseChangeEquiv (R := R) (M := M) (N := N) S x) := by
  change (homBaseChangeEquiv (R := R) (M := M) (N := N') S)
    ((LinearMap.baseChange S
      ({ toFun := fun f : M →ₗ[R] N => g.comp f
         map_add' := by intro f h; ext m; simp
         map_smul' := by intro r f; ext m; simp } :
        (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N'))) x) =
    LinearMap.baseChange S g ∘ₗ
      (homBaseChangeEquiv (R := R) (M := M) (N := N) S x)
  exact homBaseChangeEquiv_postcomp g x

/-- Precomposition with a composite corresponds to precomposition with the
factors, in the contravariant order. -/
lemma homBaseChangeEquiv_precomp_comp
    {S : Type*} [CommRing S] [Algebra R S]
    {M M' N P : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup M'] [Module R M']
    [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (f : M' →ₗ[R] M) (g : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    (homBaseChangeEquiv (R := R) (M := M') (N := P) S)
      ((LinearMap.baseChange S (LinearMap.lcomp R P (g.comp f))) x) =
      ((homBaseChangeEquiv (R := R) (M := N) (N := P) S x) ∘ₗ
          LinearMap.baseChange S g) ∘ₗ LinearMap.baseChange S f := by
  rw [lcomp_comp, LinearMap.baseChange_comp]
  rw [LinearMap.comp_apply]
  rw [homBaseChangeEquiv_lcomp (f := f)]
  rw [homBaseChangeEquiv_lcomp (f := g)]

/-- Postcomposition with a composite corresponds to postcomposition with the
factors, in the covariant order. -/
lemma homBaseChangeEquiv_postcomp_comp
    {S : Type*} [CommRing S] [Algebra R S]
    {M N P Q : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (f : N →ₗ[R] P) (g : P →ₗ[R] Q) (x : S ⊗[R] (M →ₗ[R] N)) :
    (homBaseChangeEquiv (R := R) (M := M) (N := Q) S)
      ((LinearMap.baseChange S (LinearMap.llcomp R M N Q (g.comp f))) x) =
      (LinearMap.baseChange S g) ∘ₗ (LinearMap.baseChange S f) ∘ₗ
        (homBaseChangeEquiv (R := R) (M := M) (N := N) S) x := by
  rw [llcomp_comp, LinearMap.baseChange_comp]
  rw [LinearMap.comp_apply]
  rw [homBaseChangeEquiv_llcomp (g := g)]
  rw [homBaseChangeEquiv_llcomp (g := f)]

/-- The Hom/base-change equivalence on a pure tensor, applied to a pure
tensor: evaluation after base change. -/
lemma homBaseChangeEquiv_apply_tmul
    {S : Type*} [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (s : S) (f : M →ₗ[R] N) (s' : S) (m : M) :
    (homBaseChangeEquiv (R := R) (M := M) (N := N) S (s ⊗ₜ[R] f))
        (s' ⊗ₜ[R] m) = s • (s' ⊗ₜ[R] f m) := by
  rw [homBaseChangeEquiv_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul]
lemma homBaseChangeEquiv_baseChange_eval_apply {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] M) (y : S ⊗[R] Module.Dual R M) :
    (homBaseChangeEquiv (R := R) (M := Module.Dual R M) (N := R) S
      ((LinearMap.baseChange S (Module.Dual.eval R M)) x)) y =
    (homBaseChangeEquiv (R := R) (M := M) (N := R) S y) x := by
  induction x using TensorProduct.induction_on with
  | zero =>
      simp
  | add x z hx hz =>
      simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul s m =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
      | tmul t f =>
          rw [LinearMap.baseChange_tmul]
          rw [homBaseChangeEquiv_tmul]
          rw [homBaseChangeEquiv_tmul]
          simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, Module.Dual.eval_apply]
          change (s * t) ⊗ₜ[R] f m = (t * s) ⊗ₜ[R] f m
          rw [mul_comm]

/-- Base change preserves finite projectivity: if `P` is a finite projective
`R`-module, then `S ⊗[R] P` is a finite projective `S`-module. -/
lemma baseChange_projective {S : Type*} [CommRing S] [Algebra R S]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    Module.Projective S (TensorProduct R S P) := by
  infer_instance

end

section FaithfulBaseChange

/-- If `R → S` is injective and `M` is flat over `R`, then `m ↦ 1 ⊗ m` is
injective after base change to `S`. -/
lemma one_tmul_injective_of_injective
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hAlg : Function.Injective (algebraMap R S)) :
    Function.Injective (fun m : M => ((1 : S) ⊗ₜ[R] m : S ⊗[R] M)) := by
  let φ : R →ₗ[R] S := Algebra.linearMap R S
  have hφ : Function.Injective φ := hAlg
  have hTensor := Module.Flat.rTensor_preserves_injective_linearMap (M := M) φ hφ
  intro m₁ m₂ h
  apply (TensorProduct.lid R M).symm.injective
  apply hTensor
  simpa [φ, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul] using h

/-- Base change along an injective ring map reflects equality of linear maps
whose codomain is flat. -/
lemma linearMap_eq_of_baseChange_eq_of_injective
    {R S X Y : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module.Flat R Y]
    (hAlg : Function.Injective (algebraMap R S))
    {f g : X →ₗ[R] Y}
    (h : LinearMap.baseChange S f = LinearMap.baseChange S g) :
    f = g := by
  apply LinearMap.ext
  intro x
  apply one_tmul_injective_of_injective hAlg
  have hx := LinearMap.congr_fun h ((1 : S) ⊗ₜ[R] x)
  simpa only [LinearMap.baseChange_tmul, one_smul] using hx

end FaithfulBaseChange

/-- Base change of a finite projective module along a ring homomorphism. -/
noncomputable def FiniteProjectiveModule.baseChange {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule A) : FiniteProjectiveModule B :=
  letI : Algebra A B := f.toAlgebra
  { M := B ⊗[A] P.M
    instFinite := inferInstance
    instProjective := baseChange_projective (R := A) (S := B) (P := P.M)
  }

namespace FiniteProjectiveModule

universe uA uB uC uM

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [CommRing A] [CommRing B] [CommRing C]

/-- Scalar extension along an explicit ring homomorphism, as a functor on the
canonical category of finite projective modules. -/
noncomputable def baseChangeFunctor (f : A →+* B) :
    FiniteProjectiveModule.{uA, uM} A ⥤
      FiniteProjectiveModule.{uB, max uB uM} B where
  obj P := P.baseChange f
  map {P Q} g :=
    letI : Algebra A B := f.toAlgebra
    LinearMap.baseChange B g
  map_id P := by
    letI : Algebra A B := f.toAlgebra
    exact LinearMap.baseChange_id
  map_comp g h := by
    letI : Algebra A B := f.toAlgebra
    exact LinearMap.baseChange_comp (A := B) g h

/-- The carrier of scalar extension is the corresponding tensor product. -/
lemma baseChange_M (f : A →+* B)
    (P : FiniteProjectiveModule.{uA, uM} A) :
    (P.baseChange f).M =
      (letI : Algebra A B := f.toAlgebra
       B ⊗[A] P.M) :=
  rfl

@[simp]
lemma baseChangeFunctor_obj (f : A →+* B)
    (P : FiniteProjectiveModule.{uA, uM} A) :
    (baseChangeFunctor f).obj P = P.baseChange f :=
  rfl

@[simp]
lemma baseChangeFunctor_map (f : A →+* B)
    {P Q : FiniteProjectiveModule.{uA, uM} A} (g : P ⟶ Q) :
    (baseChangeFunctor f).map g =
      (letI : Algebra A B := f.toAlgebra
       LinearMap.baseChange B g) :=
  rfl

/-- Scalar extension is additive on morphisms. -/
noncomputable instance baseChangeFunctorAdditive (f : A →+* B) :
    (baseChangeFunctor f).Additive where
  map_add := by
    intro P Q g h
    letI : Algebra A B := f.toAlgebra
    exact LinearMap.baseChange_add g h

/-- Scalar extension along the identity ring homomorphism is naturally
isomorphic to the identity functor. -/
noncomputable def baseChangeIdIso (A : Type uA) [CommRing A] :
    baseChangeFunctor (RingHom.id A) ≅
      𝟭 (FiniteProjectiveModule.{uA, max uA uM} A) :=
  NatIso.ofComponents
    (fun P => isoOfLinearEquiv A (TensorProduct.lid A P.M))
    (fun {P Q} g => by
      apply LinearMap.ext
      intro x
      change (TensorProduct.lid A Q.M) (LinearMap.baseChange A g x) =
        (show P.M →ₗ[A] Q.M from g) (TensorProduct.lid A P.M x)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a p => simp)

/-- Iterated scalar extension is naturally isomorphic to scalar extension along
the composite ring homomorphism. -/
noncomputable def baseChangeCompIso (f : A →+* B) (g : B →+* C) :
    (baseChangeFunctor f :
        FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A ⥤
          FiniteProjectiveModule.{uB, max uA (max uB (max uC uM))} B) ⋙
      (baseChangeFunctor g :
        FiniteProjectiveModule.{uB, max uA (max uB (max uC uM))} B ⥤
          FiniteProjectiveModule.{uC, max uA (max uB (max uC uM))} C) ≅
      (baseChangeFunctor (g.comp f) :
        FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A ⥤
          FiniteProjectiveModule.{uC, max uA (max uB (max uC uM))} C) :=
  NatIso.ofComponents
    (fun P => isoOfLinearEquiv C (baseChange_assoc f g P.M))
    (fun {P Q} h => by
      letI : Algebra A B := f.toAlgebra
      letI : Algebra B C := g.toAlgebra
      letI : Algebra A C := (g.comp f).toAlgebra
      change (baseChange_assoc f g Q.M).toLinearMap.comp
          (LinearMap.baseChange C (LinearMap.baseChange B h)) =
        (LinearMap.baseChange C h).comp
          (baseChange_assoc f g P.M).toLinearMap
      exact (baseChange_assoc_naturality f g h).symm)

@[simp]
lemma baseChangeIdIso_hom (A : Type uA) [CommRing A]
    (P : FiniteProjectiveModule.{uA, max uA uM} A) :
    (baseChangeIdIso.{uA, uM} A).hom.app P =
      (TensorProduct.lid A P.M).toLinearMap :=
  rfl

@[simp]
lemma baseChangeIdIso_inv (A : Type uA) [CommRing A]
    (P : FiniteProjectiveModule.{uA, max uA uM} A) :
    (baseChangeIdIso.{uA, uM} A).inv.app P =
      (TensorProduct.lid A P.M).symm.toLinearMap :=
  rfl

@[simp]
lemma baseChangeCompIso_hom (f : A →+* B) (g : B →+* C)
    (P : FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A) :
    (baseChangeCompIso.{uA, uB, uC, uM} f g).hom.app P =
      (baseChange_assoc f g P.M).toLinearMap :=
  rfl

@[simp]
lemma baseChangeCompIso_inv (f : A →+* B) (g : B →+* C)
    (P : FiniteProjectiveModule.{uA, max uA (max uB (max uC uM))} A) :
    (baseChangeCompIso.{uA, uB, uC, uM} f g).inv.app P =
      (baseChange_assoc f g P.M).symm.toLinearMap :=
  rfl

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

/-- Scalar extension of a finite projective module object along a ring homomorphism. -/
noncomputable def baseChange {B : Type w} [CommRing B] (f : A →+* B)
    (P : FiniteProjectiveModuleCat.{u, v} A) :
    FiniteProjectiveModuleCat.{w, max w v} B :=
  letI : Algebra A B := f.toAlgebra
  letI : Module.Projective B (B ⊗[A] P) :=
    baseChange_projective (R := A) (S := B) (P := P)
  of B (B ⊗[A] P)

end FiniteProjectiveModuleCat

end Novikov.Miscellany
