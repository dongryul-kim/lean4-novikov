module

public import Novikov.Isocrystal.Abstract.Category
public import Novikov.LinearAlgebra.Projective -- shake: keep (finite projective modules)
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (fixed coefficients)
public import Novikov.LinearAlgebra.Semilinear.BaseChange

/-!
# Extended abstract isocrystal coefficients

This file adds a fixed base-ring extension to a ring with automorphism, defines
compatible morphisms between such extensions, and constructs constant
semilinear modules by scalar extension from the fixed base ring. The extension
data do not assert that the base ring is the entire fixed subring.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Isocrystal.Abstract

open Novikov.LinearAlgebra

universe u v w x u₀ v₀ w₀ x₀

/-- A ring with automorphism together with a base-ring extension fixed pointwise
by the distinguished automorphism. -/
structure ExtendedRingWithAut extends RingWithAut.{u} where
  /-- The base ring whose image is fixed by the distinguished automorphism. -/
  R₀ : Type v
  /-- The commutative-ring structure on the base ring. -/
  [instCommRing₀ : CommRing R₀]
  /-- The extension from the base ring to the main ring. -/
  ι : R₀ →+* R
  /-- The distinguished automorphism fixes the image of the base ring. -/
  fixes : RingEquivFixes σ ι

attribute [instance] ExtendedRingWithAut.instCommRing₀

namespace ExtendedRingWithAut

/-- A compatible morphism between extended rings with automorphism. -/
@[ext]
structure Hom (E : ExtendedRingWithAut.{u, u₀})
    (D : ExtendedRingWithAut.{v, v₀}) where
  /-- The morphism on the main rings. -/
  toRingWithAutHom : RingWithAut.Hom E.toRingWithAut D.toRingWithAut
  /-- The morphism on the fixed base rings. -/
  toRingHom₀ : E.R₀ →+* D.R₀
  /-- Compatibility with the two base-ring extensions. -/
  comm_ι : toRingWithAutHom.toRingHom.comp E.ι = D.ι.comp toRingHom₀

namespace Hom

/-- The identity morphism of an extended ring with automorphism. -/
def id (E : ExtendedRingWithAut.{u, u₀}) : Hom E E where
  toRingWithAutHom := RingWithAut.Hom.id E.toRingWithAut
  toRingHom₀ := RingHom.id E.R₀
  comm_ι := rfl

/-- Composition of morphisms of extended rings with automorphism. -/
def comp {E : ExtendedRingWithAut.{u, u₀}}
    {D : ExtendedRingWithAut.{v, v₀}} {H : ExtendedRingWithAut.{w, w₀}}
    (G : Hom D H) (F : Hom E D) : Hom E H where
  toRingWithAutHom := G.toRingWithAutHom.comp F.toRingWithAutHom
  toRingHom₀ := G.toRingHom₀.comp F.toRingHom₀
  comm_ι := by
    change (G.toRingWithAutHom.toRingHom.comp F.toRingWithAutHom.toRingHom).comp E.ι = _
    rw [RingHom.comp_assoc, F.comm_ι, ← RingHom.comp_assoc, G.comm_ι,
      RingHom.comp_assoc]

@[simp]
lemma id_toRingWithAutHom (E : ExtendedRingWithAut.{u, u₀}) :
    (id E).toRingWithAutHom = RingWithAut.Hom.id E.toRingWithAut := rfl

@[simp]
lemma id_toRingHom₀ (E : ExtendedRingWithAut.{u, u₀}) :
    (id E).toRingHom₀ = RingHom.id E.R₀ := rfl

@[simp]
lemma comp_toRingWithAutHom {E : ExtendedRingWithAut.{u, u₀}}
    {D : ExtendedRingWithAut.{v, v₀}} {H : ExtendedRingWithAut.{w, w₀}}
    (G : Hom D H) (F : Hom E D) :
    (G.comp F).toRingWithAutHom = G.toRingWithAutHom.comp F.toRingWithAutHom := rfl

@[simp]
lemma comp_toRingHom₀ {E : ExtendedRingWithAut.{u, u₀}}
    {D : ExtendedRingWithAut.{v, v₀}} {H : ExtendedRingWithAut.{w, w₀}}
    (G : Hom D H) (F : Hom E D) :
    (G.comp F).toRingHom₀ = G.toRingHom₀.comp F.toRingHom₀ := rfl

/-- Pointwise compatibility with the base-ring extensions. -/
lemma comm_ι_apply {E : ExtendedRingWithAut.{u, u₀}}
    {D : ExtendedRingWithAut.{v, v₀}} (F : Hom E D) (r : E.R₀) :
    F.toRingWithAutHom.toRingHom (E.ι r) = D.ι (F.toRingHom₀ r) :=
  DFunLike.congr_fun F.comm_ι r

@[simp]
lemma id_comp {E : ExtendedRingWithAut.{u, u₀}}
    {D : ExtendedRingWithAut.{v, v₀}} (F : Hom E D) :
    (id D).comp F = F := by
  ext <;> rfl

@[simp]
lemma comp_id {E : ExtendedRingWithAut.{u, u₀}}
    {D : ExtendedRingWithAut.{v, v₀}} (F : Hom E D) :
    F.comp (id E) = F := by
  ext <;> rfl

lemma comp_assoc {E : ExtendedRingWithAut.{u, u₀}}
    {D : ExtendedRingWithAut.{v, v₀}} {H : ExtendedRingWithAut.{w, w₀}}
    {X : ExtendedRingWithAut.{x, x₀}}
    (K : Hom H X) (G : Hom D H) (F : Hom E D) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  ext <;> rfl

end Hom

/-- The subring fixed by the distinguished automorphism. -/
def fixedRing (E : ExtendedRingWithAut.{u, u₀}) : Subring E.R :=
  E.σ.toRingHom.eqLocus (RingHom.id E.R)

/-- The canonical map from the designated base ring to the fixed subring. -/
def fixedRingMap (E : ExtendedRingWithAut.{u, u₀}) : E.R₀ →+* E.fixedRing :=
  E.ι.codRestrict E.fixedRing fun r => by
    change E.σ (E.ι r) = E.ι r
    exact E.fixes.apply r

@[simp]
lemma coe_fixedRingMap (E : ExtendedRingWithAut.{u, u₀}) (r : E.R₀) :
    (E.fixedRingMap r : E.R) = E.ι r :=
  rfl

/-- The designated base ring is effective as the fixed ring. -/
def IsFixedRing (E : ExtendedRingWithAut.{u, u₀}) : Prop :=
  Function.Bijective E.fixedRingMap

/-- The fixed subring is also the additive kernel of `id - σ`. -/
lemma fixedRing_toAddSubgroup_eq_ker (E : ExtendedRingWithAut.{u, u₀}) :
    E.fixedRing.toAddSubgroup =
      AddMonoidHom.ker
        (AddMonoidHom.id E.R - E.σ.toAddEquiv.toAddMonoidHom) := by
  ext r
  change E.σ r = r ↔ r - E.σ r = 0
  rw [sub_eq_zero]
  exact eq_comm

namespace IsFixedRing

/-- An effective fixed-ring extension has injective augmentation. -/
lemma injective_ι {E : ExtendedRingWithAut.{u, u₀}} (hE : E.IsFixedRing) :
    Function.Injective E.ι := by
  intro a b hab
  apply hE.1
  apply Subtype.ext
  exact hab

/-- Every fixed coefficient comes from the designated base ring. -/
lemma exists_eq_ι {E : ExtendedRingWithAut.{u, u₀}} (hE : E.IsFixedRing)
    {r : E.R} (hr : E.σ r = r) :
    ∃ a : E.R₀, r = E.ι a := by
  let z : E.fixedRing := ⟨r, hr⟩
  rcases hE.2 z with ⟨a, ha⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

end IsFixedRing
end ExtendedRingWithAut

section Algebra

variable (E : ExtendedRingWithAut.{u, u₀}) [a : Algebra E.R₀ E.R]
    (ha : algebraMap E.R₀ E.R = E.ι)

/-- Form a constant object using an existing scalar action on the coefficient ring.
Keeping that action makes the tensor product compute without transporting its elements. -/
noncomputable def constantSemilinearModuleOfAlgebra (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    SemilinearModule.{u, max u v} E.toRingWithAut where
  M := E.R ⊗[E.R₀] P.M
  semilinearAut := baseChangeSemilinearSelfEquivOfAlgebra (R := E.R₀) E.σ
    (by rw [ha]; exact E.fixes) P.M

/-- Scalar extension to constant objects, retaining the chosen algebra instance. -/
noncomputable def constantSemilinearModuleFunctorOfAlgebra :
    FiniteProjectiveModule.{u₀, v} E.R₀ ⥤ SemilinearModule.{u, max u v} E.toRingWithAut where
  obj := constantSemilinearModuleOfAlgebra E ha
  map f :=
    { toLinearMap := LinearMap.baseChange E.R f
      commute := by
        have he : a = E.ι.toAlgebra := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
        subst a
        exact baseChangeSemilinearSelfEquiv_baseChangeMap E.ι E.σ E.fixes f }
  map_id P := by
    apply SemilinearModule.hom_ext
    exact LinearMap.baseChange_id
  map_comp f g := by
    apply SemilinearModule.hom_ext
    exact LinearMap.baseChange_comp (A := E.R) f g

end Algebra

/-- The constant semilinear module associated to a finite-projective module over
an extended coefficient object's fixed base ring. -/
noncomputable def constantSemilinearModule
    (E : ExtendedRingWithAut.{u, u₀})
    (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    SemilinearModule.{u, max u v} E.toRingWithAut :=
  letI : Algebra E.R₀ E.R := E.ι.toAlgebra
  constantSemilinearModuleOfAlgebra E rfl P

/-- The carrier of an extended constant semilinear module is scalar extension. -/
lemma constantSemilinearModule_M
    (E : ExtendedRingWithAut.{u, u₀})
    (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModule E P).M =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.R ⊗[E.R₀] P.M) :=
  rfl

/-- The semilinear action on a constant object acts on the tensor coefficient. -/
lemma constantSemilinearModule_semilinearAut_tmul
    (E : ExtendedRingWithAut.{u, u₀})
    (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (p : P.M) :
    (constantSemilinearModule E P).semilinearAut
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.σ r ⊗ₜ[E.R₀] p) :=
  baseChangeSemilinearSelfEquiv_tmul E.ι E.σ E.fixes P.M r p

/-- The inverse semilinear action on a constant object acts on the tensor
coefficient by the inverse ring automorphism. -/
lemma constantSemilinearModule_semilinearAut_symm_tmul
    (E : ExtendedRingWithAut.{u, u₀})
    (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (p : P.M) :
    (constantSemilinearModule E P).semilinearAut.symm
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.σ.symm r ⊗ₜ[E.R₀] p) := by
  apply (constantSemilinearModule E P).semilinearAut.injective
  erw [(constantSemilinearModule E P).semilinearAut.apply_symm_apply]

/-- Scalar extension of a finite-projective morphism as a morphism between
constant semilinear modules. -/
noncomputable def constantSemilinearModuleMap
    (E : ExtendedRingWithAut.{u, u₀})
    {P Q : FiniteProjectiveModule.{u₀, v} E.R₀} (f : P ⟶ Q) :
    constantSemilinearModule E P ⟶ constantSemilinearModule E Q :=
  letI : Algebra E.R₀ E.R := E.ι.toAlgebra
  (constantSemilinearModuleFunctorOfAlgebra E rfl).map f

@[simp]
lemma constantSemilinearModuleMap_toLinearMap
    (E : ExtendedRingWithAut.{u, u₀})
    {P Q : FiniteProjectiveModule.{u₀, v} E.R₀} (f : P ⟶ Q) :
    (constantSemilinearModuleMap E f).toLinearMap =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       LinearMap.baseChange E.R f) :=
  rfl

@[simp]
lemma constantSemilinearModuleMap_tmul
    (E : ExtendedRingWithAut.{u, u₀})
    {P Q : FiniteProjectiveModule.{u₀, v} E.R₀} (f : P ⟶ Q)
    (r : E.R) (p : P.M) :
    constantSemilinearModuleMap E f
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r ⊗ₜ[E.R₀] (show P.M →ₗ[E.R₀] Q.M from f) p) := by
  let : Algebra E.R₀ E.R := E.ι.toAlgebra
  exact LinearMap.baseChange_tmul
    (show P.M →ₗ[E.R₀] Q.M from f) r p

/-- Constant semilinear modules form a functor from finite-projective modules
on the fixed base ring. -/
noncomputable def constantSemilinearModuleFunctor
    (E : ExtendedRingWithAut.{u, u₀}) :
    FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
      SemilinearModule.{u, max u v} E.toRingWithAut :=
  letI : Algebra E.R₀ E.R := E.ι.toAlgebra
  constantSemilinearModuleFunctorOfAlgebra E rfl

lemma constantSemilinearModuleFunctor_obj
    (E : ExtendedRingWithAut.{u, u₀})
    (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleFunctor E).obj P =
      constantSemilinearModule E P :=
  rfl

@[simp]
lemma constantSemilinearModuleFunctor_map
    (E : ExtendedRingWithAut.{u, u₀})
    {P Q : FiniteProjectiveModule.{u₀, v} E.R₀} (f : P ⟶ Q) :
    (constantSemilinearModuleFunctor E).map f =
      constantSemilinearModuleMap E f :=
  rfl

/-- The constant semilinear-module functor is additive. -/
noncomputable instance constantSemilinearModuleFunctorAdditive
    (E : ExtendedRingWithAut.{u, u₀}) :
    (constantSemilinearModuleFunctor E :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).Additive where
  map_add := by
    intro P Q f g
    apply SemilinearModule.hom_ext
    let : Algebra E.R₀ E.R := E.ι.toAlgebra
    exact LinearMap.baseChange_add f g

end Novikov.Isocrystal.Abstract
