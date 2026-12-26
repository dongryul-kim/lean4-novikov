module

public import Novikov.Isocrystal.Abstract.Basic
public import Novikov.LinearAlgebra.Projective -- shake: keep (forgetful functor)
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Tactic.Simps.Basic

/-!
# The category of abstract semilinear modules

This file equips finite-projective semilinear modules with their category and
preadditive structures. The additive functor `SemilinearModule.fixedSectionsFunctor` takes
fixed vectors of the semilinear automorphism. The object, raw Hom, and function interface remain
in `Novikov.Isocrystal.Abstract.Basic` so coefficient and constant constructions
can use them without importing categorical instance elaboration.
-/

@[expose] public section

open CategoryTheory

namespace Novikov.Isocrystal.Abstract

universe u v

namespace SemilinearModule

open Novikov.LinearAlgebra

variable {C : RingWithAut.{u}} {M N P : SemilinearModule.{u, v} C}

/-- Semilinear modules and their compatible linear maps form a category. -/
noncomputable instance : Category (SemilinearModule.{u, v} C) where
  Hom := Hom
  id M :=
    { toLinearMap := LinearMap.id
      commute := fun _ => rfl }
  comp f g :=
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      commute := by
        intro x
        simp only [LinearMap.comp_apply]
        rw [g.commute, f.commute] }
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc f g h := by ext; rfl

/-- Categorical semilinear-module morphisms act on their underlying modules
without requiring reduction of the category instance during typeclass search. -/
noncomputable instance homFunLike (M N : SemilinearModule.{u, v} C) :
    FunLike (M ⟶ N) M.M N.M :=
  Hom.funLike M N

instance : LinearMapClass (M ⟶ N) C.R M.M N.M :=
  inferInstanceAs (LinearMapClass (Hom M N) C.R M.M N.M)

@[simp]
lemma id_apply (x : M.M) : (𝟙 M) x = x := rfl

@[simp]
lemma comp_apply (f : M ⟶ N) (g : N ⟶ P) (x : M.M) : (f ≫ g) x = g (f x) := rfl

@[simp]
lemma id_toLinearMap (M : SemilinearModule.{u, v} C) :
    (𝟙 M : Hom M M).toLinearMap = LinearMap.id :=
  rfl

@[simp]
lemma comp_toLinearMap {M N P : SemilinearModule.{u, v} C}
    (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

noncomputable instance (M N : SemilinearModule.{u, v} C) : Zero (M ⟶ N) where
  zero :=
    { toLinearMap := 0
      commute := by
        intro x
        simp only [LinearMap.zero_apply, map_zero] }

noncomputable instance (M N : SemilinearModule.{u, v} C) : Add (M ⟶ N) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      commute := by
        intro x
        simp only [LinearMap.add_apply, map_add, f.commute, g.commute] }

noncomputable instance (M N : SemilinearModule.{u, v} C) : Neg (M ⟶ N) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      commute := by
        intro x
        simp only [LinearMap.neg_apply, map_neg, f.commute] }

noncomputable instance (M N : SemilinearModule.{u, v} C) : Sub (M ⟶ N) where
  sub f g :=
    { toLinearMap := f.toLinearMap - g.toLinearMap
      commute := by
        intro x
        simp only [LinearMap.sub_apply, map_sub, f.commute, g.commute] }

noncomputable instance (M N : SemilinearModule.{u, v} C) : SMul ℕ (M ⟶ N) where
  smul n f :=
    { toLinearMap := n • f.toLinearMap
      commute := by
        intro x
        simp only [LinearMap.smul_apply, map_nsmul, f.commute] }

noncomputable instance (M N : SemilinearModule.{u, v} C) : SMul ℤ (M ⟶ N) where
  smul n f :=
    { toLinearMap := n • f.toLinearMap
      commute := by
        intro x
        simp only [LinearMap.smul_apply, map_zsmul, f.commute] }

@[simp]
lemma zero_toLinearMap (M N : SemilinearModule.{u, v} C) :
    (0 : M ⟶ N).toLinearMap = 0 :=
  rfl

@[simp]
lemma add_toLinearMap {M N : SemilinearModule.{u, v} C} (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  rfl

@[simp]
lemma neg_toLinearMap {M N : SemilinearModule.{u, v} C} (f : M ⟶ N) :
    (-f).toLinearMap = -f.toLinearMap :=
  rfl

@[simp]
lemma sub_toLinearMap {M N : SemilinearModule.{u, v} C} (f g : M ⟶ N) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap :=
  rfl

@[simp]
lemma nsmul_toLinearMap {M N : SemilinearModule.{u, v} C}
    (n : ℕ) (f : M ⟶ N) :
    (n • f).toLinearMap = n • f.toLinearMap :=
  rfl

@[simp]
lemma zsmul_toLinearMap {M N : SemilinearModule.{u, v} C}
    (n : ℤ) (f : M ⟶ N) :
    (n • f).toLinearMap = n • f.toLinearMap :=
  rfl

@[simp]
lemma zero_apply (x : M.M) : (0 : M ⟶ N) x = 0 := rfl

@[simp]
lemma add_apply (f g : M ⟶ N) (x : M.M) : (f + g) x = f x + g x := rfl

@[simp]
lemma sub_apply (f g : M ⟶ N) (x : M.M) : (f - g) x = f x - g x := rfl

@[simp]
lemma neg_apply (f : M ⟶ N) (x : M.M) : (-f) x = -f x := rfl

noncomputable instance homGroup (M N : SemilinearModule.{u, v} C) :
    AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f => f.toLinearMap)
    (fun f g h => by apply hom_ext; exact h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Semilinear modules and their compatible linear maps form a preadditive category. -/
noncomputable instance : Preadditive (SemilinearModule.{u, v} C) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ f g h := by
    apply hom_ext
    exact LinearMap.comp_add _ _ _
  comp_add _ _ _ f g h := by
    apply hom_ext
    exact LinearMap.add_comp _ _ _

/-- Forget the semilinear automorphism but retain finite projectivity. -/
@[simps obj map]
noncomputable def forgetAut (C : RingWithAut.{u}) :
    SemilinearModule.{u, v} C ⥤ FiniteProjectiveModule.{u, v} C.R where
  obj M := M.toFiniteProjectiveModule
  map f := f.toLinearMap

instance : (forgetAut.{u, v} C).Faithful where
  map_injective := fun {_ _ f g} h => hom_ext f g h

instance : (forgetAut.{u, v} C).Additive where
  map_add := rfl

/-- The linear equivalence underlying an isomorphism of semilinear modules. -/
noncomputable def isoToLinearEquiv (e : M ≅ N) : M.M ≃ₗ[C.R] N.M :=
  FiniteProjectiveModule.isoToLinearEquiv C.R ((forgetAut C).mapIso e)

@[simp]
lemma isoToLinearEquiv_toLinearMap (e : M ≅ N) :
    (isoToLinearEquiv e).toLinearMap = e.hom.toLinearMap := rfl

@[simp]
lemma isoToLinearEquiv_symm_toLinearMap (e : M ≅ N) :
    (isoToLinearEquiv e).symm.toLinearMap = e.inv.toLinearMap := rfl

@[simp]
lemma isoToLinearEquiv_apply (e : M ≅ N) (x : M.M) : isoToLinearEquiv e x = e.hom x := rfl

@[simp]
lemma isoToLinearEquiv_symm_apply (e : M ≅ N) (x : N.M) :
    (isoToLinearEquiv e).symm x = e.inv x := rfl

/-- Bundle a compatible linear equivalence. Compatibility of the inverse follows
by injectivity, so it need not be proved separately. -/
noncomputable def isoOfLinearEquiv {M N : SemilinearModule.{u, v} C}
    (e : M.M ≃ₗ[C.R] N.M) (h : ∀ x, N.semilinearAut (e x) = e (M.semilinearAut x)) :
    M ≅ N where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, by
    intro y
    apply e.injective
    change e (M.semilinearAut (e.symm y)) = e (e.symm (N.semilinearAut y))
    rw [← h, e.apply_symm_apply, e.apply_symm_apply]⟩
  hom_inv_id := hom_ext _ _ (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext _ _ (LinearMap.ext e.apply_symm_apply)

variable (e : M.M ≃ₗ[C.R] N.M) (h : ∀ x, N.semilinearAut (e x) = e (M.semilinearAut x))

@[simp]
lemma isoOfLinearEquiv_hom_toLinearMap :
    (isoOfLinearEquiv e h).hom.toLinearMap = e.toLinearMap := rfl

@[simp]
lemma isoOfLinearEquiv_inv_toLinearMap :
    (isoOfLinearEquiv e h).inv.toLinearMap = e.symm.toLinearMap := rfl

@[simp]
lemma isoOfLinearEquiv_hom_apply (x : M.M) : (isoOfLinearEquiv e h).hom x = e x := rfl

@[simp]
lemma isoOfLinearEquiv_inv_apply (x : N.M) : (isoOfLinearEquiv e h).inv x = e.symm x := rfl

@[simp]
lemma isoToLinearEquiv_isoOfLinearEquiv : isoToLinearEquiv (isoOfLinearEquiv e h) = e := by
  ext
  rfl

@[simp]
lemma isoOfLinearEquiv_isoToLinearEquiv (i : M ≅ N) :
    isoOfLinearEquiv (isoToLinearEquiv i) i.hom.commute = i := by
  apply Iso.ext
  exact Hom.ext fun _ => rfl

/-! ## Fixed sections -/

/-- The fixed vectors of a semilinear automorphism form an additive subgroup.
They need not be closed under arbitrary scalars in `C.R`. -/
noncomputable def fixedSections (M : SemilinearModule.{u, v} C) : AddSubgroup M.M :=
  M.semilinearAut.toLinearMap.toAddMonoidHom.eqLocus (AddMonoidHom.id _)

@[simp]
lemma mem_fixedSections (x : M.M) : x ∈ M.fixedSections ↔ M.semilinearAut x = x := Iff.rfl

/-- An equivariant map preserves fixed vectors. -/
lemma Hom.map_fixed (f : M ⟶ N) {x : M.M} (hx : M.semilinearAut x = x) :
    N.semilinearAut (f x) = f x :=
  (f.commute_apply x).trans (congrArg f hx)

/-- The restriction of an equivariant map to fixed sections. -/
noncomputable def Hom.mapFixedSections (f : M ⟶ N) : M.fixedSections →+ N.fixedSections :=
  (f.toLinearMap.toAddMonoidHom.comp M.fixedSections.subtype).codRestrict N.fixedSections
    fun x => f.map_fixed x.property

@[simp]
lemma Hom.coe_mapFixedSections (f : M ⟶ N) (x : M.fixedSections) :
    (f.mapFixedSections x : N.M) = f x := rfl

/-- Taking fixed sections as an additive functor. -/
@[simps obj map]
noncomputable def fixedSectionsFunctor (C : RingWithAut.{u}) :
    SemilinearModule.{u, v} C ⥤ AddCommGrpCat.{v} where
  obj M := AddCommGrpCat.of M.fixedSections
  map f := AddCommGrpCat.ofHom f.mapFixedSections
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (fixedSectionsFunctor.{u, v} C).Additive where
  map_add := rfl

/-- An isomorphism of semilinear modules identifies their fixed sections. -/
noncomputable def fixedSectionsCongr (i : M ≅ N) : M.fixedSections ≃+ N.fixedSections :=
  ((fixedSectionsFunctor C).mapIso i).addCommGroupIsoToAddEquiv

@[simp]
lemma coe_fixedSectionsCongr_apply (i : M ≅ N) (x : M.fixedSections) :
    (fixedSectionsCongr i x : N.M) = i.hom x := rfl

@[simp]
lemma coe_fixedSectionsCongr_symm_apply (i : M ≅ N) (x : N.fixedSections) :
    ((fixedSectionsCongr i).symm x : M.M) = i.inv x := rfl

end SemilinearModule
end Novikov.Isocrystal.Abstract
