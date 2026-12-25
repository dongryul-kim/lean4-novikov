module

public import Novikov.Isocrystal.Abstract.Basic

/-!
# The category of abstract semilinear modules

This file equips finite-projective semilinear modules with their category and
preadditive structures. The object, raw Hom, and raw function interface remain
in `Novikov.Isocrystal.Abstract.Basic` so coefficient and constant constructions
can use them without importing categorical instance elaboration.
-/

@[expose] public section

open CategoryTheory

namespace Novikov.Isocrystal.Abstract

universe u v

namespace SemilinearModule

variable {C : RingWithAut.{u}}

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
    FunLike (M ⟶ N) M.M N.M where
  coe f := f.toLinearMap
  coe_injective f g h := by
    apply hom_ext
    apply LinearMap.ext
    intro x
    exact congrFun h x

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

end SemilinearModule
end Novikov.Isocrystal.Abstract
