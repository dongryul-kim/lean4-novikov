module

public import Novikov.Descent.Abstract.Descent.Basic
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
public import Novikov.LinearAlgebra.LinearMap -- shake: keep (inverting a square)
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The preadditive category of descent data and its isomorphisms
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

variable {C : CosimplicialRing}

namespace DescentDatum

/-- The category of descent data. -/
noncomputable instance : Category (DescentDatum C) where
  Hom := Hom
  id _ := ⟨LinearMap.id, by simp⟩
  comp f g :=
    { toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
      commute_φ := by
        rw [baseChangeMap_comp, baseChangeMap_comp, ← LinearMap.comp_assoc, g.commute_φ,
          LinearMap.comp_assoc, f.commute_φ, ← LinearMap.comp_assoc] }
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc f g h := by ext; rfl

/-- Categorical descent morphisms act on their underlying modules without
requiring reduction of the category instance during typeclass search. -/
noncomputable instance homFunLike (M N : DescentDatum C) :
    FunLike (M ⟶ N) M.M N.M :=
  Hom.funLike M N

/-- The categorical form of `Hom.commute_delta`, so `simp` also matches the coercion
from `M ⟶ N` without unfolding the category instance. -/
@[simp]
lemma commute_delta {M N : DescentDatum C} (f : M ⟶ N) (m : M.M) :
    N.delta (f m) = baseChangeMap C.π₂ f.toLinearMap (M.delta m) :=
  f.commute_delta m

/-- Construct a descent morphism by proving compatibility only on generators. -/
def homOfUnit {M N : DescentDatum C} (u : M.M →ₗ[C.R₁] N.M)
    (h : ∀ m, N.delta (u m) = baseChangeMap C.π₂ u (M.delta m)) : M ⟶ N where
  toLinearMap := u
  commute_φ := (commute_φ_iff u).mpr h

@[simp]
lemma homOfUnit_toLinearMap {M N : DescentDatum C} (u : M.M →ₗ[C.R₁] N.M)
    (h : ∀ m, N.delta (u m) = baseChangeMap C.π₂ u (M.delta m)) :
    (homOfUnit u h : M ⟶ N).toLinearMap = u := rfl

@[simp]
lemma homOfUnit_apply {M N : DescentDatum C} (u : M.M →ₗ[C.R₁] N.M)
    (h : ∀ m, N.delta (u m) = baseChangeMap C.π₂ u (M.delta m)) (m : M.M) :
    (homOfUnit u h : M ⟶ N) m = u m := rfl

@[simp]
lemma id_toLinearMap (M : DescentDatum C) :
    (𝟙 M : Hom M M).toLinearMap = LinearMap.id :=
  rfl

@[simp]
lemma comp_toLinearMap {M N P : DescentDatum C} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

/-- Compatible maps form the equalizer of the two additive paths around the descent square. -/
private noncomputable def compatibleMaps (M N : DescentDatum C) :
    AddSubgroup (M.M →ₗ[C.R₁] N.M) :=
  AddMonoidHom.eqLocus
    (AddMonoidHom.mk' (fun u => N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ u)
      (by intros; simp [baseChangeMap, LinearMap.comp_add]))
    (AddMonoidHom.mk' (fun u => baseChangeMap C.π₂ u ∘ₗ M.φ.toLinearMap)
      (by intros; simp [baseChangeMap, LinearMap.add_comp]))

noncomputable instance (M N : DescentDatum C) : Zero (M ⟶ N) where
  zero := ⟨0, by exact (compatibleMaps M N).zero_mem⟩

noncomputable instance (M N : DescentDatum C) : Add (M ⟶ N) where
  add f g := ⟨f.toLinearMap + g.toLinearMap,
    by exact (compatibleMaps M N).add_mem f.commute_φ g.commute_φ⟩

noncomputable instance (M N : DescentDatum C) : Neg (M ⟶ N) where
  neg f := ⟨-f.toLinearMap, by exact (compatibleMaps M N).neg_mem f.commute_φ⟩

noncomputable instance (M N : DescentDatum C) : Sub (M ⟶ N) where
  sub f g := ⟨f.toLinearMap - g.toLinearMap,
    by exact (compatibleMaps M N).sub_mem f.commute_φ g.commute_φ⟩

@[simp]
lemma zero_toLinearMap (M N : DescentDatum C) :
    (0 : M ⟶ N).toLinearMap = 0 :=
  rfl

@[simp]
lemma add_toLinearMap {M N : DescentDatum C} (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  rfl

@[simp]
lemma neg_toLinearMap {M N : DescentDatum C} (f : M ⟶ N) :
    (-f).toLinearMap = -f.toLinearMap :=
  rfl

@[simp]
lemma sub_toLinearMap {M N : DescentDatum C} (f g : M ⟶ N) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap :=
  rfl

noncomputable instance (M N : DescentDatum C) : SMul ℕ (M ⟶ N) where
  smul n f := ⟨n • f.toLinearMap, by exact (compatibleMaps M N).nsmul_mem f.commute_φ n⟩

@[simp]
lemma nsmul_toLinearMap {M N : DescentDatum C} (n : ℕ) (f : M ⟶ N) :
    (n • f).toLinearMap = n • f.toLinearMap :=
  rfl

noncomputable instance (M N : DescentDatum C) : SMul ℤ (M ⟶ N) where
  smul n f := ⟨n • f.toLinearMap, by exact (compatibleMaps M N).zsmul_mem f.commute_φ n⟩

@[simp]
lemma zsmul_toLinearMap {M N : DescentDatum C} (n : ℤ) (f : M ⟶ N) :
    (n • f).toLinearMap = n • f.toLinearMap :=
  rfl

noncomputable instance homGroup (M N : DescentDatum C) : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f => f.toLinearMap)
    (fun f g h => by apply hom_ext; exact h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Descent data and their compatible linear maps form a preadditive category. -/
noncomputable instance : Preadditive (DescentDatum C) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ f g h := by
    apply hom_ext
    exact LinearMap.comp_add _ _ _
  comp_add _ _ _ f g h := by
    apply hom_ext
    exact LinearMap.add_comp _ _ _

/-- A morphism of descent data whose underlying linear map is an equivalence
induces an isomorphism of descent data. -/
noncomputable def isoOfLinearEquiv {M N : DescentDatum C}
    (f : M ⟶ N) (e : M.M ≃ₗ[C.R₁] N.M)
    (h : f.toLinearMap = e.toLinearMap) : M ≅ N where
  hom := f
  inv :=
    { toLinearMap := e.symm.toLinearMap
      commute_φ := by
        let B := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
          LinearEquiv.baseChange C.R₁ C.R₂ _ _ e
        let D := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
          LinearEquiv.baseChange C.R₁ C.R₂ _ _ e
        have hf := f.commute_φ
        rw [h] at hf
        exact Novikov.LinearAlgebra.linearMap_comp_symm_of_comp (B := B) (C := D) hf }
  hom_inv_id := by
    apply DescentDatum.hom_ext
    change e.symm.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id
    rw [h]
    exact e.symm_comp
  inv_hom_id := by
    apply DescentDatum.hom_ext
    change f.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id
    rw [h]
    exact e.comp_symm

@[simp]
lemma isoOfLinearEquiv_hom_toLinearMap {M N : DescentDatum C}
    (f : M ⟶ N) (e : M.M ≃ₗ[C.R₁] N.M)
    (h : f.toLinearMap = e.toLinearMap) :
    (isoOfLinearEquiv f e h).hom.toLinearMap = f.toLinearMap :=
  rfl

@[simp]
lemma isoOfLinearEquiv_inv_toLinearMap {M N : DescentDatum C}
    (f : M ⟶ N) (e : M.M ≃ₗ[C.R₁] N.M)
    (h : f.toLinearMap = e.toLinearMap) :
    (isoOfLinearEquiv f e h).inv.toLinearMap = e.symm.toLinearMap :=
  rfl

@[simp]
lemma isoOfLinearEquiv_hom_apply {M N : DescentDatum C}
    (f : M ⟶ N) (e : M.M ≃ₗ[C.R₁] N.M)
    (h : f.toLinearMap = e.toLinearMap) (x : M.M) :
    (isoOfLinearEquiv f e h).hom x = f x :=
  rfl

@[simp]
lemma isoOfLinearEquiv_inv_apply {M N : DescentDatum C}
    (f : M ⟶ N) (e : M.M ≃ₗ[C.R₁] N.M)
    (h : f.toLinearMap = e.toLinearMap) (x : N.M) :
    (isoOfLinearEquiv f e h).inv x = e.symm x :=
  rfl

/-- The underlying linear equivalence of an isomorphism of descent data. -/
noncomputable def isoToLinearEquiv {M N : DescentDatum C} (e : M ≅ N) :
    M.M ≃ₗ[C.R₁] N.M :=
  LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
    (congrArg Hom.toLinearMap e.inv_hom_id)
    (congrArg Hom.toLinearMap e.hom_inv_id)

@[simp]
lemma isoToLinearEquiv_toLinearMap {M N : DescentDatum C} (e : M ≅ N) :
    (isoToLinearEquiv e).toLinearMap = e.hom.toLinearMap :=
  rfl

@[simp]
lemma isoToLinearEquiv_symm_toLinearMap {M N : DescentDatum C} (e : M ≅ N) :
    (isoToLinearEquiv e).symm.toLinearMap = e.inv.toLinearMap :=
  rfl

@[simp]
lemma isoToLinearEquiv_apply {M N : DescentDatum C} (e : M ≅ N) (x : M.M) :
    isoToLinearEquiv e x = e.hom x :=
  rfl

@[simp]
lemma isoToLinearEquiv_symm_apply {M N : DescentDatum C}
    (e : M ≅ N) (x : N.M) :
    (isoToLinearEquiv e).symm x = e.inv x :=
  rfl

/-- A descent isomorphism identifies the additive groups of fixed sections. -/
noncomputable def fixedSectionsCongr {M N : DescentDatum C} (e : M ≅ N) :
    M.fixedSections ≃+ N.fixedSections where
  toFun := e.hom.mapFixedSections
  invFun := e.inv.mapFixedSections
  left_inv x := Subtype.ext ((isoToLinearEquiv e).symm_apply_apply x)
  right_inv y := Subtype.ext ((isoToLinearEquiv e).apply_symm_apply y)
  map_add' := map_add e.hom.mapFixedSections

@[simp]
lemma coe_fixedSectionsCongr_apply {M N : DescentDatum C} (e : M ≅ N) (x : M.fixedSections) :
    (fixedSectionsCongr e x : N.M) = e.hom x := rfl

/-- The carrier equivalence of a descent isomorphism satisfies the forward
descent square. -/
lemma isoToLinearEquiv_commute_φ {M N : DescentDatum C} (e : M ≅ N) :
    N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ (isoToLinearEquiv e).toLinearMap =
      baseChangeMap C.π₂ (isoToLinearEquiv e).toLinearMap ∘ₗ M.φ.toLinearMap :=
  e.hom.commute_φ

section

variable {M N : DescentDatum C} (e : M.M ≃ₗ[C.R₁] N.M)
  (h : N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ e.toLinearMap =
    baseChangeMap C.π₂ e.toLinearMap ∘ₗ M.φ.toLinearMap)

/-- Bundle a carrier linear equivalence satisfying the forward descent square
as an isomorphism of descent data. Inverse compatibility is automatic. -/
noncomputable def isoOfLinearEquivWithCommute : M ≅ N :=
  isoOfLinearEquiv ⟨e.toLinearMap, h⟩ e rfl

@[simp]
lemma isoOfLinearEquivWithCommute_hom_toLinearMap :
    (isoOfLinearEquivWithCommute e h).hom.toLinearMap = e.toLinearMap :=
  rfl

@[simp]
lemma isoOfLinearEquivWithCommute_inv_toLinearMap :
    (isoOfLinearEquivWithCommute e h).inv.toLinearMap = e.symm.toLinearMap :=
  rfl

@[simp]
lemma isoOfLinearEquivWithCommute_hom_apply (x : M.M) :
    (isoOfLinearEquivWithCommute e h).hom x = e x :=
  rfl

@[simp]
lemma isoOfLinearEquivWithCommute_inv_apply (x : N.M) :
    (isoOfLinearEquivWithCommute e h).inv x = e.symm x :=
  rfl

@[simp]
lemma isoToLinearEquiv_isoOfLinearEquivWithCommute :
    isoToLinearEquiv (isoOfLinearEquivWithCommute e h) = e := by
  ext x
  rfl

end

@[simp]
lemma isoToLinearEquiv_isoOfLinearEquiv {M N : DescentDatum C}
    (f : M ⟶ N) (e : M.M ≃ₗ[C.R₁] N.M)
    (h : f.toLinearMap = e.toLinearMap) :
    isoToLinearEquiv (isoOfLinearEquiv f e h) = e := by
  ext x
  exact LinearMap.congr_fun h x

@[simp]
lemma isoOfLinearEquiv_isoToLinearEquiv {M N : DescentDatum C} (e : M ≅ N) :
    isoOfLinearEquiv e.hom (isoToLinearEquiv e) rfl = e := by
  apply CategoryTheory.Iso.ext
  apply hom_ext
  rfl

@[simp]
lemma isoOfLinearEquivWithCommute_isoToLinearEquiv
    {M N : DescentDatum C} (e : M ≅ N) :
    isoOfLinearEquivWithCommute (isoToLinearEquiv e)
      (isoToLinearEquiv_commute_φ e) = e := by
  apply CategoryTheory.Iso.ext
  apply hom_ext
  rfl

end DescentDatum

end Novikov.Descent.Abstract
