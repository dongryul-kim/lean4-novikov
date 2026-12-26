module

public import Novikov.Descent.Abstract.Basic -- shake: keep (descent generators)
public import Novikov.Descent.Abstract.Category
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)
public import Novikov.LinearAlgebra.BaseChange.HomConj
public import Novikov.LinearAlgebra.LinearMap -- shake: keep (composition)
public import Novikov.LinearAlgebra.Projective.Hom
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Tactic.Simps.Basic

/-!
# Internal Hom and the fixed-point criterion for descent morphisms
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract.DescentDatum

variable {C : CosimplicialRing}

/-- The internal Hom of two descent data. Its descent isomorphism is conjugation by
`M.φ` and `N.φ` under the identification of base change of Hom with Hom of base changes. -/
noncomputable def internalHom (M N : DescentDatum C) : DescentDatum C where
  toFiniteProjectiveModule := M.toFiniteProjectiveModule.homModule N.toFiniteProjectiveModule
  φ := homConj C.π₁ C.π₂ M.M N.M M.φ N.φ
  cocycle := by
    dsimp +instances only [FiniteProjectiveModule.homModule]
    let H₃ := letI := C.ρ₃.toAlgebra
      homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₃
    refine LinearEquiv.ext fun x => H₃.injective ?_
    simp only [H₃, LinearEquiv.trans_apply, pullbackMap₂₃, pullbackMap₁₂, pullbackMap₁₃,
      homBaseChangeEquiv_pullbackMap_homConj]
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← pullbackMap₁₂.eq_def,
      ← pullbackMap₂₃.eq_def, ← pullbackMap₁₃.eq_def, M.cocycle_symm_apply, N.cocycle_apply]

/-- A linear map is compatible with descent precisely when it is fixed in the internal Hom. -/
lemma commute_φ_iff_internalHom_delta_eq {M N : DescentDatum C} (f : M.M →ₗ[C.R₁] N.M) :
    N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ f = baseChangeMap C.π₂ f ∘ₗ M.φ.toLinearMap ↔
      (internalHom M N).delta f = baseChangeUnit C.π₂ f := by
  let H₁ := letI := C.π₁.toAlgebra
    homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  let H₂ := letI := C.π₂.toAlgebra
    homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  change _ ↔ H₂.symm ((N.φ.toLinearMap ∘ₗ H₁ (baseChangeUnit C.π₁ f)) ∘ₗ
    M.φ.symm.toLinearMap) = baseChangeUnit C.π₂ f
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.comp_toLinearMap_symm_eq]
  simp only [H₁, H₂, baseChangeUnit_apply, homBaseChangeEquiv_tmul, one_smul, baseChangeMap]

/-- Morphisms of descent data are the fixed sections of their internal Hom. -/
noncomputable def homAddEquivFixedSections (M N : DescentDatum C) :
    (M ⟶ N) ≃+ (internalHom M N).fixedSections where
  toFun f := ⟨f.toLinearMap, (commute_φ_iff_internalHom_delta_eq _).mp f.commute_φ⟩
  invFun g := ⟨g.val, (commute_φ_iff_internalHom_delta_eq _).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma coe_homAddEquivFixedSections_apply {M N : DescentDatum C} (f : M ⟶ N) :
    (homAddEquivFixedSections M N f).val = f.toLinearMap := rfl

@[simp]
lemma homAddEquivFixedSections_symm_apply_toLinearMap {M N : DescentDatum C}
    (f : (internalHom M N).fixedSections) :
    ((homAddEquivFixedSections M N).symm f).toLinearMap = f.val := rfl

namespace Hom


/-- Postcomposition by a morphism of descent data induces a morphism on
internal Homs. -/
noncomputable def internalHomPostcomp {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ⟶ D) :
    internalHom A B ⟶ internalHom A D where
  toLinearMap := LinearMap.llcomp C.R₁ A.M B.M D.M i.toLinearMap
  commute_φ := by
    dsimp +instances only [internalHom, FiniteProjectiveModule.homModule]
    let H := letI := C.π₂.toAlgebra
      homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := D.M) C.R₂
    refine LinearMap.ext fun x => H.injective ?_
    simp only [H, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap,
      homBaseChangeEquiv_homConj, homBaseChangeEquiv_llcomp]
    exact LinearMap.ext fun _ => i.commute_φ_apply _

/-- The underlying map of postcomposition on internal Homs is `LinearMap.llcomp`. -/
@[simp]
lemma internalHomPostcomp_toLinearMap {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ⟶ D) :
    (internalHomPostcomp A B D i).toLinearMap =
      LinearMap.llcomp C.R₁ A.M B.M D.M i.toLinearMap :=
  rfl

/-- Precomposition by a morphism of descent data induces a morphism on
internal Homs. -/
noncomputable def internalHomPrecomp {C : CosimplicialRing}
    (M M' N : DescentDatum C) (f : M' ⟶ M) :
    internalHom M N ⟶ internalHom M' N where
  toLinearMap := LinearMap.lcomp C.R₁ N.M f.toLinearMap
  commute_φ := by
    dsimp +instances only [internalHom, FiniteProjectiveModule.homModule]
    let H := letI := C.π₂.toAlgebra
      homBaseChangeEquiv (R := C.R₁) (M := M'.M) (N := N.M) C.R₂
    refine LinearMap.ext fun x => H.injective ?_
    simp only [H, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap,
      homBaseChangeEquiv_homConj, homBaseChangeEquiv_lcomp]
    have h := linearMap_comp_symm_of_comp (B := M'.φ) (C := M.φ) f.commute_φ.symm
    simp only [baseChangeMap] at h
    simp only [LinearMap.comp_assoc, h]

/-- The underlying map of precomposition on internal Homs is `LinearMap.lcomp`. -/
@[simp]
lemma internalHomPrecomp_toLinearMap {C : CosimplicialRing}
    (M M' N : DescentDatum C) (f : M' ⟶ M) :
    (internalHomPrecomp M M' N f).toLinearMap =
      LinearMap.lcomp C.R₁ N.M f.toLinearMap :=
  rfl

/-- The internal Hom acts on arbitrary morphisms, contravariantly in the first
argument and covariantly in the second. -/
noncomputable def internalHomMap {C : CosimplicialRing}
    {M M' N N' : DescentDatum C} (f : M' ⟶ M) (g : N ⟶ N') :
    DescentDatum.internalHom M N ⟶ DescentDatum.internalHom M' N' :=
  internalHomPrecomp M M' N f ≫ internalHomPostcomp M' N N' g

/-- The underlying map of the internal-Hom action on morphisms. -/
@[simp]
lemma internalHomMap_toLinearMap {C : CosimplicialRing}
    {M M' N N' : DescentDatum C} (f : M' ⟶ M) (g : N ⟶ N') :
    (internalHomMap f g).toLinearMap =
      (LinearMap.llcomp C.R₁ M'.M N.M N'.M g.toLinearMap).comp
        (LinearMap.lcomp C.R₁ N.M f.toLinearMap) := rfl

/-- On sections the map is precomposition by `f` followed by postcomposition by `g`. -/
@[simp]
lemma internalHomMap_apply {M M' N N' : DescentDatum C} (f : M' ⟶ M) (g : N ⟶ N')
    (h : M.M →ₗ[C.R₁] N.M) (x : M'.M) :
    (show M'.M →ₗ[C.R₁] N'.M from internalHomMap f g h) x = g (h (f x)) := rfl

end Hom

universe u₁ u₂ u₃ v w

/-- Internal Hom, contravariant in the source and covariant in the target. -/
@[simps obj map]
noncomputable def internalHomFunctor (C : CosimplicialRing.{u₁, u₂, u₃}) :
    (DescentDatum.{v} C)ᵒᵖ × DescentDatum.{w} C ⥤ DescentDatum.{max v w} C where
  obj X := internalHom X.1.unop X.2
  map f := Hom.internalHomMap f.1.unop f.2
  map_id _ := Hom.ext fun _ => LinearMap.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => LinearMap.ext fun _ => rfl

/-- Transport the internal Hom along isomorphisms in both variables. -/
@[simps! hom inv]
noncomputable def internalHomCongr {C : CosimplicialRing.{u₁, u₂, u₃}}
    {M M' : DescentDatum.{v} C} {N N' : DescentDatum.{w} C} (e : M ≅ M') (i : N ≅ N') :
    M.internalHom N ≅ M'.internalHom N' :=
  (internalHomFunctor.{u₁, u₂, u₃, v, w} C).mapIso (e.symm.op.prod i)

end Novikov.Descent.Abstract.DescentDatum
