module

public import Novikov.Descent.Abstract.Descent.InternalHom
public import Novikov.Descent.Abstract.Descent.Category -- shake: keep (morphisms)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (naturality)
public import Novikov.LinearAlgebra.LinearMap -- shake: keep (composition)
public import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (bundled Hom)
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Functoriality of internal Hom in both descent data
-/

@[expose] public section

open TensorProduct CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

/-- Applying `homBaseChangeEquiv` after `homConj` is conjugation by the two
base-change equivalences. -/
lemma homBaseChangeEquiv_homConj
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f₁ f₂ : R₁ →+* R₂)
    (M N : Type*) [AddCommGroup M] [Module R₁ M]
    [Module.Finite R₁ M] [Module.Projective R₁ M]
    [AddCommGroup N] [Module R₁ N]
    (φM : baseChangeAlong f₁ M ≃ₗ[R₂] baseChangeAlong f₂ M)
    (φN : baseChangeAlong f₁ N ≃ₗ[R₂] baseChangeAlong f₂ N)
    (x : baseChangeAlong f₁ (M →ₗ[R₁] N)) :
    (letI : Algebra R₁ R₂ := f₂.toAlgebra
     Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂)
        (homConj f₁ f₂ M N φM φN x) =
      φN.toLinearMap ∘ₗ
        ((letI : Algebra R₁ R₂ := f₁.toAlgebra
          Novikov.LinearAlgebra.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂) x) ∘ₗ
        φM.symm.toLinearMap := by
  ext y
  simp [homConj, LinearEquiv.arrowCongr_apply]

namespace DescentDatum

universe u v

/-- Postcomposition by a morphism of descent data induces a morphism on
internal Homs. -/
noncomputable def internalHomPostcompMap {C : CosimplicialRing}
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
lemma internalHomPostcompMap_toLinearMap {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ⟶ D) :
    (internalHomPostcompMap A B D i).toLinearMap =
      LinearMap.llcomp C.R₁ A.M B.M D.M i.toLinearMap :=
  rfl

/-- Precomposition by a morphism of descent data induces a morphism on
internal Homs. -/
noncomputable def internalHomPrecompMap {C : CosimplicialRing}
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
lemma internalHomPrecompMap_toLinearMap {C : CosimplicialRing}
    (M M' N : DescentDatum C) (f : M' ⟶ M) :
    (internalHomPrecompMap M M' N f).toLinearMap =
      LinearMap.lcomp C.R₁ N.M f.toLinearMap :=
  rfl

/-- The internal Hom acts on arbitrary morphisms, contravariantly in the first
argument and covariantly in the second. -/
noncomputable def internalHomMap {C : CosimplicialRing}
    {M M' N N' : DescentDatum C} (f : M' ⟶ M) (g : N ⟶ N') :
    DescentDatum.internalHom M N ⟶ DescentDatum.internalHom M' N' :=
  internalHomPrecompMap M M' N f ≫ internalHomPostcompMap M' N N' g

/-- The underlying map of the internal-Hom action on morphisms. -/
@[simp]
lemma internalHomMap_toLinearMap {C : CosimplicialRing}
    {M M' N N' : DescentDatum C} (f : M' ⟶ M) (g : N ⟶ N') :
    (internalHomMap f g).toLinearMap =
      (LinearMap.llcomp C.R₁ M'.M N.M N'.M g.toLinearMap).comp
        (LinearMap.lcomp C.R₁ N.M f.toLinearMap) := by
  simp [internalHomMap]
  rfl

/-- The internal Hom of descent data acts on a morphism by evaluation. -/
lemma internalHomMap_apply {C : CosimplicialRing}
    {M M' N N' : DescentDatum C} (f : M' ⟶ M) (g : N ⟶ N')
    (h : M.M →ₗ[C.R₁] N.M) (x : M'.M) :
    (LinearMap.llcomp C.R₁ M'.M N.M N'.M g.toLinearMap
        (LinearMap.lcomp C.R₁ N.M f.toLinearMap h)) x =
      g.toLinearMap (h (f.toLinearMap x)) := by
  simp

-- The two module universes of the internal Hom appear together in the
-- underlying map type.
/-- Internal Hom as a bifunctor on descent data, contravariant in the first
variable and covariant in the second. -/
noncomputable def internalHomFunctor (C : CosimplicialRing.{u, u, u}) :
    (DescentDatum.{v, u, u, u} C)ᵒᵖ × DescentDatum.{v, u, u, u} C ⥤
      DescentDatum.{v, u, u, u} C where
  obj X := DescentDatum.internalHom X.1.unop X.2
  map {X Y} f := DescentDatum.internalHomMap f.1.unop f.2
  map_id := by
    intro X
    cases X with
    | mk M N =>
        apply DescentDatum.hom_ext
        simp [DescentDatum.id_toLinearMap, lcomp_id, llcomp_id]
        rfl
  map_comp := by
    intro X Y Z f g
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro h
    change (Opposite.unop X.1).M →ₗ[C.R₁] X.2.M at h
    apply LinearMap.ext
    intro x
    rfl

/-- An isomorphism in the codomain induces an isomorphism on internal Homs. -/
noncomputable def internalHomCongrRight {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ≅ D) :
    DescentDatum.internalHom A B ≅ DescentDatum.internalHom A D where
  hom := internalHomPostcompMap A B D i.hom
  inv := internalHomPostcompMap A D B i.inv
  hom_inv_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    change A.M →ₗ[C.R₁] B.M at f
    apply LinearMap.ext
    intro x
    change i.inv.toLinearMap (i.hom.toLinearMap (f x)) = f x
    have hlin : i.inv.toLinearMap ∘ₗ i.hom.toLinearMap = LinearMap.id :=
      congrArg DescentDatum.Hom.toLinearMap i.hom_inv_id
    exact LinearMap.congr_fun hlin (f x)
  inv_hom_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    change A.M →ₗ[C.R₁] D.M at f
    apply LinearMap.ext
    intro x
    change i.hom.toLinearMap (i.inv.toLinearMap (f x)) = f x
    have hlin : i.hom.toLinearMap ∘ₗ i.inv.toLinearMap = LinearMap.id :=
      congrArg DescentDatum.Hom.toLinearMap i.inv_hom_id
    exact LinearMap.congr_fun hlin (f x)

/-- An isomorphism in the domain induces an isomorphism on internal Homs. -/
noncomputable def internalHomCongrLeft {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : A ≅ B) :
    DescentDatum.internalHom B D ≅ DescentDatum.internalHom A D where
  hom := internalHomPrecompMap B A D i.hom
  inv := internalHomPrecompMap A B D i.inv
  hom_inv_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    change B.M →ₗ[C.R₁] D.M at f
    apply LinearMap.ext
    intro x
    change f ((i.hom.toLinearMap ∘ₗ i.inv.toLinearMap) x) = f x
    have hlin : i.hom.toLinearMap.comp i.inv.toLinearMap = LinearMap.id :=
      congrArg DescentDatum.Hom.toLinearMap i.inv_hom_id
    have hc := LinearMap.congr_fun hlin x
    rw [hc]
    simp
  inv_hom_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    change A.M →ₗ[C.R₁] D.M at f
    apply LinearMap.ext
    intro x
    change f ((i.inv.toLinearMap ∘ₗ i.hom.toLinearMap) x) = f x
    have hlin : i.inv.toLinearMap.comp i.hom.toLinearMap = LinearMap.id :=
      congrArg DescentDatum.Hom.toLinearMap i.hom_inv_id
    have hc := LinearMap.congr_fun hlin x
    rw [hc]
    simp

end DescentDatum

end Novikov.Descent.Abstract
