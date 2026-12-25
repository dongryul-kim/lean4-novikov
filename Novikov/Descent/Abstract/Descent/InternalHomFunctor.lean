module

public import Novikov.Descent.Abstract.Descent.InternalHom
public import Novikov.Descent.Abstract.Descent.Category -- shake: keep (morphisms)
public import Novikov.LinearAlgebra.Projective.HomBaseChange -- shake: keep (composition)
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Functoriality of internal Hom in both descent data
-/

@[expose] public section

open TensorProduct CategoryTheory Novikov.Miscellany

namespace Novikov.Descent.Abstract

-- Preserve the original descent names without duplicating the hypotheses or proofs.
alias homBaseChangeEquiv_precomp := Novikov.Miscellany.homBaseChangeEquiv_precomp
alias homBaseChangeEquiv_postcomp := Novikov.Miscellany.homBaseChangeEquiv_postcomp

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
     Novikov.Miscellany.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂)
        (homConj f₁ f₂ M N φM φN x) =
      φN.toLinearMap ∘ₗ
        ((letI : Algebra R₁ R₂ := f₁.toAlgebra
          Novikov.Miscellany.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂) x) ∘ₗ
        φM.symm.toLinearMap := by
  ext y
  simp [homConj, LinearEquiv.arrowCongr_apply]

namespace DescentDatum

universe u v

/-- Postcomposition by a morphism of descent data induces a morphism on
internal Homs. -/
noncomputable def internalHomPostcompMap {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ⟶ D) :
    DescentDatum.internalHom A B ⟶ DescentDatum.internalHom A D := by
  let postcomp : (A.M →ₗ[C.R₁] B.M) →ₗ[C.R₁] (A.M →ₗ[C.R₁] D.M) :=
    LinearMap.llcomp C.R₁ A.M B.M D.M i.toLinearMap
  refine { toLinearMap := postcomp, commute_φ := ?_ }
  let H1B := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := B.M) C.R₂
  let H2B := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := B.M) C.R₂
  let H1D := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := D.M) C.R₂
  let H2D := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := D.M) C.R₂
  let bc1i := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    LinearMap.baseChange C.R₂ i.toLinearMap
  let bc2i := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    LinearMap.baseChange C.R₂ i.toLinearMap
  apply LinearMap.ext
  intro x
  apply H2D.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hpost1 : H1D ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        LinearMap.baseChange C.R₂ postcomp) x) = bc1i ∘ₗ H1B x := by
    let : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    exact homBaseChangeEquiv_llcomp (S := C.R₂) i.toLinearMap x
  have hpost2 (y : π₂s C (A.M →ₗ[C.R₁] B.M)) :
      H2D ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        LinearMap.baseChange C.R₂ postcomp) y) = bc2i ∘ₗ H2B y := by
    let : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    exact homBaseChangeEquiv_llcomp (S := C.R₂) i.toLinearMap y
  dsimp [DescentDatum.internalHom]
  have hleft := homBaseChangeEquiv_homConj C.π₁ C.π₂ A.M D.M A.φ D.φ
    ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x)
  change H2D ((homConj C.π₁ C.π₂ A.M D.M A.φ D.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x)) =
    D.φ.toLinearMap ∘ₗ
      H1D ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x) ∘ₗ
      A.φ.symm.toLinearMap at hleft
  change H2D ((homConj C.π₁ C.π₂ A.M D.M A.φ D.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x)) =
    H2D ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; LinearMap.baseChange C.R₂ postcomp)
      ((homConj C.π₁ C.π₂ A.M B.M A.φ B.φ) x))
  rw [hleft, hpost1]
  have hright0 := hpost2 ((homConj C.π₁ C.π₂ A.M B.M A.φ B.φ) x)
  rw [hright0]
  have hright := homBaseChangeEquiv_homConj C.π₁ C.π₂ A.M B.M A.φ B.φ x
  change H2B ((homConj C.π₁ C.π₂ A.M B.M A.φ B.φ) x) =
    B.φ.toLinearMap ∘ₗ H1B x ∘ₗ A.φ.symm.toLinearMap at hright
  rw [hright]
  ext y
  simp only [LinearMap.comp_apply]
  have hcomm := LinearMap.congr_fun i.commute_φ ((H1B x) (A.φ.symm y))
  simp only [LinearMap.comp_apply] at hcomm
  exact hcomm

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
    DescentDatum.internalHom M N ⟶ DescentDatum.internalHom M' N := by
  let precomp := LinearMap.lcomp C.R₁ N.M f.toLinearMap
  refine { toLinearMap := precomp, commute_φ := ?_ }
  let H1M := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  let H2M := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) C.R₂
  let H1M' := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M'.M) (N := N.M) C.R₂
  let H2M' := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M'.M) (N := N.M) C.R₂
  let bc1f := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    LinearMap.baseChange C.R₂ f.toLinearMap
  let bc2f := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    LinearMap.baseChange C.R₂ f.toLinearMap
  apply LinearMap.ext
  intro x
  apply H2M'.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hpre1 : H1M' ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        LinearMap.baseChange C.R₂ precomp) x) = H1M x ∘ₗ bc1f := by
    let : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    exact homBaseChangeEquiv_lcomp (S := C.R₂) f.toLinearMap x
  have hpre2 (y : π₂s C (M.M →ₗ[C.R₁] N.M)) :
      H2M' ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        LinearMap.baseChange C.R₂ precomp) y) = H2M y ∘ₗ bc2f := by
    let : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    exact homBaseChangeEquiv_lcomp (S := C.R₂) f.toLinearMap y
  dsimp [DescentDatum.internalHom]
  have hleft := homBaseChangeEquiv_homConj C.π₁ C.π₂ M'.M N.M M'.φ N.φ
    ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x)
  change H2M' ((homConj C.π₁ C.π₂ M'.M N.M M'.φ N.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x)) =
    N.φ.toLinearMap ∘ₗ
      H1M' ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x) ∘ₗ
      M'.φ.symm.toLinearMap at hleft
  change H2M' ((homConj C.π₁ C.π₂ M'.M N.M M'.φ N.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x)) =
    H2M' ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; LinearMap.baseChange C.R₂ precomp)
      ((homConj C.π₁ C.π₂ M.M N.M M.φ N.φ) x))
  rw [hleft, hpre1]
  have hright0 := hpre2 ((homConj C.π₁ C.π₂ M.M N.M M.φ N.φ) x)
  rw [hright0]
  have hright := homBaseChangeEquiv_homConj C.π₁ C.π₂ M.M N.M M.φ N.φ x
  change H2M ((homConj C.π₁ C.π₂ M.M N.M M.φ N.φ) x) =
    N.φ.toLinearMap ∘ₗ H1M x ∘ₗ M.φ.symm.toLinearMap at hright
  rw [hright]
  ext y
  simp only [LinearMap.comp_apply]
  have hc : M.φ (bc1f (M'.φ.symm y)) = bc2f y := by
    have hc' := LinearMap.congr_fun f.commute_φ (M'.φ.symm y)
    change M.φ (bc1f (M'.φ.symm y)) = bc2f (M'.φ (M'.φ.symm y)) at hc'
    simpa [LinearEquiv.apply_symm_apply] using hc'
  have hs : bc1f (M'.φ.symm y) = M.φ.symm (bc2f y) := by
    simpa [LinearEquiv.apply_symm_apply] using congrArg (fun z => M.φ.symm z) hc
  exact congrArg (fun z => N.φ (H1M x z)) hs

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

-- Compatibility names for the original API.
noncomputable alias internalHomCongrRightHom := internalHomPostcompMap

-- Keep the old head symbol on the left so `rw` can still match it.
@[simp]
lemma internalHomCongrRightHom_toLinearMap {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ⟶ D) :
    (internalHomCongrRightHom A B D i).toLinearMap =
      LinearMap.llcomp C.R₁ A.M B.M D.M i.toLinearMap :=
  internalHomPostcompMap_toLinearMap A B D i

end DescentDatum

end Novikov.Descent.Abstract
