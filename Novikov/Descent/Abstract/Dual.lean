import Novikov.Descent.Abstract.DualBaseChange
import Mathlib.CategoryTheory.Opposites

open TensorProduct CategoryTheory

/-!
# Duality in abstract descent

This compatibility umbrella packages duals of isomorphisms, double-dual
reflexivity, and the contravariant duality functor. Dual objects, dual
morphisms, and base-change comparisons are re-exported from
`Novikov.Descent.Abstract.DualBaseChange`.
-/

namespace Novikov.Descent.Abstract
open Novikov.Miscellany

namespace DescentDatum

/-- Taking duals sends an isomorphism of descent data to an isomorphism in the
opposite direction. -/
noncomputable def dualIso {C : CosimplicialRing} {M N : DescentDatum C} (i : M ≅ N) :
    N.dual ≅ M.dual where
  hom := i.hom.dual
  inv := i.inv.dual
  hom_inv_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro n
    change (show N.M →ₗ[C.R₁] C.R₁ from f)
        (i.hom.toLinearMap (i.inv.toLinearMap n)) =
      (show N.M →ₗ[C.R₁] C.R₁ from f) n
    have hlin : i.hom.toLinearMap.comp i.inv.toLinearMap = LinearMap.id := by
      exact congrArg DescentDatum.Hom.toLinearMap i.inv_hom_id
    have h := LinearMap.congr_fun hlin n
    exact congrArg (show N.M →ₗ[C.R₁] C.R₁ from f) h
  inv_hom_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro m
    change (show M.M →ₗ[C.R₁] C.R₁ from f)
        (i.inv.toLinearMap (i.hom.toLinearMap m)) =
      (show M.M →ₗ[C.R₁] C.R₁ from f) m
    have hlin : i.inv.toLinearMap.comp i.hom.toLinearMap = LinearMap.id := by
      exact congrArg DescentDatum.Hom.toLinearMap i.hom_inv_id
    have h := LinearMap.congr_fun hlin m
    exact congrArg (show M.M →ₗ[C.R₁] C.R₁ from f) h

/-- The canonical double-dual evaluation map as a morphism of descent data. -/
noncomputable def doubleDualHom {C : CosimplicialRing} (M : DescentDatum C) :
    M ⟶ M.dual.dual where
  toLinearMap := (Module.evalEquiv C.R₁ M.M).toLinearMap
  commute_φ := by
    let H1M := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
        (N := (structureSheaf C).M) C.R₂
    let H2M := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
        (N := (structureSheaf C).M) C.R₂
    let H1D := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.dual.M)
        (N := (structureSheaf C).M) C.R₂
    let H2D := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.dual.M)
        (N := (structureSheaf C).M) C.R₂
    apply LinearMap.ext
    intro x
    apply H2D.injective
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply]
    have hleft := homBaseChangeEquiv_homConj C.π₁ C.π₂ M.dual.M (structureSheaf C).M
      M.dual.φ (structureSheaf C).φ
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
        LinearMap.baseChange C.R₂ (Module.evalEquiv C.R₁ M.M).toLinearMap) x)
    rw [Module.evalEquiv_toLinearMap] at hleft
    have hleft_y := congrArg (fun f :
        (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
          C.R₂ ⊗[C.R₁] M.dual.M →ₗ[C.R₂]
            C.R₂ ⊗[C.R₁] (structureSheaf C).M) => f y) hleft
    rw [Module.evalEquiv_toLinearMap]
    change (fun f : (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
        C.R₂ ⊗[C.R₁] M.dual.M →ₗ[C.R₂] C.R₂ ⊗[C.R₁] (structureSheaf C).M) => f y)
      (((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.dual.M)
          (N := (structureSheaf C).M) C.R₂)
        ((homConj C.π₁ C.π₂ M.dual.M (structureSheaf C).M M.dual.φ
          (structureSheaf C).φ)
          ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
            LinearMap.baseChange C.R₂ (Module.Dual.eval C.R₁ M.M)) x)))) = _
    refine hleft_y.trans ?_
    simp only [LinearMap.comp_apply]
    let q := M.dual.φ.symm y
    have heval1 :
        ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
          Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.dual.M)
            (N := (structureSheaf C).M) C.R₂)
          ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
            LinearMap.baseChange C.R₂ (Module.Dual.eval C.R₁ M.M)) x)) q = H1M q x := by
      letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
      exact Novikov.Miscellany.homBaseChangeEquiv_baseChange_eval_apply (R := C.R₁)
        (S := C.R₂) (M := M.M) x q
    have heval2 :
        ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
          Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.dual.M)
            (N := (structureSheaf C).M) C.R₂)
          ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
            LinearMap.baseChange C.R₂ (Module.Dual.eval C.R₁ M.M)) (M.φ x))) y =
        H2M y (M.φ x) := by
      letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
      exact Novikov.Miscellany.homBaseChangeEquiv_baseChange_eval_apply (R := C.R₁)
        (S := C.R₂) (M := M.M) (M.φ x) y
    change (structureSheaf C).φ.toLinearMap
        (((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
          Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.dual.M)
            (N := (structureSheaf C).M) C.R₂)
          ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
            LinearMap.baseChange C.R₂ (Module.Dual.eval C.R₁ M.M)) x)) q) =
      ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.dual.M)
          (N := (structureSheaf C).M) C.R₂)
        ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra;
          LinearMap.baseChange C.R₂ (Module.Dual.eval C.R₁ M.M)) (M.φ x))) y
    rw [heval1, heval2]
    have hdual := homBaseChangeEquiv_homConj C.π₁ C.π₂ M.M (structureSheaf C).M M.φ
      (structureSheaf C).φ q
    change H2M ((homConj C.π₁ C.π₂ M.M (structureSheaf C).M M.φ (structureSheaf C).φ) q) =
      (structureSheaf C).φ.toLinearMap ∘ₗ H1M q ∘ₗ M.φ.symm.toLinearMap at hdual
    have hqy : (homConj C.π₁ C.π₂ M.M (structureSheaf C).M M.φ (structureSheaf C).φ) q = y := by
      dsimp [q]
      exact M.dual.φ.apply_symm_apply y
    rw [hqy] at hdual
    have happ := LinearMap.congr_fun hdual (M.φ x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at happ
    exact happ.symm

@[simp]
lemma doubleDualHom_toLinearMap_apply {C : CosimplicialRing} (M : DescentDatum C) (x : M.M) :
    (doubleDualHom M).toLinearMap x = (Module.evalEquiv C.R₁ M.M) x := rfl

/-- Canonical double-dual reflexivity for a finite-projective descent datum. -/
noncomputable def doubleDualIso {C : CosimplicialRing} (M : DescentDatum C) :=
  isoOfLinearEquiv (doubleDualHom M) (Module.evalEquiv C.R₁ M.M) rfl

open Opposite

/-- Duality as a contravariant functor on abstract descent data. -/
noncomputable def dualFunctor (C : CosimplicialRing) : (DescentDatum C)ᵒᵖ ⥤ DescentDatum C where
  obj M := (unop M).dual
  map {M N} f := DescentDatum.Hom.dual f.unop
  map_id M := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro x
    rfl
  map_comp {X Y Z} f g := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl

end DescentDatum

end Novikov.Descent.Abstract
