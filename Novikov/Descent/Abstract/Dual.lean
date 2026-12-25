module

public import Novikov.Descent.Abstract.Descent.InternalHomFunctor
public import Novikov.Descent.Abstract.StructureSheaf
public import Novikov.LinearAlgebra.Projective.HomBaseChange -- shake: keep (conjugation)
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Contravariant duality of descent data

The dual is the internal Hom into the structure sheaf. For the evaluation isomorphism
see `DoubleDual`; for the comparison with scalar extension see `DualBaseChange`.
-/

@[expose] public section

open TensorProduct CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

namespace DescentDatum

/-- The dual descent datum, defined as the internal Hom into the structure sheaf. -/
noncomputable def dual {C : CosimplicialRing} (M : DescentDatum C) : DescentDatum C :=
  DescentDatum.internalHom M (structureSheaf C)

@[simp]
lemma dual_M {C : CosimplicialRing} (M : DescentDatum C) :
    M.dual.M = (M.M →ₗ[C.R₁] C.R₁) := rfl

/-- Applying the Hom/base-change equivalence to the descent isomorphism on the
dual datum unwraps it as conjugation by the descent isomorphism of `M` and the
structure sheaf.  This is a lightweight rewrite lemma for later duality
compatibility proofs. -/
lemma dual_φ_homBaseChangeEquiv {C : CosimplicialRing} (M : DescentDatum C)
    (x : π₁s C M.dual.M) :
    (let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      H2 (M.dual.φ x)) =
    (let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)) := by
  let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  change H2 (M.dual.φ x) = (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)
  dsimp [DescentDatum.dual, DescentDatum.internalHom]
  change H2 ((H1.trans ((M.φ.arrowCongr (structureSheaf C).φ).trans H2.symm)) x) = _
  exact H2.apply_symm_apply _

end DescentDatum

namespace DescentDatum.Hom

variable {C : CosimplicialRing} {M N : DescentDatum C}

/-- Dual of a morphism of descent data, obtained by precomposition. -/
noncomputable def dual (f : M ⟶ N) : N.dual ⟶ M.dual :=
  DescentDatum.internalHomPrecompMap N M (structureSheaf C) f

@[simp]
lemma dual_toLinearMap_apply {C : CosimplicialRing} {M N : DescentDatum C}
    (f : M ⟶ N) (g : N.M →ₗ[C.R₁] C.R₁) :
    DFunLike.coe (F := (N.M →ₗ[C.R₁] C.R₁) →ₗ[C.R₁] M.M →ₗ[C.R₁] C.R₁)
      f.dual.toLinearMap g = g.comp f.toLinearMap := rfl

end DescentDatum.Hom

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

/-- Contravariant duality is additive on morphisms. -/
noncomputable instance dualFunctorAdditive (C : CosimplicialRing) :
    (dualFunctor C).Additive where
  map_add := by
    intro M N f g
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    let h' : (Opposite.unop M).M →ₗ[C.R₁] C.R₁ := h
    change h' ((f + g).unop.toLinearMap x) =
      h' (f.unop.toLinearMap x) + h' (g.unop.toLinearMap x)
    rw [CategoryTheory.unop_add]
    simp only [DescentDatum.add_toLinearMap, LinearMap.add_apply, map_add]

/-- Duality of an opposite object is the dual of the underlying object. -/
@[simp]
lemma dualFunctor_obj (C : CosimplicialRing) (M : (DescentDatum C)ᵒᵖ) :
    (dualFunctor C).obj M = (Opposite.unop M).dual := rfl

/-- Duality of an opposite morphism is the dual of the underlying morphism. -/
@[simp]
lemma dualFunctor_map (C : CosimplicialRing) {M N : (DescentDatum C)ᵒᵖ}
    (f : M ⟶ N) : (dualFunctor C).map f = DescentDatum.Hom.dual (Opposite.unop f) := rfl

/-- The forward underlying map of the dual-functor image of an isomorphism is
the dual of the underlying inverse. -/
lemma dualFunctor_mapIso_hom (C : CosimplicialRing) {M N : (DescentDatum C)ᵒᵖ}
    (i : M ≅ N) : ((dualFunctor C).mapIso i).hom =
      DescentDatum.Hom.dual (Opposite.unop i.hom) := by
  rfl

end DescentDatum

end Novikov.Descent.Abstract
