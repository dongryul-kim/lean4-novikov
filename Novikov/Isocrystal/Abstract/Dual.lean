module

public import Novikov.Isocrystal.Abstract.Category
public import Novikov.LinearAlgebra.Projective.Hom
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Duality and internal Hom for abstract semilinear modules

This file equips finite-projective semilinear modules with internal Homs and
linear duals. It provides precomposition, postcomposition, the internal-Hom
bifunctor, and the additive contravariant dual functor without imposing a
monoidal structure.
-/

@[expose] public section

open CategoryTheory

namespace Novikov.Isocrystal.Abstract

open Novikov.LinearAlgebra

universe u v w

namespace SemilinearModule

variable {C : RingWithAut.{u}}

/-- The semilinear automorphism on linear maps, given by conjugation. -/
noncomputable def internalHomSemilinearAut
    (M : SemilinearModule.{u, v} C) (N : SemilinearModule.{u, w} C) :
    (M.M →ₗ[C.R] N.M) ≃ₛₗ[C.σ.toRingHom] (M.M →ₗ[C.R] N.M) :=
  M.semilinearAut.arrowCongr N.semilinearAut

/-- The internal Hom of two semilinear modules. -/
noncomputable def internalHom (M : SemilinearModule.{u, v} C)
    (N : SemilinearModule.{u, w} C) : SemilinearModule.{u, max v w} C where
  toFiniteProjectiveModule := M.toFiniteProjectiveModule.homModule N.toFiniteProjectiveModule
  semilinearAut := internalHomSemilinearAut M N

lemma internalHom_M (M : SemilinearModule.{u, v} C)
    (N : SemilinearModule.{u, w} C) :
    (internalHom M N).M = (M.M →ₗ[C.R] N.M) :=
  rfl

lemma internalHom_semilinearAut_apply
    (M : SemilinearModule.{u, v} C) (N : SemilinearModule.{u, w} C)
    (f : M.M →ₗ[C.R] N.M) (x : M.M) :
    (show M.M →ₗ[C.R] N.M from (internalHom M N).semilinearAut f) x =
      N.semilinearAut (f (M.semilinearAut.symm x)) :=
  rfl

lemma internalHom_semilinearAut_symm_apply
    (M : SemilinearModule.{u, v} C) (N : SemilinearModule.{u, w} C)
    (f : M.M →ₗ[C.R] N.M) (x : M.M) :
    (show M.M →ₗ[C.R] N.M from (internalHom M N).semilinearAut.symm f) x =
      N.semilinearAut.symm (f (M.semilinearAut x)) :=
  rfl

namespace Hom

/-- Precomposition in the source and postcomposition in the target induce a
morphism between internal Homs. -/
noncomputable def internalHomMap
    {M' M : SemilinearModule.{u, v} C} {N N' : SemilinearModule.{u, w} C}
    (f : M' ⟶ M) (g : N ⟶ N') : internalHom M N ⟶ internalHom M' N' :=
  let precomp := LinearMap.lcomp C.R N.M f.toLinearMap
  let postcomp := LinearMap.llcomp C.R M'.M N.M N'.M g.toLinearMap
  { toLinearMap := postcomp.comp precomp
    commute := by
      intro h
      apply LinearMap.ext
      intro x
      let h' : M.M →ₗ[C.R] N.M := h
      have hf_symm :
          M.semilinearAut.symm (f x) = f (M'.semilinearAut.symm x) := by
        apply M.semilinearAut.injective
        rw [M.semilinearAut.apply_symm_apply]
        simpa only [M'.semilinearAut.apply_symm_apply] using
          (SemilinearModule.Hom.commute_apply f
            (M'.semilinearAut.symm x)).symm
      change N'.semilinearAut
          (g (h' (f (M'.semilinearAut.symm x)))) =
        g (N.semilinearAut (h' (M.semilinearAut.symm (f x))))
      rw [SemilinearModule.Hom.commute_apply, hf_symm] }

@[simp]
lemma internalHomMap_toLinearMap
    {M' M : SemilinearModule.{u, v} C} {N N' : SemilinearModule.{u, w} C}
    (f : M' ⟶ M) (g : N ⟶ N') :
    (internalHomMap f g).toLinearMap =
      (LinearMap.llcomp C.R M'.M N.M N'.M g.toLinearMap).comp
        (LinearMap.lcomp C.R N.M f.toLinearMap) :=
  rfl

lemma internalHomMap_apply
    {M' M : SemilinearModule.{u, v} C} {N N' : SemilinearModule.{u, w} C}
    (f : M' ⟶ M) (g : N ⟶ N') (h : M.M →ₗ[C.R] N.M) (x : M'.M) :
    (show M'.M →ₗ[C.R] N'.M from internalHomMap f g h) x = g (h (f x)) :=
  rfl

/-- Precomposition induces a morphism of internal Homs. -/
noncomputable def internalHomPrecomp
    {M' M : SemilinearModule.{u, v} C} (f : M' ⟶ M)
    (N : SemilinearModule.{u, w} C) : internalHom M N ⟶ internalHom M' N :=
  internalHomMap f (𝟙 N)

@[simp]
lemma internalHomPrecomp_toLinearMap
    {M' M : SemilinearModule.{u, v} C} (f : M' ⟶ M)
    (N : SemilinearModule.{u, w} C) :
    (internalHomPrecomp f N).toLinearMap =
      LinearMap.lcomp C.R N.M f.toLinearMap := by
  apply LinearMap.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

lemma internalHomPrecomp_apply
    {M' M : SemilinearModule.{u, v} C} (f : M' ⟶ M)
    (N : SemilinearModule.{u, w} C) (h : M.M →ₗ[C.R] N.M) (x : M'.M) :
    (show M'.M →ₗ[C.R] N.M from internalHomPrecomp f N h) x = h (f x) :=
  rfl

/-- Postcomposition induces a morphism of internal Homs. -/
noncomputable def internalHomPostcomp
    (M : SemilinearModule.{u, v} C) {N N' : SemilinearModule.{u, w} C}
    (g : N ⟶ N') : internalHom M N ⟶ internalHom M N' :=
  internalHomMap (𝟙 M) g

@[simp]
lemma internalHomPostcomp_toLinearMap
    (M : SemilinearModule.{u, v} C) {N N' : SemilinearModule.{u, w} C}
    (g : N ⟶ N') :
    (internalHomPostcomp M g).toLinearMap =
      LinearMap.llcomp C.R M.M N.M N'.M g.toLinearMap := by
  apply LinearMap.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

lemma internalHomPostcomp_apply
    (M : SemilinearModule.{u, v} C) {N N' : SemilinearModule.{u, w} C}
    (g : N ⟶ N') (h : M.M →ₗ[C.R] N.M) (x : M.M) :
    (show M.M →ₗ[C.R] N'.M from internalHomPostcomp M g h) x = g (h x) :=
  rfl

end Hom

open Opposite

/-- Internal Hom as a functor, contravariant in its source and covariant in its
target. -/
noncomputable def internalHomFunctor (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ × SemilinearModule.{u, v} C ⥤
      SemilinearModule.{u, v} C where
  obj X := internalHom (unop X.1) X.2
  map f := Hom.internalHomMap f.1.unop f.2
  map_id X := by
    apply hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl

@[simp]
lemma internalHomFunctor_obj (C : RingWithAut.{u})
    (X : (SemilinearModule.{u, v} C)ᵒᵖ × SemilinearModule.{u, v} C) :
    (internalHomFunctor C).obj X = internalHom (unop X.1) X.2 :=
  rfl

@[simp]
lemma internalHomFunctor_map (C : RingWithAut.{u})
    {X Y : (SemilinearModule.{u, v} C)ᵒᵖ × SemilinearModule.{u, v} C}
    (f : X ⟶ Y) :
    (internalHomFunctor C).map f = Hom.internalHomMap f.1.unop f.2 :=
  rfl

/-- The coefficient ring with its given automorphism as a semilinear module. -/
noncomputable def scalar (C : RingWithAut.{u}) :
    SemilinearModule.{u, u} C where
  toFiniteProjectiveModule := FiniteProjectiveModule.self C.R
  semilinearAut := C.σ.toSemilinearEquiv

/-- The linear dual of a semilinear module. -/
noncomputable def dual (M : SemilinearModule.{u, v} C) :
    SemilinearModule.{u, max u v} C :=
  internalHom M (scalar C)

lemma dual_M (M : SemilinearModule.{u, v} C) :
    M.dual.M = Module.Dual C.R M.M :=
  rfl

lemma dual_semilinearAut_apply
    (M : SemilinearModule.{u, v} C) (f : Module.Dual C.R M.M) (x : M.M) :
    (show Module.Dual C.R M.M from M.dual.semilinearAut f) x =
      C.σ (f (M.semilinearAut.symm x)) :=
  rfl

lemma dual_semilinearAut_symm_apply
    (M : SemilinearModule.{u, v} C) (f : Module.Dual C.R M.M) (x : M.M) :
    (show Module.Dual C.R M.M from M.dual.semilinearAut.symm f) x =
      C.σ.symm (f (M.semilinearAut x)) :=
  rfl

namespace Hom

/-- A semilinear-module morphism induces a morphism of duals by
precomposition. -/
noncomputable def dual {M N : SemilinearModule.{u, v} C} (f : M ⟶ N) :
    N.dual ⟶ M.dual :=
  internalHomPrecomp f (scalar C)

@[simp]
lemma dual_toLinearMap {M N : SemilinearModule.{u, v} C} (f : M ⟶ N) :
    f.dual.toLinearMap = f.toLinearMap.dualMap :=
  rfl

lemma dual_apply {M N : SemilinearModule.{u, v} C} (f : M ⟶ N)
    (g : Module.Dual C.R N.M) (x : M.M) :
    (show Module.Dual C.R M.M from f.dual g) x = g (f x) :=
  rfl

end Hom

/-- Linear duality as a contravariant functor. -/
noncomputable def dualFunctor (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ ⥤
      SemilinearModule.{u, max u v} C where
  obj M := (unop M).dual
  map f := Hom.dual f.unop
  map_id M := by
    apply hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl

@[simp]
lemma dualFunctor_obj (C : RingWithAut.{u})
    (M : (SemilinearModule.{u, v} C)ᵒᵖ) :
    (dualFunctor C).obj M = (unop M).dual :=
  rfl

@[simp]
lemma dualFunctor_map (C : RingWithAut.{u})
    {M N : (SemilinearModule.{u, v} C)ᵒᵖ} (f : M ⟶ N) :
    (dualFunctor C).map f = Hom.dual f.unop :=
  rfl

/-- Contravariant linear duality is additive. -/
noncomputable instance dualFunctorAdditive (C : RingWithAut.{u}) :
    (dualFunctor C :
      (SemilinearModule.{u, v} C)ᵒᵖ ⥤
        SemilinearModule.{u, max u v} C).Additive where
  map_add := by
    intro M N f g
    apply hom_ext
    apply LinearMap.ext
    intro h
    apply LinearMap.ext
    intro x
    let h' : Module.Dual C.R (unop M).M := h
    change h' ((f + g).unop.toLinearMap x) =
      h' (f.unop.toLinearMap x) + h' (g.unop.toLinearMap x)
    rw [CategoryTheory.unop_add]
    simp only [add_toLinearMap, LinearMap.add_apply, map_add]

end SemilinearModule
end Novikov.Isocrystal.Abstract
