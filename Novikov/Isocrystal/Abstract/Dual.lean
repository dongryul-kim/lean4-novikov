module

public import Novikov.Isocrystal.Abstract.Category
public import Novikov.LinearAlgebra.Projective.Hom
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Defs -- shake: keep (dual maps)
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Tactic.Simps.Basic

/-!
# Duality and internal Hom for abstract semilinear modules

This file equips finite-projective semilinear modules with internal Homs and
linear duals. It provides precomposition, postcomposition, the internal-Hom
bifunctor, and the additive contravariant dual functor without imposing a
monoidal structure. Evaluation identifies the identity functor with the double dual.
When the module universe contains the coefficient ring, `dualEquivalence` exhibits
linear duality as an equivalence with the opposite category.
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

/-- The fixed vectors of the internal Hom are exactly the equivariant linear maps. -/
lemma internalHom_semilinearAut_eq_self_iff (M : SemilinearModule.{u, v} C)
    (N : SemilinearModule.{u, w} C) (f : M.M →ₗ[C.R] N.M) :
    (internalHom M N).semilinearAut f = f ↔ ∀ x, N.semilinearAut (f x) = f (M.semilinearAut x) := by
  change (show M.M →ₗ[C.R] N.M from (internalHom M N).semilinearAut f) = f ↔ _
  rw [LinearMap.ext_iff]
  simp only [internalHom_semilinearAut_apply]
  constructor
  · intro h x
    simpa only [M.semilinearAut.symm_apply_apply] using h (M.semilinearAut x)
  · intro h x
    simpa only [M.semilinearAut.apply_symm_apply] using h (M.semilinearAut.symm x)

/-- Semilinear-module morphisms are the fixed sections of the internal Hom. -/
noncomputable def homAddEquivFixedSections (M N : SemilinearModule.{u, v} C) :
    (M ⟶ N) ≃+ (M.internalHom N).fixedSections where
  toFun f := ⟨f.toLinearMap, (internalHom_semilinearAut_eq_self_iff M N _).mpr f.commute⟩
  invFun g := ⟨g.val, (internalHom_semilinearAut_eq_self_iff M N _).mp g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma coe_homAddEquivFixedSections_apply {M N : SemilinearModule.{u, v} C} (f : M ⟶ N) :
    (homAddEquivFixedSections M N f).val = f.toLinearMap := rfl

@[simp]
lemma homAddEquivFixedSections_symm_apply_toLinearMap {M N : SemilinearModule.{u, v} C}
    (g : (M.internalHom N).fixedSections) :
    ((homAddEquivFixedSections M N).symm g).toLinearMap = g.val := rfl

namespace Hom

@[simp]
lemma internalHom_semilinearAut_toLinearMap {M N : SemilinearModule.{u, v} C} (f : M ⟶ N) :
    (M.internalHom N).semilinearAut f.toLinearMap = f.toLinearMap :=
  (homAddEquivFixedSections M N f).property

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
      change N'.semilinearAut
          (g (h' (f (M'.semilinearAut.symm x)))) =
        g (N.semilinearAut (h' (M.semilinearAut.symm (f x))))
      rw [g.commute_apply, f.commute_symm_apply] }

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

@[simp]
lemma internalHomPrecomp_id (M : SemilinearModule.{u, v} C) (N : SemilinearModule.{u, w} C) :
    internalHomPrecomp (𝟙 M) N = 𝟙 (M.internalHom N) :=
  Hom.ext fun _ => LinearMap.ext fun _ => rfl

lemma internalHomPrecomp_comp {M₁ M₂ M₃ : SemilinearModule.{u, v} C}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (N : SemilinearModule.{u, w} C) :
    internalHomPrecomp (f ≫ g) N = internalHomPrecomp g N ≫ internalHomPrecomp f N :=
  Hom.ext fun _ => LinearMap.ext fun _ => rfl

@[simp]
lemma internalHomPostcomp_id (M : SemilinearModule.{u, v} C) (N : SemilinearModule.{u, w} C) :
    internalHomPostcomp M (𝟙 N) = 𝟙 (M.internalHom N) :=
  Hom.ext fun _ => LinearMap.ext fun _ => rfl

lemma internalHomPostcomp_comp (M : SemilinearModule.{u, v} C)
    {N₁ N₂ N₃ : SemilinearModule.{u, w} C} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    internalHomPostcomp M (f ≫ g) = internalHomPostcomp M f ≫ internalHomPostcomp M g :=
  Hom.ext fun _ => LinearMap.ext fun _ => rfl

end Hom

open Opposite

/-- Internal Hom as a functor, contravariant in its source and covariant in its
target. -/
@[simps obj map]
noncomputable def internalHomFunctor (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ × SemilinearModule.{u, w} C ⥤
      SemilinearModule.{u, max v w} C where
  obj X := internalHom (unop X.1) X.2
  map f := Hom.internalHomMap f.1.unop f.2
  map_id _ := Hom.ext fun _ => LinearMap.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => LinearMap.ext fun _ => rfl

/-- Transport internal Hom along isomorphisms in both variables. -/
@[simps! hom inv]
noncomputable def internalHomCongr {M M' : SemilinearModule.{u, v} C}
    {N N' : SemilinearModule.{u, w} C} (e : M ≅ M') (i : N ≅ N') :
    M.internalHom N ≅ M'.internalHom N' :=
  (internalHomFunctor.{u, v, w} C).mapIso (e.symm.op.prod i)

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
lemma dual_id (M : SemilinearModule.{u, v} C) : Hom.dual (𝟙 M) = 𝟙 M.dual :=
  internalHomPrecomp_id M (scalar C)

@[simp]
lemma dual_comp {M N P : SemilinearModule.{u, v} C} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).dual = g.dual ≫ f.dual :=
  internalHomPrecomp_comp f g (scalar C)

@[simp]
lemma dual_zero (M N : SemilinearModule.{u, v} C) : Hom.dual (0 : M ⟶ N) = 0 :=
  hom_ext _ _ (map_zero (Module.Dual.transpose (R := C.R) (M := M.M) (M' := N.M)))

@[simp]
lemma dual_add {M N : SemilinearModule.{u, v} C} (f g : M ⟶ N) :
    (f + g).dual = f.dual + g.dual :=
  hom_ext _ _ (map_add Module.Dual.transpose f.toLinearMap g.toLinearMap)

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
@[simps obj map]
noncomputable def dualFunctor (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ ⥤
      SemilinearModule.{u, max u v} C where
  obj M := (unop M).dual
  map f := Hom.dual f.unop
  map_id M := Hom.dual_id M.unop
  map_comp f g := Hom.dual_comp g.unop f.unop

/-- Duality sends an isomorphism to an isomorphism in the opposite direction. -/
@[simps! hom inv]
noncomputable def dualIso {M N : SemilinearModule.{u, v} C} (e : M ≅ N) : N.dual ≅ M.dual :=
  (dualFunctor C).mapIso e.op

/-- Contravariant linear duality is additive. -/
instance dualFunctorAdditive (C : RingWithAut.{u}) : (dualFunctor.{u, v} C).Additive where
  map_add {_ _} f g := Hom.dual_add f.unop g.unop

/-- The canonical evaluation morphism into the double dual. -/
noncomputable def doubleDualHom (M : SemilinearModule.{u, max u v} C) : M ⟶ M.dual.dual where
  toLinearMap := (Module.evalEquiv C.R M.M).toLinearMap
  commute := by
    intro x
    apply LinearMap.ext
    intro f
    let f' : Module.Dual C.R M.M := f
    change C.σ ((show Module.Dual C.R M.M from M.dual.semilinearAut.symm f') x) =
      f' (M.semilinearAut x)
    rw [dual_semilinearAut_symm_apply, C.σ.apply_symm_apply]

@[simp]
lemma doubleDualHom_apply (M : SemilinearModule.{u, max u v} C) (x : M.M) :
    doubleDualHom M x = (Module.evalEquiv C.R M.M) x := rfl

/-- A finite projective semilinear module is canonically reflexive. -/
noncomputable def doubleDualIso (M : SemilinearModule.{u, max u v} C) : M ≅ M.dual.dual :=
  isoOfLinearEquiv (Module.evalEquiv C.R M.M) (doubleDualHom M).commute

@[simp]
lemma doubleDualIso_hom (M : SemilinearModule.{u, max u v} C) :
    (doubleDualIso M).hom = doubleDualHom M := rfl

@[simp]
lemma doubleDualHom_toLinearMap (M : SemilinearModule.{u, max u v} C) :
    (doubleDualHom M).toLinearMap = (Module.evalEquiv C.R M.M).toLinearMap := rfl

@[simp]
lemma doubleDualIso_inv_toLinearMap (M : SemilinearModule.{u, max u v} C) :
    (doubleDualIso M).inv.toLinearMap = (Module.evalEquiv C.R M.M).symm.toLinearMap := rfl

lemma doubleDualHom_naturality {M N : SemilinearModule.{u, max u v} C} (f : M ⟶ N) :
    f ≫ doubleDualHom N = doubleDualHom M ≫ f.dual.dual :=
  hom_ext _ _ (Module.Dual.eval_naturality f.toLinearMap).symm

/-- Evaluation identifies the identity functor with the double dual. -/
@[simps! hom_app inv_app]
noncomputable def doubleDualNatIso (C : RingWithAut.{u}) :
    𝟭 (SemilinearModule.{u, max u v} C) ≅ (dualFunctor C).rightOp ⋙ dualFunctor C :=
  NatIso.ofComponents doubleDualIso doubleDualHom_naturality

@[simp]
lemma dual_doubleDualIso_inv (M : SemilinearModule.{u, max u v} C) :
    (doubleDualIso M).inv.dual = doubleDualHom M.dual :=
  hom_ext _ _ (Module.symm_dualMap_evalEquiv C.R M.M)

@[simp]
lemma dual_doubleDualHom (M : SemilinearModule.{u, max u v} C) :
    (doubleDualHom M).dual = (doubleDualIso M.dual).inv :=
  ((dualIso (doubleDualIso M)).hom_eq_inv (doubleDualIso M.dual)).mpr
    (dual_doubleDualIso_inv M).symm

/-- Contravariant linear duality is an equivalence, with inverse given by duality again. -/
noncomputable def dualEquivalence (C : RingWithAut.{u}) :
    (SemilinearModule.{u, max u v} C)ᵒᵖ ≌ SemilinearModule.{u, max u v} C where
  functor := dualFunctor C
  inverse := (dualFunctor C).rightOp
  unitIso := NatIso.op (doubleDualNatIso C).symm
  counitIso := (doubleDualNatIso C).symm
  functor_unitIso_comp X :=
    (doubleDualIso X.unop.dual).comp_inv_eq_id.mpr (dual_doubleDualIso_inv X.unop)

instance : (dualFunctor.{u, max u v} C).IsEquivalence :=
  (dualEquivalence C).isEquivalence_functor

end SemilinearModule
end Novikov.Isocrystal.Abstract
