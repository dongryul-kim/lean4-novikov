module

public import Novikov.Isocrystal.Abstract.Real
public import Novikov.Isocrystal.Abstract.DoubleDual
public import Novikov.Isocrystal.Equiv
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Duality and internal Hom for Novikov isocrystals

This file exposes concrete computations and functorial maps for the existing
Novikov-isocrystal dual and internal Hom. Implementations specialize the generic
semilinear-module API through the exact comparison in `Abstract.Real`.

## Main declarations

* `NovikovIsocrystal.internalHomFunctor`: internal Hom, contravariant in its
  source and covariant in its target.
* `NovikovIsocrystal.dualFunctor`: additive contravariant duality.
* `NovikovIsocrystal.doubleDualIso`: canonical double-dual reflexivity.
-/

@[expose] public section

open CategoryTheory

namespace Novikov

open Isocrystal.Abstract

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]

namespace NovikovIsocrystal

/-- The carrier of the dual is the ordinary linear dual. -/
lemma dual_M (M : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    M.dual.M = Module.Dual (RealNovikovSeries A) M.M :=
  rfl

/-- Forward Frobenius on the dual acts by inverse conjugation and coefficient
Frobenius. -/
lemma dual_F_apply (M : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    (f : Module.Dual (RealNovikovSeries A) M.M) (x : M.M) :
    (show Module.Dual (RealNovikovSeries A) M.M from M.dual.frobeniusEquiv f) x =
      frobeniusRingHom (Λ := Λ) (f (M.frobeniusEquiv.symm x)) :=
  SemilinearModule.dual_semilinearAut_apply M.toSemilinearModule f x

/-- Inverse Frobenius on the dual acts by forward conjugation and inverse
coefficient Frobenius. -/
lemma dual_F_symm_apply (M : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    (f : Module.Dual (RealNovikovSeries A) M.M) (x : M.M) :
    (show Module.Dual (RealNovikovSeries A) M.M from M.dual.frobeniusEquiv.symm f) x =
      frobeniusRingHomInv (Λ := Λ) (f (M.frobeniusEquiv x)) :=
  SemilinearModule.dual_semilinearAut_symm_apply M.toSemilinearModule f x

/-- The carrier of the internal Hom is the module of linear maps. -/
lemma internalHom_M (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    (M.internalHom N).M = (M.M →ₗ[RealNovikovSeries A] N.M) :=
  rfl

/-- Forward Frobenius on internal Hom is conjugation by the target and inverse
source Frobenius. -/
lemma internalHom_F_apply (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    (f : M.M →ₗ[RealNovikovSeries A] N.M) (x : M.M) :
    (show M.M →ₗ[RealNovikovSeries A] N.M from (M.internalHom N).frobeniusEquiv f) x =
      N.frobeniusEquiv (f (M.frobeniusEquiv.symm x)) :=
  SemilinearModule.internalHom_semilinearAut_apply
    M.toSemilinearModule N.toSemilinearModule f x

/-- Inverse Frobenius on internal Hom is conjugation by inverse target and
forward source Frobenius. -/
lemma internalHom_F_symm_apply (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    (f : M.M →ₗ[RealNovikovSeries A] N.M) (x : M.M) :
    (show M.M →ₗ[RealNovikovSeries A] N.M from
      (M.internalHom N).frobeniusEquiv.symm f) x =
      N.frobeniusEquiv.symm (f (M.frobeniusEquiv x)) :=
  SemilinearModule.internalHom_semilinearAut_symm_apply
    M.toSemilinearModule N.toSemilinearModule f x

namespace Hom

/-- Precomposition in the source and postcomposition in the target induce an
isocrystal morphism between internal Homs. -/
noncomputable def internalHomMap
    {M' M N N' : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : M' ⟶ M) (g : N ⟶ N') :
    M.internalHom N ⟶ M'.internalHom N' :=
  (SemilinearModule.Hom.internalHomMap
    f.toSemilinearModule g.toSemilinearModule).toNovikovIsocrystal

/-- The underlying map of simultaneous internal-Hom functoriality is ordinary
precomposition followed by postcomposition. -/
@[simp]
lemma internalHomMap_toLinearMap
    {M' M N N' : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : M' ⟶ M) (g : N ⟶ N') :
    (internalHomMap f g).toLinearMap =
      (LinearMap.llcomp (RealNovikovSeries A) M'.M N.M N'.M g.toLinearMap).comp
        (LinearMap.lcomp (RealNovikovSeries A) N.M f.toLinearMap) :=
  rfl

/-- Simultaneous internal-Hom functoriality acts by composition. -/
lemma internalHomMap_apply
    {M' M N N' : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : M' ⟶ M) (g : N ⟶ N')
    (h : M.M →ₗ[RealNovikovSeries A] N.M) (x : M'.M) :
    (show M'.M →ₗ[RealNovikovSeries A] N'.M from internalHomMap f g h) x =
      g (h (f x)) :=
  rfl

/-- Precomposition induces a morphism between internal Homs. -/
noncomputable def internalHomPrecomp
    {M' M : NovikovIsocrystal.{u, v} (Λ := Λ) A} (f : M' ⟶ M)
    (N : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    M.internalHom N ⟶ M'.internalHom N :=
  internalHomMap f (𝟙 N)

/-- The underlying precomposition map is `LinearMap.lcomp`. -/
@[simp]
lemma internalHomPrecomp_toLinearMap
    {M' M : NovikovIsocrystal.{u, v} (Λ := Λ) A} (f : M' ⟶ M)
    (N : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    (internalHomPrecomp f N).toLinearMap =
      LinearMap.lcomp (RealNovikovSeries A) N.M f.toLinearMap := by
  apply LinearMap.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- The internal-Hom precomposition morphism evaluates by precomposition. -/
lemma internalHomPrecomp_apply
    {M' M : NovikovIsocrystal.{u, v} (Λ := Λ) A} (f : M' ⟶ M)
    (N : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    (h : M.M →ₗ[RealNovikovSeries A] N.M) (x : M'.M) :
    (show M'.M →ₗ[RealNovikovSeries A] N.M from internalHomPrecomp f N h) x =
      h (f x) :=
  rfl

/-- Postcomposition induces a morphism between internal Homs. -/
noncomputable def internalHomPostcomp
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    {N N' : NovikovIsocrystal.{u, v} (Λ := Λ) A} (g : N ⟶ N') :
    M.internalHom N ⟶ M.internalHom N' :=
  internalHomMap (𝟙 M) g

/-- The underlying postcomposition map is `LinearMap.llcomp`. -/
@[simp]
lemma internalHomPostcomp_toLinearMap
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    {N N' : NovikovIsocrystal.{u, v} (Λ := Λ) A} (g : N ⟶ N') :
    (internalHomPostcomp M g).toLinearMap =
      LinearMap.llcomp (RealNovikovSeries A) M.M N.M N'.M g.toLinearMap := by
  apply LinearMap.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- The internal-Hom postcomposition morphism evaluates by postcomposition. -/
lemma internalHomPostcomp_apply
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    {N N' : NovikovIsocrystal.{u, v} (Λ := Λ) A} (g : N ⟶ N')
    (h : M.M →ₗ[RealNovikovSeries A] N.M) (x : M.M) :
    (show M.M →ₗ[RealNovikovSeries A] N'.M from internalHomPostcomp M g h) x =
      g (h x) :=
  rfl

/-- Precomposition by the identity is the identity morphism. -/
@[simp]
lemma internalHomPrecomp_id (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    internalHomPrecomp (𝟙 M) N = 𝟙 (M.internalHom N) := by
  apply NovikovIsocrystal.Hom.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- Precomposition reverses composition. -/
lemma internalHomPrecomp_comp
    {M₁ M₂ M₃ : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (N : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    internalHomPrecomp (f ≫ g) N =
      internalHomPrecomp g N ≫ internalHomPrecomp f N := by
  apply NovikovIsocrystal.Hom.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- Postcomposition by the identity is the identity morphism. -/
@[simp]
lemma internalHomPostcomp_id (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    internalHomPostcomp M (𝟙 N) = 𝟙 (M.internalHom N) := by
  apply NovikovIsocrystal.Hom.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- Postcomposition preserves composition order. -/
lemma internalHomPostcomp_comp
    (M : NovikovIsocrystal.{u, v} (Λ := Λ) A)
    {N₁ N₂ N₃ : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    internalHomPostcomp M (f ≫ g) =
      internalHomPostcomp M f ≫ internalHomPostcomp M g := by
  apply NovikovIsocrystal.Hom.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- A morphism of isocrystals induces a morphism of duals by precomposition. -/
noncomputable def dual {M N : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : M ⟶ N) : N.dual ⟶ M.dual :=
  (SemilinearModule.Hom.dual f.toSemilinearModule).toNovikovIsocrystal

/-- The underlying map of a dual morphism is `LinearMap.dualMap`. -/
@[simp]
lemma dual_toLinearMap {M N : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : M ⟶ N) :
    f.dual.toLinearMap = f.toLinearMap.dualMap :=
  rfl

/-- A dual morphism evaluates by precomposition. -/
lemma dual_apply {M N : NovikovIsocrystal.{u, v} (Λ := Λ) A}
    (f : M ⟶ N) (g : Module.Dual (RealNovikovSeries A) N.M) (x : M.M) :
    (show Module.Dual (RealNovikovSeries A) M.M from f.dual g) x = g (f x) :=
  rfl

end Hom

open Opposite

/-- Internal Hom as a functor, contravariant in its source and covariant in
its target. -/
noncomputable def internalHomFunctor :
    (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ×
        NovikovIsocrystal.{u, v} (Λ := Λ) A ⥤
      NovikovIsocrystal.{u, v} (Λ := Λ) A where
  obj X := (unop X.1).internalHom X.2
  map f := Hom.internalHomMap f.1.unop f.2
  map_id X := by
    apply Hom.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply Hom.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl

/-- Object projection for the internal-Hom functor. -/
@[simp]
lemma internalHomFunctor_obj
    (X : (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ×
      NovikovIsocrystal.{u, v} (Λ := Λ) A) :
    internalHomFunctor.obj X = (unop X.1).internalHom X.2 :=
  rfl

/-- Morphism projection for the internal-Hom functor. -/
@[simp]
lemma internalHomFunctor_map
    {X Y : (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ×
      NovikovIsocrystal.{u, v} (Λ := Λ) A} (f : X ⟶ Y) :
    internalHomFunctor.map f = Hom.internalHomMap f.1.unop f.2 :=
  rfl

/-- Linear duality as a contravariant functor on Novikov isocrystals. -/
noncomputable def dualFunctor :
    (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ⥤
      NovikovIsocrystal.{u, max u v} (Λ := Λ) A where
  obj M := (unop M).dual
  map f := Hom.dual f.unop
  map_id M := by
    apply Hom.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply Hom.ext
    intro h
    apply LinearMap.ext
    intro x
    rfl

/-- Object projection for the dual functor. -/
@[simp]
lemma dualFunctor_obj (M : (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ) :
    dualFunctor.obj M = (unop M).dual :=
  rfl

/-- Morphism projection for the dual functor. -/
@[simp]
lemma dualFunctor_map
    {M N : (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ} (f : M ⟶ N) :
    dualFunctor.map f = Hom.dual f.unop :=
  rfl

/-- Contravariant duality is additive on morphisms. -/
noncomputable instance dualFunctorAdditive :
    (dualFunctor (Λ := Λ) (A := A) :
      (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ⥤
        NovikovIsocrystal.{u, max u v} (Λ := Λ) A).Additive where
  map_add := by
    intro M N f g
    apply Hom.ext
    intro h
    apply LinearMap.ext
    intro x
    let h' : Module.Dual (RealNovikovSeries A) (unop M).M := h
    change h' ((f + g).unop.toLinearMap x) =
      h' (f.unop.toLinearMap x) + h' (g.unop.toLinearMap x)
    rw [CategoryTheory.unop_add]
    simp only [add_toLinearMap, LinearMap.add_apply, map_add]

/-- The canonical evaluation morphism into the double dual, specialized from
semilinear modules. -/
noncomputable def doubleDualHom
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    M ⟶ M.dual.dual :=
  (SemilinearModule.doubleDualHom M.toSemilinearModule).toNovikovIsocrystal

/-- Double-dual evaluation acts by ordinary evaluation. -/
@[simp]
lemma doubleDualHom_apply
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) (x : M.M) :
    doubleDualHom M x = (Module.evalEquiv (RealNovikovSeries A) M.M) x :=
  rfl

/-- A finite-projective Novikov isocrystal is canonically isomorphic to its
double dual. -/
noncomputable def doubleDualIso
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    M ≅ M.dual.dual :=
  isoOfLinearEquiv (Module.evalEquiv (RealNovikovSeries A) M.M)
    (doubleDualHom M).commute_frobenius

/-- The forward double-dual isomorphism is the evaluation map. -/
@[simp]
lemma doubleDualIso_hom_toLinearMap
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    (doubleDualIso M).hom.toLinearMap =
      (Module.evalEquiv (RealNovikovSeries A) M.M).toLinearMap :=
  rfl

/-- The inverse double-dual isomorphism is inverse evaluation. -/
@[simp]
lemma doubleDualIso_inv_toLinearMap
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    (doubleDualIso M).inv.toLinearMap =
      (Module.evalEquiv (RealNovikovSeries A) M.M).symm.toLinearMap :=
  rfl


end NovikovIsocrystal

end Novikov
