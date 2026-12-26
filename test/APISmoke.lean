module

import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.Projective -- shake: keep (finite projective modules)
import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (base change functor)
import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (Hom modules)
import Novikov.Isocrystal.Abstract.Basic -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Category -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.BaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Dual -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.DualBaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.Constant -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Abstract.ConstantFullFaithful -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)
import Novikov.Isocrystal.Basic -- shake: keep (direct API dependency)
import Novikov.Isocrystal.BaseChange -- shake: keep (direct API dependency)
import Novikov.Series.Projective -- shake: keep (projectivity descent)
import Novikov.Series.Frobenius.Submodule -- shake: keep (coefficientwise submodules)
import Novikov.Isocrystal.Constant -- shake: keep (direct API dependency)
import Novikov.Isocrystal.ConstantBaseChange -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Field.Contraction -- shake: keep (contraction operator)
import Novikov.Isocrystal.Field.Eigenvector
import Novikov.Isocrystal.Injective -- shake: keep (direct API dependency)
import Novikov.Isocrystal.Lattice -- shake: keep (direct API dependency)
import Novikov.Series.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Finite -- shake: keep (direct API dependency)
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Order.Northcott
import Mathlib.CategoryTheory.Equivalence
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Module.End
import Novikov.Series.Exact -- shake: keep (direct API dependency)
import Novikov.Series.Functor -- shake: keep (exact functor)
import Novikov.Series.Map -- shake: keep (coefficient maps)
import Novikov.Series.Convolution -- shake: keep (convolution over additive monoids)
import Novikov.Series.Ring -- shake: keep (direct API dependency)
import Novikov.Series.OneVar -- shake: keep (direct API dependency)
import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Field -- shake: keep (direct API dependency)
import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
import Novikov.Series.Module -- shake: keep (direct API dependency)
import Novikov.Series.Module.BaseChange -- shake: keep (base-change equivalence)
import Novikov.Series.Module.Compatibility -- shake: keep (coefficient base change)
import Novikov.Series.Product

/-!
# Series and isocrystal API smoke tests

See `LinearAlgebraSmoke.lean` for the underlying module API, `SubstitutionSmoke.lean` for
variable and exponent changes, `OneVarSmoke.lean` for scalar exponents, and `DescentSmoke.lean`
for the descent interfaces.
-/

namespace Novikov

section RingsWithAutomorphism

open Isocrystal.Abstract LinearAlgebra

universe u v w x u₀ v₀ w₀ x₀

variable {C : RingWithAut.{u}} {D : RingWithAut.{v}}
  {E : RingWithAut.{w}} {X : RingWithAut.{x}}
example (C : RingWithAut.{u}) : CommRing C.R := inferInstance
example (R : Type u) [CommRing R] :
    (RingWithAut.trivial R).σ = RingEquiv.refl R := rfl
example (F : RingWithAut.Hom C D) (r : C.R) :
    D.σ (F.toRingHom r) = F.toRingHom (C.σ r) :=
  F.intertwines_apply r
example (G : RingWithAut.Hom D E) (F : RingWithAut.Hom C D) :
    (G.comp F).toRingHom = G.toRingHom.comp F.toRingHom := by
  simp
example (F : RingWithAut.Hom C D) :
    (RingWithAut.Hom.id D).comp F = F ∧
      F.comp (RingWithAut.Hom.id C) = F := by
  simp
example (H : RingWithAut.Hom E X) (G : RingWithAut.Hom D E)
    (F : RingWithAut.Hom C D) :
    (H.comp G).comp F = H.comp (G.comp F) :=
  RingWithAut.Hom.comp_assoc H G F

variable {E₁ : ExtendedRingWithAut.{u, u₀}}
  {E₂ : ExtendedRingWithAut.{v, v₀}}
  {E₃ : ExtendedRingWithAut.{w, w₀}}
  {E₄ : ExtendedRingWithAut.{x, x₀}}
example (E : ExtendedRingWithAut.{u, u₀}) : CommRing E.R₀ := inferInstance
example (F : ExtendedRingWithAut.Hom E₁ E₂) (r : E₁.R₀) :
    F.toRingWithAutHom.toRingHom (E₁.ι r) = E₂.ι (F.toRingHom₀ r) :=
  F.comm_ι_apply r
example (G : ExtendedRingWithAut.Hom E₂ E₃)
    (F : ExtendedRingWithAut.Hom E₁ E₂) :
    (G.comp F).toRingWithAutHom =
        G.toRingWithAutHom.comp F.toRingWithAutHom ∧
      (G.comp F).toRingHom₀ = G.toRingHom₀.comp F.toRingHom₀ := by
  simp
example (F : ExtendedRingWithAut.Hom E₁ E₂) :
    (ExtendedRingWithAut.Hom.id E₂).comp F = F ∧
      F.comp (ExtendedRingWithAut.Hom.id E₁) = F := by
  simp
example (K : ExtendedRingWithAut.Hom E₃ E₄)
    (G : ExtendedRingWithAut.Hom E₂ E₃)
    (F : ExtendedRingWithAut.Hom E₁ E₂) :
    (K.comp G).comp F = K.comp (G.comp F) :=
  ExtendedRingWithAut.Hom.comp_assoc K G F

end RingsWithAutomorphism

section AbstractSemilinearModules

open CategoryTheory Isocrystal.Abstract LinearAlgebra

universe u v

variable {C : RingWithAut.{u}}
  {M N P : SemilinearModule.{u, v} C}
example (M : SemilinearModule.{u, v} C) : AddCommGroup M.M := inferInstance
example : SemilinearModule.mk M.toFiniteProjectiveModule M.semilinearAut = M := rfl
example : (M.internalHom N).toFiniteProjectiveModule =
    M.toFiniteProjectiveModule.homModule N.toFiniteProjectiveModule := rfl
example : (M.internalHom N).semilinearAut = M.semilinearAut.arrowCongr N.semilinearAut := rfl
example (f : SemilinearModule.Hom M N) (x : M.M) :
    f x = f.toLinearMap x := rfl
example (f : SemilinearModule.Hom M N) (x : M.M) :
    N.semilinearAut (f x) = f (M.semilinearAut x) :=
  f.commute_apply x
noncomputable example : Category (SemilinearModule.{u, v} C) := inferInstance
noncomputable example : Preadditive (SemilinearModule.{u, v} C) := inferInstance
noncomputable example (f : M ⟶ N) (x : M.M) :
    f x = f.toLinearMap x := rfl
noncomputable example (f : M ⟶ N) (x : M.M) :
    N.semilinearAut (f x) = f (M.semilinearAut x) :=
  SemilinearModule.Hom.commute_apply f x
noncomputable example :
    (𝟙 M : SemilinearModule.Hom M M).toLinearMap = LinearMap.id := by
  simp
noncomputable example (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  simp
noncomputable example (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by
  simp
noncomputable example (f g : M ⟶ N) (h : N ⟶ P) :
    (f + g) ≫ h = f ≫ h + g ≫ h := by
  simp
noncomputable example (f : M ⟶ N) (g h : N ⟶ P) :
    f ≫ (g + h) = f ≫ g + f ≫ h := by
  rw [Preadditive.comp_add]

example : (SemilinearModule.forgetAut.{u, v} C).Faithful := inferInstance
example : (SemilinearModule.forgetAut.{u, v} C).Additive := inferInstance
example (f : M ⟶ N) : (SemilinearModule.forgetAut C).map f = f.toLinearMap :=
  SemilinearModule.forgetAut_map C f
example (f : M ⟶ N) (x y : M.M) : f (x + y) = f x + f y := map_add f x y
example (f : M ⟶ N) (r : C.R) (x : M.M) : f (r • x) = r • f x := map_smul f r x
example (f : M ⟶ N) : (M.internalHom N).semilinearAut f.toLinearMap = f.toLinearMap :=
  f.internalHom_semilinearAut_toLinearMap

example : (SemilinearModule.fixedSectionsFunctor.{u, v} C).Additive := inferInstance
example (x : M.M) : x ∈ M.fixedSections ↔ M.semilinearAut x = x := by simp
example (f : M ⟶ N) (x : M.fixedSections) : (f.mapFixedSections x : N.M) = f x := by simp
example (e : M ≅ N) (y : N.fixedSections) :
    ((SemilinearModule.fixedSectionsCongr e).symm y : M.M) = e.inv y := by simp
example (f : M ⟶ N) : (SemilinearModule.homAddEquivFixedSections M N f).val = f.toLinearMap :=
  SemilinearModule.coe_homAddEquivFixedSections_apply f
example (x : (M.internalHom N).fixedSections) :
    ((SemilinearModule.homAddEquivFixedSections M N).symm x).toLinearMap = x.val :=
  SemilinearModule.homAddEquivFixedSections_symm_apply_toLinearMap x

end AbstractSemilinearModules

section AbstractSemilinearBaseChange

open CategoryTheory TensorProduct Isocrystal.Abstract LinearAlgebra

universe u v w x

variable {C : RingWithAut.{u}} {D : RingWithAut.{v}}
  (F : RingWithAut.Hom C D)
  {M N : SemilinearModule.{u, w} C}
example (M : SemilinearModule.{u, w} C) :
    (M.baseChange F).M =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       D.R ⊗[C.R] M.M) :=
  SemilinearModule.baseChange_M F M
example : (M.baseChange F).toFiniteProjectiveModule =
    M.toFiniteProjectiveModule.baseChange F.toRingHom := rfl
example (M : SemilinearModule.{u, w} C) (d : D.R) (m : M.M) :
    (M.baseChange F).semilinearAut
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         d ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       D.σ d ⊗ₜ[C.R] M.semilinearAut m) :=
  SemilinearModule.baseChange_semilinearAut_tmul F M d m
noncomputable example (φ : M ⟶ N) :
    (φ.baseChange F).toLinearMap =
      Novikov.LinearAlgebra.baseChangeMap F.toRingHom φ.toLinearMap := by
  simp
  rfl
noncomputable example (φ : M ⟶ N) (d : D.R) (m : M.M) :
    φ.baseChange F
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         d ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       d ⊗ₜ[C.R] φ m) := by
  simp
  rfl
noncomputable example :
    (SemilinearModule.baseChangeFunctor F).Additive := inferInstance
noncomputable example (φ : M ⟶ N) :
    (SemilinearModule.baseChangeFunctor F).map φ = φ.baseChange F := by
  simp
  rfl
noncomputable example (C : RingWithAut.{u})
    (M : SemilinearModule.{u, max u w} C) (c : C.R) (m : M.M) :
    SemilinearModule.baseChangeIdLinearEquiv M
        (letI : Algebra C.R C.R := (RingHom.id C.R).toAlgebra
         c ⊗ₜ[C.R] m) = c • m :=
  SemilinearModule.baseChangeIdLinearEquiv_tmul M c m
noncomputable example (C : RingWithAut.{u})
    (M : SemilinearModule.{u, max u w} C) :
    ((SemilinearModule.baseChangeIdIso C).hom.app M).toLinearMap =
      (SemilinearModule.baseChangeIdLinearEquiv M).toLinearMap :=
  SemilinearModule.baseChangeIdIso_hom C M

variable {E : RingWithAut.{w}}
  (G : RingWithAut.Hom D E)
  (P : SemilinearModule.{u, max u (max v (max w x))} C)
noncomputable example (e : E.R) (d : D.R) (p : P.M) :
    SemilinearModule.baseChangeCompLinearEquiv F G P
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         letI : Algebra D.R E.R := G.toRingHom.toAlgebra
         e ⊗ₜ[D.R] (d ⊗ₜ[C.R] p)) =
      (letI : Algebra D.R E.R := G.toRingHom.toAlgebra
       letI : Algebra C.R E.R := (G.toRingHom.comp F.toRingHom).toAlgebra
       (d • e) ⊗ₜ[C.R] p) := by
  simp
  rfl
noncomputable example :
    ((SemilinearModule.baseChangeCompIso F G).hom.app P).toLinearMap =
      (SemilinearModule.baseChangeCompLinearEquiv F G P).toLinearMap :=
  SemilinearModule.baseChangeCompIso_hom F G P

noncomputable example (I : RingWithAut.Hom C C) (h : I.toRingHom = RingHom.id C.R)
    (X : SemilinearModule.{u, max u w} C) : X.baseChange I ≅ X :=
  (SemilinearModule.baseChangeIdIsoOfEq I h).app X

example (H : RingWithAut.Hom C E) (h : G.toRingHom.comp F.toRingHom = H.toRingHom) :
    ((SemilinearModule.baseChangeCompIsoOfEq F G H h).hom.app P).toLinearMap =
      (baseChangeAssocOfEq F.toRingHom G.toRingHom h P.M).toLinearMap := rfl

end AbstractSemilinearBaseChange

section AbstractSemilinearDuality

open CategoryTheory Isocrystal.Abstract

universe u v w

variable {C : RingWithAut.{u}}
  {M : SemilinearModule.{u, v} C} {N : SemilinearModule.{u, w} C}
example : (SemilinearModule.internalHom M N).M = (M.M →ₗ[C.R] N.M) :=
  SemilinearModule.internalHom_M M N
example (f : M.M →ₗ[C.R] N.M) (x : M.M) :
    (show M.M →ₗ[C.R] N.M from
      (SemilinearModule.internalHom M N).semilinearAut f) x =
      N.semilinearAut (f (M.semilinearAut.symm x)) :=
  SemilinearModule.internalHom_semilinearAut_apply M N f x
example (f : M.M →ₗ[C.R] N.M) (x : M.M) :
    (show M.M →ₗ[C.R] N.M from
      (SemilinearModule.internalHom M N).semilinearAut.symm f) x =
      N.semilinearAut.symm (f (M.semilinearAut x)) :=
  SemilinearModule.internalHom_semilinearAut_symm_apply M N f x

variable {M' M₁ N₁ N' : SemilinearModule.{u, v} C}

noncomputable example (f : M' ⟶ M₁) (g : N₁ ⟶ N')
    (h : M₁.M →ₗ[C.R] N₁.M) (x : M'.M) :
    (show M'.M →ₗ[C.R] N'.M from
      SemilinearModule.Hom.internalHomMap f g h) x = g (h (f x)) :=
  SemilinearModule.Hom.internalHomMap_apply f g h x
noncomputable example (f : M' ⟶ M₁)
    (h : M₁.M →ₗ[C.R] N₁.M) (x : M'.M) :
    (show M'.M →ₗ[C.R] N₁.M from
      SemilinearModule.Hom.internalHomPrecomp f N₁ h) x = h (f x) :=
  SemilinearModule.Hom.internalHomPrecomp_apply f N₁ h x
noncomputable example (g : N₁ ⟶ N')
    (h : M₁.M →ₗ[C.R] N₁.M) (x : M₁.M) :
    (show M₁.M →ₗ[C.R] N'.M from
      SemilinearModule.Hom.internalHomPostcomp M₁ g h) x = g (h x) :=
  SemilinearModule.Hom.internalHomPostcomp_apply M₁ g h x
noncomputable example (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ × SemilinearModule.{u, w} C ⥤
      SemilinearModule.{u, max v w} C :=
  SemilinearModule.internalHomFunctor C
example {N₂ : SemilinearModule.{u, w} C} (e : M ≅ M') (i : N ≅ N₂) :
    (SemilinearModule.internalHomCongr e i).hom =
      SemilinearModule.Hom.internalHomMap e.inv i.hom := by simp
example : M.dual.M = Module.Dual C.R M.M :=
  SemilinearModule.dual_M M
example (f : Module.Dual C.R M.M) (x : M.M) :
    (show Module.Dual C.R M.M from M.dual.semilinearAut f) x =
      C.σ (f (M.semilinearAut.symm x)) :=
  SemilinearModule.dual_semilinearAut_apply M f x
example (f : Module.Dual C.R M.M) (x : M.M) :
    (show Module.Dual C.R M.M from M.dual.semilinearAut.symm f) x =
      C.σ.symm (f (M.semilinearAut x)) :=
  SemilinearModule.dual_semilinearAut_symm_apply M f x
noncomputable example {P Q : SemilinearModule.{u, v} C} (f : P ⟶ Q)
    (g : Module.Dual C.R Q.M) (x : P.M) :
    (show Module.Dual C.R P.M from f.dual g) x = g (f x) :=
  SemilinearModule.Hom.dual_apply f g x
noncomputable example (C : RingWithAut.{u}) :
    (SemilinearModule.{u, v} C)ᵒᵖ ⥤
      SemilinearModule.{u, max u v} C :=
  SemilinearModule.dualFunctor C
noncomputable example (C : RingWithAut.{u}) :
    (SemilinearModule.dualFunctor C :
      (SemilinearModule.{u, v} C)ᵒᵖ ⥤
        SemilinearModule.{u, max u v} C).Additive :=
  inferInstance
noncomputable example (P : SemilinearModule.{u, max u v} C) :
    P ≅ P.dual.dual :=
  SemilinearModule.doubleDualIso P
example (e : M ≅ M') : (SemilinearModule.dualIso e).hom = e.hom.dual := by simp
example (f : M ⟶ M') (g : M' ⟶ M₁) : (f ≫ g).dual = g.dual ≫ f.dual := by simp
example (f g : M ⟶ M') : (f + g).dual = f.dual + g.dual := by simp
example {P Q : SemilinearModule.{u, max u v} C} (f : P ⟶ Q) :
    f ≫ Q.doubleDualHom = P.doubleDualHom ≫ f.dual.dual :=
  SemilinearModule.doubleDualHom_naturality f
example (P : SemilinearModule.{u, max u v} C) :
    (SemilinearModule.doubleDualNatIso C).hom.app P = P.doubleDualHom :=
  SemilinearModule.doubleDualNatIso_hom_app C P
example (P : SemilinearModule.{u, max u v} C) :
    P.doubleDualIso.hom.dual = P.dual.doubleDualIso.inv := by simp
example : (SemilinearModule.dualFunctor.{u, max u v} C).IsEquivalence := inferInstance

universe x

variable {D : RingWithAut.{x}} (F : RingWithAut.Hom C D)

example : (SemilinearModule.baseChangeInternalHomNatIso F).hom.app (Opposite.op M, N) =
    (SemilinearModule.baseChangeInternalHomIso F M N).hom :=
  SemilinearModule.baseChangeInternalHomNatIso_hom_app F (Opposite.op M, N)
example (P : SemilinearModule.{u, max u v} C) :
    (SemilinearModule.baseChangeDualNatIso F).inv.app (Opposite.op P) =
      (SemilinearModule.baseChangeDualIso F P).inv :=
  SemilinearModule.baseChangeDualNatIso_inv_app F (Opposite.op P)

end AbstractSemilinearDuality

section AbstractSemilinearConstants

open CategoryTheory Isocrystal.Abstract LinearAlgebra TensorProduct

universe u u₀ v

variable (E : ExtendedRingWithAut.{u, u₀})
  {P Q : FiniteProjectiveModule.{u₀, v} E.R₀}
example (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModule E P).M =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.R ⊗[E.R₀] P.M) :=
  constantSemilinearModule_M E P
example (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (p : P.M) :
    (constantSemilinearModule E P).semilinearAut
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.σ r ⊗ₜ[E.R₀] p) :=
  constantSemilinearModule_semilinearAut_tmul E P r p
example (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (p : P.M) :
    (constantSemilinearModule E P).semilinearAut.symm
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       E.σ.symm r ⊗ₜ[E.R₀] p) :=
  constantSemilinearModule_semilinearAut_symm_tmul E P r p
noncomputable example (f : P ⟶ Q) :
    (constantSemilinearModuleMap E f).toLinearMap =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       LinearMap.baseChange E.R f) := by
  simp
  rfl
noncomputable example (f : P ⟶ Q) (r : E.R) (p : P.M) :
    constantSemilinearModuleMap E f
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] p) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r ⊗ₜ[E.R₀] (show P.M →ₗ[E.R₀] Q.M from f) p) := by
  simp
  rfl
example (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleFunctor E).obj P =
      constantSemilinearModule E P :=
  constantSemilinearModuleFunctor_obj E P
noncomputable example (f : P ⟶ Q) :
    (constantSemilinearModuleFunctor E).map f =
      constantSemilinearModuleMap E f := by
  simp
  rfl
noncomputable example :
    (constantSemilinearModuleFunctor E :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).Additive :=
  inferInstance
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModule E (P.homModule Q)).M ≃ₗ[E.R]
      (SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q)).M :=
  constantSemilinearModuleInternalHomLinearEquiv E P Q
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (f : P.M →ₗ[E.R₀] Q.M) :
    constantSemilinearModuleInternalHomLinearEquiv E P Q
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r • LinearMap.baseChange E.R f) := by
  simp
  rfl
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    constantSemilinearModule E (P.homModule Q) ≅
      SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q) :=
  constantSemilinearModuleInternalHomIso E P Q
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleInternalHomIso E P Q).hom.toLinearMap =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).toLinearMap := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleInternalHomIso E P Q).inv.toLinearMap =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).symm.toLinearMap := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E (P.homModule Q)).M) :
    (constantSemilinearModuleInternalHomIso E P Q).hom x =
      constantSemilinearModuleInternalHomLinearEquiv E P Q x := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (f : (SemilinearModule.internalHom (constantSemilinearModule E P)
      (constantSemilinearModule E Q)).M) :
    (constantSemilinearModuleInternalHomIso E P Q).inv f =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).symm f := by
  simp
noncomputable example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (f : P.M →ₗ[E.R₀] Q.M) :
    (constantSemilinearModuleInternalHomIso E P Q).hom
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r • LinearMap.baseChange E.R f) :=
  constantSemilinearModuleInternalHomIso_hom_tmul E P Q r f

variable [Algebra E.R₀ E.R] (ha : algebraMap E.R₀ E.R = E.ι)

example (f : P ⟶ Q) :
    ((constantSemilinearModuleFunctorOfAlgebra E ha).map f).toLinearMap =
      LinearMap.baseChange E.R f := rfl

noncomputable example (hE : E.IsFixedRing) :
    (constantSemilinearModuleFunctorOfAlgebra E ha :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful :=
  constantSemilinearModuleFunctorOfAlgebra.fullyFaithful E ha hE

example : (constantSemilinearModuleFunctorOfAlgebra.{u, v, u₀} E ha).Additive := inferInstance
example : constantSemilinearModuleFunctorOfAlgebra.{u, v, u₀} E ha =
    constantSemilinearModuleFunctor E := constantSemilinearModuleFunctorOfAlgebra_eq E ha

end AbstractSemilinearConstants

section AbstractSemilinearConstantFullFaithfulness

open CategoryTheory Isocrystal.Abstract LinearAlgebra TensorProduct

universe u u₀ v

variable (E : ExtendedRingWithAut.{u, u₀})

example : E.fixedRing =
    E.σ.toRingHom.eqLocus (RingHom.id E.R) :=
  rfl
example : E.R₀ →+* E.fixedRing :=
  E.fixedRingMap
example (r : E.R₀) : (E.fixedRingMap r : E.R) = E.ι r := by
  simp
example : E.IsFixedRing ↔ Function.Bijective E.fixedRingMap :=
  Iff.rfl
example : E.fixedRing.toAddSubgroup =
    AddMonoidHom.ker
      (AddMonoidHom.id E.R - E.σ.toAddEquiv.toAddMonoidHom) :=
  E.fixedRing_toAddSubgroup_eq_ker

example (M : SemilinearModule.{u, v} E.toRingWithAut) :
    (M.fixedSectionsSubmodule E).toAddSubgroup = M.fixedSections := by simp

variable (hE : E.IsFixedRing)

example : Function.Injective E.ι :=
  hE.injective_ι
example {r : E.R} (hr : E.σ r = r) :
    ∃ a : E.R₀, r = E.ι a :=
  hE.exists_eq_ι hr
example (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E P).M) :
    (constantSemilinearModule E P).semilinearAut x = x ↔
      ∃ p : P.M,
        x = (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
          (1 : E.R) ⊗ₜ[E.R₀] p) :=
  constantSemilinearModule_fixed_iff E hE P x
noncomputable example :
    (constantSemilinearModuleFunctor E :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful :=
  constantSemilinearModuleFunctor.fullyFaithful E hE

example (P : FiniteProjectiveModule.{u₀, v} E.R₀) (p : P.M) :
    (constantSemilinearModuleFixedSectionsEquiv E hE P p).val =
      (letI := E.ι.toAlgebra; (1 : E.R) ⊗ₜ[E.R₀] p) :=
  coe_constantSemilinearModuleFixedSectionsEquiv_apply E hE P p
example (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) (f : P ⟶ Q) :
    constantSemilinearModuleHomEquiv E hE P Q f = (constantSemilinearModuleFunctor E).map f :=
  constantSemilinearModuleHomEquiv_apply E hE f

end AbstractSemilinearConstantFullFaithfulness

section RealNovikovSemilinearSpecialization

open CategoryTheory Isocrystal.Abstract LinearAlgebra TensorProduct NovikovIsocrystal
open scoped ChangeOfRings

universe u v w

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]

noncomputable example : RingWithAut.{u} :=
  realNovikovRingWithAut (Λ := Λ) A
noncomputable example : ExtendedRingWithAut.{u, u} :=
  realNovikovExtendedRingWithAut (Λ := Λ) A
example : (realNovikovExtendedRingWithAut (Λ := Λ) A).IsFixedRing :=
  realNovikovExtendedRingWithAut_isFixedRing A

variable {B : Type v} [CommRing B]

noncomputable example (f : A →+* B) :
    RingWithAut.Hom (realNovikovRingWithAut (Λ := Λ) A)
      (realNovikovRingWithAut (Λ := Λ) B) :=
  realNovikovRingWithAutHom f
example (f : A →+* B) :
    (realNovikovRingWithAutHom (Λ := Λ) f).toRingHom =
      mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f := rfl

variable (M N : NovikovIsocrystal.{u, v} (Λ := Λ) A)

-- Objects and morphisms work with the abstract API without any conversion.
example : NovikovIsocrystal.{u, v} (Λ := Λ) A =
    SemilinearModule.{u, v} (realNovikovRingWithAut (Λ := Λ) A) := rfl
example (f : M ⟶ N) : SemilinearModule.Hom M N := f
example (f : A →+* B) : M.baseChange f =
    SemilinearModule.baseChange (realNovikovRingWithAutHom f) M := rfl
example : M.dual = SemilinearModule.dual M := rfl
example : M.internalHom N = SemilinearModule.internalHom M N := rfl

example (f : A →+* B) (g : M ⟶ N) : (Hom.baseChange f g).toLinearMap =
    LinearAlgebra.baseChangeMap (mapRingHom f) g.toLinearMap :=
  Hom.baseChange_toLinearMap f g
example (f : A →+* B) (g : M ⟶ N) (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    Hom.baseChange f g (b ⊗ₜ[RealNovikovSeries A] m) =
      b ⊗ₜ[RealNovikovSeries A] g m :=
  Hom.baseChange_tmul f g b m
example (f : A →+* B) (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    (M.baseChange f).frobeniusEquiv (b ⊗ₜ[RealNovikovSeries A] m) =
      frobeniusRingHom (Λ := Λ) b ⊗ₜ[RealNovikovSeries A] M.frobeniusEquiv m :=
  NovikovIsocrystal.baseChange_frobeniusEquiv_tmul f M b m
noncomputable example (f : A →+* B) (g h : M ⟶ N) :
    (baseChangeFunctor f).map (g + h) =
      (baseChangeFunctor f).map g + (baseChangeFunctor f).map h := by
  simp
noncomputable example :
    baseChangeFunctor (Λ := Λ) (RingHom.id A) ≅
      𝟭 (NovikovIsocrystal.{u, max u w} (Λ := Λ) A) :=
  NovikovIsocrystal.baseChangeIdIso A
noncomputable example {C : Type w} [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    (baseChangeFunctor f :
        NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A ⥤
          NovikovIsocrystal.{v, max u (max v w)} (Λ := Λ) B) ⋙
      (baseChangeFunctor g :
        NovikovIsocrystal.{v, max u (max v w)} (Λ := Λ) B ⥤
          NovikovIsocrystal.{w, max u (max v w)} (Λ := Λ) C) ≅
      (baseChangeFunctor (g.comp f) :
        NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A ⥤
          NovikovIsocrystal.{w, max u (max v w)} (Λ := Λ) C) :=
  NovikovIsocrystal.baseChangeCompIso f g
noncomputable example {D : Type u} [CommRing D] (q : A →+* D) :
    (constantFunctor.{u, w} (Λ := Λ) A ⋙ baseChangeFunctor q) ≅
      (FiniteProjectiveModule.baseChangeFunctor q ⋙ constantFunctor (Λ := Λ) D) :=
  constantBaseChangeIso q
example {D : Type u} [CommRing D] (q : A →+* D)
    (M₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A)
    (hM₀ : M₀.IsConstant) :
    NovikovIsocrystal.IsConstant.{u, max u w} (M₀.baseChange q) :=
  hM₀.baseChange q
example (M₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A)
    (r : RealNovikovSeries A) (m : M₀.M) :
    (baseChangeIdIso (Λ := Λ) A).hom.app M₀
        (r ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (RingHom.id A)] m) = r • m ∧
      (baseChangeIdIso (Λ := Λ) A).inv.app M₀ m =
        (1 : RealNovikovSeries A) ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (RingHom.id A)]
          m := by
  simp
  rfl
example {C : Type w} [CommRing C] (f : A →+* B) (g : B →+* C)
    (M₀ : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A)
    (c : RealNovikovSeries C) (b : RealNovikovSeries B) (m : M₀.M) :
    (baseChangeCompIso (Λ := Λ) f g).hom.app M₀
        (c ⊗ₜ[RealNovikovSeries B,realNovikovSeriesMap g]
          (b ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f] m)) =
        (realNovikovSeriesMap g b * c) ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (g.comp f)] m ∧
      (baseChangeCompIso (Λ := Λ) f g).inv.app M₀
        (c ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap (g.comp f)] m) =
        c ⊗ₜ[RealNovikovSeries B,realNovikovSeriesMap g]
          (baseChangeUnit (realNovikovSeriesMap f) m) := by
  simp only [baseChangeFunctor_obj, ↓baseChangeCompIso_hom_tmul, Functor.comp_obj,
    ↓baseChangeCompIso_inv_tmul]
  exact ⟨rfl, rfl⟩
example {D : Type u} [CommRing D] (q : A →+* D)
    (P₀ : FiniteProjectiveModule.{u, w} A) (s : RealNovikovSeries D)
    (r : RealNovikovSeries A) (p : P₀.M) :
    letI := realNovikovSeriesAlgebra q
    (constantBaseChangeIso (Λ := Λ) q).hom.app P₀ (s ⊗ₜ[RealNovikovSeries A] (r ⊗ₜ[A] p)) =
      (realNovikovSeriesMap q r * s) ⊗ₜ[D] baseChangeUnit q p :=
  constantBaseChangeIso_hom_tmul q P₀ s r p
example (f : Module.Dual (RealNovikovSeries A) M.M) (x : M.M) :
    (show Module.Dual (RealNovikovSeries A) M.M from M.dual.frobeniusEquiv f) x =
      frobeniusRingHom (Λ := Λ) (f (M.frobeniusEquiv.symm x)) :=
  dual_frobeniusEquiv_apply M f x
example (f : M.M →ₗ[RealNovikovSeries A] N.M) (x : M.M) :
    (show M.M →ₗ[RealNovikovSeries A] N.M from (M.internalHom N).frobeniusEquiv f) x =
      N.frobeniusEquiv (f (M.frobeniusEquiv.symm x)) :=
  internalHom_frobeniusEquiv_apply M N f x
noncomputable example (f : M ⟶ N) : N.dual ⟶ M.dual := f.dual
example (f : M ⟶ N) : f.dual.toLinearMap = f.toLinearMap.dualMap := rfl
example (f : M.M →ₗ[RealNovikovSeries A] N.M) :
    (∀ x, N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x)) ↔
      (M.internalHom N).frobeniusEquiv f = f := commute_frobenius_iff M N f
noncomputable example :
    (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ×
        NovikovIsocrystal.{u, v} (Λ := Λ) A ⥤
      NovikovIsocrystal.{u, v} (Λ := Λ) A :=
  SemilinearModule.internalHomFunctor (realNovikovRingWithAut A)
noncomputable example :
    (SemilinearModule.dualFunctor (realNovikovRingWithAut (Λ := Λ) A) :
      (NovikovIsocrystal.{u, v} (Λ := Λ) A)ᵒᵖ ⥤
        NovikovIsocrystal.{u, max u v} (Λ := Λ) A).Additive :=
  inferInstance
noncomputable example (M₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A) :
    M₀ ≅ M₀.dual.dual :=
  SemilinearModule.doubleDualIso M₀
noncomputable example :
    (NovikovIsocrystal.{u, max u v} (Λ := Λ) A)ᵒᵖ ≌ NovikovIsocrystal.{u, max u v} (Λ := Λ) A :=
  SemilinearModule.dualEquivalence (realNovikovRingWithAut A)
example (M₀ : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) (h : M₀.IsConstant) :
    IsConstant.{u, max u v} M₀.dual := h.dual
example (M₀ : NovikovIsocrystal.{u, u} (Λ := Λ) A) : M₀.dual.IsConstant ↔ M₀.IsConstant :=
  isConstant_dual_iff M₀
example (M₀ : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    (N₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A) (hM : M₀.IsConstant) (hN : N₀.IsConstant) :
    IsConstant.{u, max v w} (M₀.internalHom N₀) := hM.internalHom hN
noncomputable example (q : A →+* B)
    (M₀ : NovikovIsocrystal.{u, max u w} (Λ := Λ) A) (N₀ : NovikovIsocrystal.{u, w} (Λ := Λ) A)
    (s t : RealNovikovSeries B)
    (f : M₀.M →ₗ[RealNovikovSeries A] N₀.M)
    (g : Module.Dual (RealNovikovSeries A) M₀.M) (m : M₀.M) : True := by
  let F := realNovikovRingWithAutHom (Λ := Λ) q
  let _ : (M₀.internalHom N₀).baseChange q ≅ (M₀.baseChange q).internalHom (N₀.baseChange q) :=
    SemilinearModule.baseChangeInternalHomIso F M₀ N₀
  let _ : M₀.dual.baseChange q ≅ (M₀.baseChange q).dual :=
    SemilinearModule.baseChangeDualIso F M₀
  have _ := SemilinearModule.baseChangeInternalHomLinearEquiv_tmul_apply F M₀ N₀ s t f m
  have _ := SemilinearModule.baseChangeDualLinearEquiv_tmul_apply F M₀ s t g m
  have _ := SemilinearModule.baseChangeInternalHomIso_naturality F (𝟙 M₀) (𝟙 N₀)
  have _ := SemilinearModule.baseChangeDualIso_naturality F (𝟙 M₀)
  trivial

variable (P : FiniteProjectiveModule.{u, v} A)

example : NovikovIsocrystal.constant (Λ := Λ) P =
    constantSemilinearModuleOfAlgebra (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl P := rfl

example (Q : FiniteProjectiveModule.{u, w} A) :
    NovikovIsocrystal.constantInternalHomIso (Λ := Λ) P Q =
      constantSemilinearModuleInternalHomIsoOfAlgebra
        (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl P Q := rfl

example (r : RealNovikovSeries A) (p : P.M) :
    (constant (Λ := Λ) P).frobeniusEquiv (r ⊗ₜ[A] p) =
      frobeniusRingHom (Λ := Λ) r ⊗ₜ[A] p := by
  simp
  rfl
example : constantFunctor.{u, v} (Λ := Λ) A =
    constantSemilinearModuleFunctor (realNovikovExtendedRingWithAut (Λ := Λ) A) :=
  constantSemilinearModuleFunctorOfAlgebra_eq _ rfl

end RealNovikovSemilinearSpecialization

noncomputable section IsocrystalCore

open CategoryTheory

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type*} [CommRing A]
variable {M N P : NovikovIsocrystal (Λ := Λ) A}

example : M.toFiniteProjectiveModule.M = M.M := rfl
example : NovikovIsocrystal.mk (Λ := Λ) (A := A) (NovikovIsocrystal.M M) M.frobeniusEquiv =
    M := rfl
example (f : NovikovIsocrystal.Hom M N) :
    Isocrystal.Abstract.SemilinearModule.Hom.mk f.toLinearMap f.commute_frobenius = f := rfl
example (f : M ⟶ N) (x y : M.M) : f (x + y) = f x + f y := map_add f x y
example (f : M ⟶ N) (g : N ⟶ P) (x : M.M) : (f ≫ g) x = g (f x) := by simp
example (f g : M ⟶ N) (x : M.M) :
    (𝟙 M) x = x ∧ (0 : M ⟶ N) x = 0 ∧ (f + g) x = f x + g x ∧
      (f - g) x = f x - g x ∧ (-f) x = -f x := by simp
example (f : M ⟶ N) (x : M.M) : N.frobeniusEquiv (f x) = f (M.frobeniusEquiv x) := by
  simp
example (f g : M ⟶ N) (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h
example (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  simp
example (f g : M ⟶ N) :
    (0 : M ⟶ N).toLinearMap = 0 ∧
      (f + g).toLinearMap = f.toLinearMap + g.toLinearMap ∧
      (-f).toLinearMap = -f.toLinearMap ∧
      (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by
  simp
example (e : M ≅ N) (x : M.M) (y : N.M) :
    NovikovIsocrystal.isoToLinearEquiv e x = e.hom x ∧
      (NovikovIsocrystal.isoToLinearEquiv e).symm y = e.inv y :=
  ⟨Isocrystal.Abstract.SemilinearModule.isoToLinearEquiv_apply e x,
    Isocrystal.Abstract.SemilinearModule.isoToLinearEquiv_symm_apply e y⟩
example (e : M.M ≃ₗ[RealNovikovSeries A] N.M)
    (h : ∀ x, N.frobeniusEquiv (e x) = e (M.frobeniusEquiv x)) (x : M.M) :
    (NovikovIsocrystal.isoOfLinearEquiv e h).hom x = e x := by
  simp
example (e : M ≅ N) :
    NovikovIsocrystal.isoOfLinearEquiv
      (NovikovIsocrystal.isoToLinearEquiv e)
      e.hom.commute = e := by
  simp

end IsocrystalCore

section IsocrystalConstantness

open CategoryTheory LinearAlgebra

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]

example (P : FiniteProjectiveModule.{u, v} A) :
    (NovikovIsocrystal.constant (Λ := Λ) P).IsConstant :=
  NovikovIsocrystal.constant_isConstant P
example {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (hM : M.IsConstant) (e : M ≅ N) : N.IsConstant :=
  hM.of_iso e
example {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (e : M ≅ N) : M.IsConstant ↔ N.IsConstant :=
  NovikovIsocrystal.isConstant_iff_of_iso e
example {M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A} (hM : M.IsConstant) :
    Module.Finite A M.fixedSubmodule ∧ Module.Projective A M.fixedSubmodule :=
  hM.finite_projective_fixedSubmodule
example {M : NovikovIsocrystal.{u, v} (Λ := Λ) A} (x : M.M) :
    x ∈ M.fixedSubmodule ↔ M.frobeniusEquiv x = x := by simp

example (M : NovikovIsocrystal.{u, u} (Λ := Λ) A)
    (L : M.Lattice)
    (hF : ∀ m : L.carrier, ∃ ε : ℝ, 0 < ε ∧
      M.frobeniusEquiv (m : M.M) - (m : M.M) ∈ L.shift ε) :
    M.IsConstant :=
  L.isConstant hF

example (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    {N : Type v} [AddCommGroup N] [Module A N]
    (ψ : M.M →ₗ[RealNovikovSeries A] RealNovikovSeries N)
    (hψ : @Topology.IsClosedEmbedding M.M (RealNovikovSeries N)
      (moduleTopology (RealNovikovSeries A) M.M) inferInstance ψ)
    (hF : ∀ m, frobenius Λ (ψ m) = ψ (M.frobeniusEquiv m)) :
    NovikovIsocrystal.IsConstant.{u, v} M :=
  NovikovIsocrystal.isConstant_of_isClosedEmbedding ψ hψ hF

variable {B : Type u} [CommRing B]

example (f : A →+* B) (hf : Function.Injective f)
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A)
    (hM : NovikovIsocrystal.IsConstant.{u, v} (M.baseChange f)) :
    NovikovIsocrystal.IsConstant.{u, v} M :=
  hM.of_baseChange hf

end IsocrystalConstantness

section ConstantSeriesEquivalence

open LinearAlgebra TensorProduct

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]
variable (P : FiniteProjectiveModule.{u, v} A)

example :
    NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P =
      (letI : Module.FinitePresentation A P.M :=
        Module.finitePresentation_of_projective A P.M
       novikovModuleBaseChangeEquiv (A := A) (M := P.M) (ι := Unit)
        (⊤ : AddSubgroup ℝ)) :=
  rfl

example (r : RealNovikovSeries A) (p : P.M) :
    NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P (r ⊗ₜ[A] p) =
      r • (NovikovSeries.monomial p 0 : RealNovikovSeries P.M) := by
  simp

example (p : P.M) :
    (NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P).symm
        (NovikovSeries.monomial p 0 : RealNovikovSeries P.M) =
      (1 : RealNovikovSeries A) ⊗ₜ[A] p := by
  simp
  rfl

example (x : (NovikovIsocrystal.constant (Λ := Λ) P).M) :
    NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P
        ((NovikovIsocrystal.constant (Λ := Λ) P).frobeniusEquiv x) =
      frobenius Λ
        (NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P x) :=
  NovikovIsocrystal.constantSeriesEquiv_frobeniusEquiv P x

example (x : RealNovikovSeries P.M) :
    (NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P).symm
        (frobenius Λ x) =
      (NovikovIsocrystal.constant (Λ := Λ) P).frobeniusEquiv
        ((NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P).symm x) :=
  NovikovIsocrystal.constantSeriesEquiv_symm_frobenius P x

example (p : P.M) :
    (NovikovIsocrystal.constantFixedSectionsEquiv (Λ := Λ) P p).val =
      (1 : RealNovikovSeries A) ⊗ₜ[A] p := rfl
example (x : (NovikovIsocrystal.constant (Λ := Λ) P).fixedSubmodule) :
    (NovikovIsocrystal.constantFixedSectionsEquiv (Λ := Λ) P).symm x =
      NovikovIsocrystal.constantSeriesEquiv (Λ := Λ) P x.val 0 := by simp

end ConstantSeriesEquivalence

section ConstantFunctorAPI

open CategoryTheory LinearAlgebra TensorProduct

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]
variable (P Q : FiniteProjectiveModule.{u, v} A)

-- No finiteness or projectivity is required of the tensor factor here.
example {M : Type v} [AddCommGroup M] [Module A M] [Module.Flat A M]
    (x : RealNovikovSeries A ⊗[A] M)
    (hx : TensorProduct.map (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x = x) :
    ∃ m : M, x = (1 : RealNovikovSeries A) ⊗ₜ[A] m :=
  NovikovIsocrystal.exists_one_tmul_of_frobenius_eq M x hx

example :
    (NovikovIsocrystal.constantFunctor (Λ := Λ) A).obj P =
      NovikovIsocrystal.constant (Λ := Λ) P :=
  NovikovIsocrystal.constantFunctor_obj P

example (f : P ⟶ Q) :
    ((NovikovIsocrystal.constantFunctor (Λ := Λ) A).map f).toLinearMap =
      f.baseChange (RealNovikovSeries A) := by
  simp
  rfl

example (f : P ⟶ Q)
    (x : ((NovikovIsocrystal.constantFunctor (Λ := Λ) A).obj P).M) :
    (NovikovIsocrystal.constantFunctor (Λ := Λ) A).map f x =
      f.baseChange (RealNovikovSeries A) x := by
  simp
  rfl

example (f : P ⟶ Q) (r : RealNovikovSeries A) (p : P.M) :
    (NovikovIsocrystal.constantFunctor (Λ := Λ) A).map f
        (r ⊗ₜ[A] p) =
      r ⊗ₜ[A] (show P.M →ₗ[A] Q.M from f) p :=
  (NovikovIsocrystal.constantFunctor_map_apply (Λ := Λ) f (r ⊗ₜ[A] p)).trans
    (LinearMap.baseChange_tmul f r p)

example :
    (NovikovIsocrystal.constantFunctor (Λ := Λ) A).Additive :=
  inferInstance

example (f g : P ⟶ Q) :
    (NovikovIsocrystal.constantFunctor (Λ := Λ) A).map (f + g) =
      (NovikovIsocrystal.constantFunctor (Λ := Λ) A).map f +
        (NovikovIsocrystal.constantFunctor (Λ := Λ) A).map g := by
  simp

example :
    (NovikovIsocrystal.constantInternalHomIso (Λ := Λ) P Q).hom.toLinearMap =
      (homBaseChangeEquiv (R := A) (M := P.M) (N := Q.M) (RealNovikovSeries A)).toLinearMap :=
  NovikovIsocrystal.constantInternalHomIso_hom_toLinearMap P Q

example :
    (NovikovIsocrystal.constantInternalHomIso (Λ := Λ) P Q).inv.toLinearMap =
      (homBaseChangeEquiv (R := A) (M := P.M) (N := Q.M) (RealNovikovSeries A)).symm.toLinearMap :=
  NovikovIsocrystal.constantInternalHomIso_inv_toLinearMap P Q

example (r : RealNovikovSeries A) (f : P.M →ₗ[A] Q.M) :
    (NovikovIsocrystal.constantInternalHomIso (Λ := Λ) P Q).hom
        (r ⊗ₜ[A] f) =
      r • f.baseChange (RealNovikovSeries A) :=
  NovikovIsocrystal.constantInternalHomIso_hom_tmul P Q r f

example (r : RealNovikovSeries A) (f : Module.Dual A P.M) :
    (NovikovIsocrystal.constantDualIso (Λ := Λ) P).hom (r ⊗ₜ[A] f) =
      r • Module.Dual.baseChange (RealNovikovSeries A) f :=
  NovikovIsocrystal.constantDualIso_hom_tmul P r f

noncomputable example :
    (NovikovIsocrystal.constantFunctor (Λ := Λ) A).FullyFaithful :=
  NovikovIsocrystal.constantFunctor.fullyFaithful

end ConstantFunctorAPI

example {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {S : Submodule A (RealNovikovSeries M)} {Λ : ℝ} [Fact (Λ > 1)]
    (h : FrobeniusLimitHyp (Λ := Λ) S) : S = submoduleSeries (constantTermSubmodule S) :=
  h.eq_submoduleSeries

section Multivariable
variable {S : Type*} [SetLike S ℝ] {Γ : S}
variable {ι : Type*} [Fintype ι]

section Zero

variable {M : Type*} [Zero M]

example (c : (ι → Γ) → M) (hc : IsNovikovSeries c) : NovikovSeries Γ ι M where
  coeff := c
  isNovikovFinite_support := hc

example : FunLike (NovikovSeries Γ ι M) (ι → Γ) M := inferInstance
example [Subsingleton M] : Subsingleton (NovikovSeries Γ ι M) := inferInstance
example [Finite Γ] [Finite M] : Finite (NovikovSeries Γ ι M) := inferInstance

example (f : NovikovSeries Γ ι M) (d : ι → Γ) : f.coeff d = f d := rfl

example (f : NovikovSeries Γ ι M) : f.support = Function.support f.coeff := rfl

example (f g : NovikovSeries Γ ι M) (h : ∀ d, f.coeff d = g.coeff d) : f = g := by
  ext d
  exact h d

example (f : OneVarNovikovSeries Γ M) (hf : f ≠ 0) : ∃ d, IsLeast f.support d :=
  f.exists_isLeast_support hf

example (f : NovikovSeries Γ ι M) (d : ι → Γ) :
    d ∈ f.support ↔ f d ≠ 0 := by
  simp
example (f : NovikovSeries Γ ι M) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (C : ℝ) :
    {d : f.support | ∑ i, w i * (d.val i : ℝ) ≤ C}.Finite := by
  exact (f.isNovikovFinite_support.northcott w hw).finite_le C

example (f : NovikovSeries Γ ι M) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hne : f.support.Nonempty) :
    ∃ d ∈ f.support, ∀ e ∈ f.support, ∑ i, w i * (d i : ℝ) ≤ ∑ i, w i * (e i : ℝ) := by
  have hf : IsNovikovFinite f.support := f.isNovikovSeries
  exact hf.exists_min_weight w hw hne

example {J : Type*} [Finite J] (x : J → NovikovSeries Γ Unit M)
    (hne : (⋃ j, (x j).support).Nonempty) :
    ∃ d ∈ ⋃ j, (x j).support, ∀ e ∈ ⋃ j, (x j).support, (d () : ℝ) ≤ (e () : ℝ) := by
  have hT : IsNovikovFinite (⋃ j, (x j).support) :=
    IsNovikovFinite.iUnion fun j => (x j).isNovikovSeries
  exact hT.exists_min_unit hne

example (a : M) (d : ι → Γ) :
    NovikovSeries.monomial a d d = a := by
  simp

example (d : ι → Γ) : NovikovSeries.monomial (0 : M) d = 0 := by simp

example {a : M} (ha : a ≠ 0) (d : ι → Γ) :
    (NovikovSeries.monomial a d).support = {d} := by simp [ha]

end Zero

open CategoryTheory in
example : (novikovSeriesFunctor Γ (Fin 2) :
    AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0}).PreservesHomology := inferInstance

example {A B : Type*} [AddMonoid A] [AddMonoid B] (f : A →+ B) (s : NovikovSeries Γ ι B)
    (h : ∀ d, s d ∈ Set.range f) : ∃ t, map f t = s ∧ t.support ⊆ s.support :=
  exists_map_eq_and_support_subset f s h

example {A B : Type*} [AddMonoid A] [AddMonoid B] (g : A →+ B) (hg : Function.Injective g)
    (x : NovikovSeries Γ ι A) : (map g x).support = x.support := support_map_of_injective g hg x

example {M : Type*} [AddMonoid M] (f g : NovikovSeries Γ ι M) (d : ι → Γ) :
    (f + g).coeff d = f d + g d := by simp

example {M : Type*} [AddCommMonoid M] (f : ℕ → NovikovSeries Γ ι M) (d : ι → Γ) :
    (∑ i ∈ Finset.range 3, f i) d = ∑ i ∈ Finset.range 3, f i d := by simp

example {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : NovikovSeries Γ ι M) (d : ι → Γ) :
    NovikovSeries.coefficientLinearMap R d f = f d := by
  simp

example {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) :
    (map (Γ := Γ) (ι := ι) f).range = (map (Γ := Γ) (ι := ι) g).ker :=
  map_exact f g h

variable [AddSubmonoidClass S ℝ]

example {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
    [Module.Projective (NovikovSeries Γ ι A) (NovikovSeries Γ ι M)] : Module.Projective A M :=
  module_projective_of_novikovSeries Γ ι

open scoped Pointwise in
example {A : Type*} [AddCommMonoid A] (f g : NovikovSeries Γ ι A) (α : A →+ A →+ A) :
    (f.convolution g α).support ⊆ f.support + g.support := f.support_convolution_subset g α

noncomputable example {A : Type*} [Semiring A] : Semiring (NovikovSeries Γ ι A) := inferInstance
noncomputable example : CommSemiring (NovikovSeries Γ ι ℕ) := inferInstance
noncomputable example {A : Type*} [Ring A] : Ring (NovikovSeries Γ ι A) := inferInstance

example (n : ℕ) : (n : NovikovSeries Γ ι ℕ) = algebraMap ℕ (NovikovSeries Γ ι ℕ) n := rfl
example (z : ℤ) : (z : NovikovSeries Γ ι ℤ) = algebraMap ℤ (NovikovSeries Γ ι ℤ) z := rfl

example {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    (x : NovikovSeries Γ ι A) (y : NovikovSeries Γ ι M) :
    x • y = x.convolution y (smulAddHom A M) := rfl

example {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    (a : A) (m : M) (d e : ι → Γ) :
    NovikovSeries.monomial a d • NovikovSeries.monomial m e =
      NovikovSeries.monomial (a • m) (d + e) := by simp

example {A : Type*} [NonUnitalNonAssocSemiring A] (a b : A) (d e : ι → Γ) :
    NovikovSeries.monomial a d * NovikovSeries.monomial b e =
      NovikovSeries.monomial (a * b) (d + e) := by simp

example {A : Type*} [CommSemiring A] :
    IsScalarTower A (NovikovSeries Γ ι A) (NovikovSeries Γ ι (NovikovSeries Γ ι A)) :=
  inferInstance

example {A : Type*} [CommSemiring A] :
    SMulCommClass A (NovikovSeries Γ ι A) (NovikovSeries Γ ι (NovikovSeries Γ ι A)) :=
  inferInstance

example (x : NovikovSeries Γ ι ℕ) (y : NovikovSeries Γ ι (NovikovSeries Γ ι ℕ)) (d : ι → Γ) :
    (x • y) d = x * y d := rfl

example (x : NovikovSeries Γ ι ℕ) (y : NovikovSeries Γ ι (NovikovSeries Γ ι ℕ)) :
    x • y = algebraMap _ _ x * y := Algebra.smul_def x y

section Rings
variable {A B : Type*} [CommRing A] [CommRing B]

example (a : A) (d : ι → Γ) :
    (algebraMapNovikov (Γ := Γ) (ι := ι) a : NovikovSeries Γ ι A) d =
      if d = 0 then a else 0 := by
  simp

example (a : A) (d : ι → Γ) :
    algebraMap A (NovikovSeries Γ ι A) a d = if d = 0 then a else 0 := by simp

example : Function.Injective
    (algebraMapNovikov (Γ := Γ) (ι := ι) (A := A)) :=
  algebraMapNovikov_injective

example (q : A →+* B) (hq : Function.Injective q) :
    Function.Injective (mapRingHom (Γ := Γ) (ι := ι) q) :=
  mapRingHom_injective q hq

end Rings

section ModuleProducts

variable {A : Type*} [CommRing A]
variable {N : Type*} [AddCommGroup N] [Module A N]
variable {κ : Type*} [Finite κ]

example (f : NovikovSeries Γ ι (κ → N)) (k : κ) (d : ι → Γ) :
    (novikovPiEquiv (A := A) Γ f k) d = f d k := by
  simp

example {P : κ → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module A (P i)]
    (f : ∀ i, NovikovSeries Γ ι (P i)) (k : κ) (d : ι → Γ) :
    (novikovPiEquiv (A := A) Γ).symm f d k = f k d := by simp

end ModuleProducts

section RingProducts

variable {I : Type*} (K : I → Type*) [∀ i, Semiring (K i)]

example (f : NovikovSeries Γ ι (∀ i, K i)) (i : I) (d : ι → Γ) :
    coeffwiseEvalRingHom K i f d = f d i := by
  simp

example (f : NovikovSeries Γ ι (∀ i, K i)) (i : I) (d : ι → Γ) :
    (coeffwisePiRingHom K f i) d = f d i := by
  simp

example (x : ∀ i, NovikovSeries Γ ι (K i)) :
    x ∈ (coeffwisePiRingHom K).rangeS ↔ IsNovikovFinite (⋃ i, (x i).support) :=
  mem_range_coeffwisePiRingHom_iff K x

example [Finite I] (x : ∀ i, NovikovSeries Γ ι (K i)) (d : ι → Γ) (i : I) :
    (coeffwisePiRingEquiv K).symm x d i = x i d := by simp

example [Finite I] (x : NovikovSeries Γ ι (∀ i, K i)) :
    (coeffwisePiRingEquiv K).symm (coeffwisePiRingEquiv K x) = x := by simp

end RingProducts

end Multivariable

example (Λ : ℝ) [Fact (Λ > 1)] (K : Type*) [Field K] (n : ℕ) (hn : 1 ≤ n)
    (a : Fin n → RealNovikovSeries K) (c : Kˣ) (b : RealNovikovSeries K)
    (hb : contractionOperator Λ K n a c b = b) :
    bSeq Λ K n a c b (n - 1) = b :=
  bSeq_last_eq_contractionOperator Λ K n hn a c b hb

end Novikov
