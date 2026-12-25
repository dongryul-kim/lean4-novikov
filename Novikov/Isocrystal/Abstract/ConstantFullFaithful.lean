module

public import Novikov.Isocrystal.Abstract.ConstantInternalHom -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.ModuleEqualizer -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (direct API dependency)
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of abstract constant semilinear modules

This file identifies fixed tensors in a constant semilinear module and proves
that the constant functor is fully faithful when the designated base ring is
the full fixed ring. Fixed-ring effectiveness remains an explicit hypothesis,
not part of `ExtendedRingWithAut` and not a typeclass.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Isocrystal.Abstract

open Novikov.LinearAlgebra

universe u u₀ v

private noncomputable def fixedRingLinearMap
    (E : ExtendedRingWithAut.{u, u₀}) :
    letI : Algebra E.R₀ E.R := E.ι.toAlgebra
    E.R →ₗ[E.R₀] E.R := by
  letI : Algebra E.R₀ E.R := E.ι.toAlgebra
  let e : E.R ≃ₐ[E.R₀] E.R := AlgEquiv.ofCommutes E.σ E.fixes.apply
  exact e.toLinearMap

private lemma constantSemilinearModule_fixed_exists
    (E : ExtendedRingWithAut.{u, u₀}) (hE : E.IsFixedRing)
    (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E P).M)
    (hx : (constantSemilinearModule E P).semilinearAut x = x) :
    ∃ p : P.M,
      x = (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
        (1 : E.R) ⊗ₜ[E.R₀] p) := by
  let : Algebra E.R₀ E.R := E.ι.toAlgebra
  let F : E.R →ₗ[E.R₀] E.R := fixedRingLinearMap E
  have hF (r : E.R) : F r = E.σ r := rfl
  have hfix (r : E.R) (hr : F r = r) :
      ∃ a : E.R₀, r = algebraMap E.R₀ E.R a :=
    hE.exists_eq_ι (by simpa only [hF] using hr)
  have hexact : Function.Exact (Algebra.linearMap E.R₀ E.R)
      ((LinearMap.id : E.R →ₗ[E.R₀] E.R) - F) :=
    algebraMap_exact_id_sub F
      (fun a => by
        change E.σ (E.ι a) = E.ι a
        exact E.fixes.apply a)
      hfix
  have hx' : F.rTensor P.M x = x := by
    exact (baseChangeSemilinearSelfEquiv_eq_rTensor E.ι E.σ E.fixes P.M F hF x).symm.trans hx
  exact module_frobenius_equalizer_oneTmul F hexact P.M x hx'

/-- Under an effective fixed-ring hypothesis, the fixed tensors in a constant
semilinear module are exactly the tensors `1 ⊗ p`. -/
theorem constantSemilinearModule_fixed_iff
    (E : ExtendedRingWithAut.{u, u₀}) (hE : E.IsFixedRing)
    (P : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E P).M) :
    (constantSemilinearModule E P).semilinearAut x = x ↔
      ∃ p : P.M,
        x = (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
          (1 : E.R) ⊗ₜ[E.R₀] p) := by
  constructor
  · exact constantSemilinearModule_fixed_exists E hE P x
  · rintro ⟨p, rfl⟩
    rw [constantSemilinearModule_semilinearAut_tmul, map_one]

/-- Under an effective fixed-ring hypothesis, the constant semilinear-module
functor is fully faithful. -/
noncomputable def constantSemilinearModuleFunctor.fullyFaithful
    (E : ExtendedRingWithAut.{u, u₀}) (hE : E.IsFixedRing) :
    (constantSemilinearModuleFunctor E :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful := by
  let Ftor := constantSemilinearModuleFunctor E
  have hι : Function.Injective E.ι := hE.injective_ι
  have hFull : (Ftor :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).Full := by
    constructor
    intro P Q g
    let g' : constantSemilinearModule E P ⟶ constantSemilinearModule E Q := g
    let e := constantSemilinearModuleInternalHomIso E P Q
    let l := constantSemilinearModuleInternalHomLinearEquiv E P Q
    let x := l.symm g'.toLinearMap
    have hg :
        (SemilinearModule.internalHom (constantSemilinearModule E P)
          (constantSemilinearModule E Q)).semilinearAut g'.toLinearMap =
          g'.toLinearMap := by
      apply LinearMap.ext
      intro y
      change (constantSemilinearModule E Q).semilinearAut
          (g' ((constantSemilinearModule E P).semilinearAut.symm y)) = g' y
      rw [SemilinearModule.Hom.commute_apply,
        (constantSemilinearModule E P).semilinearAut.apply_symm_apply]
    have hx : (constantSemilinearModule E (P.homModule Q)).semilinearAut x = x := by
      have hc := SemilinearModule.Hom.commute_apply e.inv g'.toLinearMap
      rw [hg] at hc
      have hproj : e.inv g'.toLinearMap = l.symm g'.toLinearMap := by
        exact constantSemilinearModuleInternalHomIso_inv_apply E P Q g'.toLinearMap
      rw [hproj] at hc
      exact hc
    rcases (constantSemilinearModule_fixed_iff E hE (P.homModule Q) x).mp hx with
      ⟨f, hf⟩
    refine ⟨f, ?_⟩
    apply SemilinearModule.hom_ext
    let : Algebra E.R₀ E.R := E.ι.toAlgebra
    change LinearMap.baseChange E.R f = g'.toLinearMap
    have hlx : (show (constantSemilinearModule E P).M →ₗ[E.R]
        (constantSemilinearModule E Q).M from l x) = g'.toLinearMap := by
      dsimp only [x]
      exact l.apply_symm_apply g'.toLinearMap
    have hlf : (show (constantSemilinearModule E P).M →ₗ[E.R]
        (constantSemilinearModule E Q).M from l ((1 : E.R) ⊗ₜ[E.R₀] f)) =
        LinearMap.baseChange E.R f :=
      (constantSemilinearModuleInternalHomLinearEquiv_tmul E P Q 1 f).trans (one_smul E.R _)
    exact hlf.symm.trans ((congrArg l hf.symm).trans hlx)
  have hFaithful : (Ftor :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).Faithful := by
    constructor
    intro P Q f g hfg
    let : Algebra E.R₀ E.R := E.ι.toAlgebra
    have hlin := congrArg SemilinearModule.Hom.toLinearMap hfg
    change LinearMap.baseChange E.R (show P.M →ₗ[E.R₀] Q.M from f) =
      LinearMap.baseChange E.R (show P.M →ₗ[E.R₀] Q.M from g) at hlin
    exact linearMap_eq_of_baseChange_eq_of_injective hι hlin
  letI : Ftor.Full := hFull
  letI : Ftor.Faithful := hFaithful
  exact Functor.FullyFaithful.ofFullyFaithful Ftor

/-- The fixed-ring criterion works with any algebra structure inducing the augmentation.
Only the proof needs to identify the two scalar actions. -/
noncomputable def constantSemilinearModuleFunctorOfAlgebra.fullyFaithful
    (E : ExtendedRingWithAut.{u, u₀}) [a : Algebra E.R₀ E.R]
    (ha : algebraMap E.R₀ E.R = E.ι) (hE : E.IsFixedRing) :
    (constantSemilinearModuleFunctorOfAlgebra E ha :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful := by
  have he : a = E.ι.toAlgebra := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
  subst a
  exact constantSemilinearModuleFunctor.fullyFaithful E hE

end Novikov.Isocrystal.Abstract
