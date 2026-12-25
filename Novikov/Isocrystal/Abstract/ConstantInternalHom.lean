module

public import Novikov.Isocrystal.Abstract.Constant -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Abstract.Dual -- shake: keep (direct API dependency)
public import Novikov.Miscellany.Projective -- shake: keep (direct API dependency)
public import Novikov.Miscellany.Semilinear -- shake: keep (direct API dependency)

/-!
# Internal Homs of constant semilinear modules

This file identifies the constant semilinear module attached to a Hom module
with the internal Hom of the corresponding constant semilinear modules. The
comparison is induced by the finite-projective Hom/base-change equivalence.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Isocrystal.Abstract

open Novikov.Miscellany

universe u u₀ v

/-- The carrier equivalence identifying a constant internal Hom with the
internal Hom of the corresponding constant semilinear modules. -/
noncomputable def constantSemilinearModuleInternalHomLinearEquiv
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModule E (P.homModule Q)).M ≃ₗ[E.R]
      (SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q)).M := by
  letI : Algebra E.R₀ E.R := E.ι.toAlgebra
  change (E.R ⊗[E.R₀] (P.M →ₗ[E.R₀] Q.M)) ≃ₗ[E.R]
    ((E.R ⊗[E.R₀] P.M) →ₗ[E.R] E.R ⊗[E.R₀] Q.M)
  exact homBaseChangeEquiv E.R

@[simp]
lemma constantSemilinearModuleInternalHomLinearEquiv_tmul
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (f : P.M →ₗ[E.R₀] Q.M) :
    constantSemilinearModuleInternalHomLinearEquiv E P Q
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r • LinearMap.baseChange E.R f) := by
  let : Algebra E.R₀ E.R := E.ι.toAlgebra
  exact homBaseChangeEquiv_tmul E.R r f

private noncomputable def constantSemilinearModuleInternalHomAction
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    ((letI : Algebra E.R₀ E.R := E.ι.toAlgebra
      E.R ⊗[E.R₀] P.M) →ₗ[E.R]
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         E.R ⊗[E.R₀] Q.M)) ≃ₛₗ[E.σ.toRingHom]
      ((letI : Algebra E.R₀ E.R := E.ι.toAlgebra
        E.R ⊗[E.R₀] P.M) →ₗ[E.R]
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         E.R ⊗[E.R₀] Q.M)) := by
  change (SemilinearModule.internalHom (constantSemilinearModule E P)
    (constantSemilinearModule E Q)).M ≃ₛₗ[E.σ.toRingHom]
      (SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q)).M
  exact (SemilinearModule.internalHom (constantSemilinearModule E P)
    (constantSemilinearModule E Q)).semilinearAut

private lemma constantSemilinearModuleInternalHomAction_apply
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (g : (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
      E.R ⊗[E.R₀] P.M) →ₗ[E.R]
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         E.R ⊗[E.R₀] Q.M))
    (x : letI : Algebra E.R₀ E.R := E.ι.toAlgebra
      E.R ⊗[E.R₀] P.M) :
    constantSemilinearModuleInternalHomAction E P Q g x =
      (constantSemilinearModule E Q).semilinearAut
        (g ((constantSemilinearModule E P).semilinearAut.symm x)) :=
  SemilinearModule.internalHom_semilinearAut_apply
    (constantSemilinearModule E P) (constantSemilinearModule E Q) g x

private lemma constantSemilinearModuleInternalHomLinearEquiv_commute_raw
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : letI : Algebra E.R₀ E.R := E.ι.toAlgebra
      E.R ⊗[E.R₀] (P.M →ₗ[E.R₀] Q.M)) :
    constantSemilinearModuleInternalHomAction E P Q
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         homBaseChangeEquiv E.R x) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       homBaseChangeEquiv E.R
        (baseChangeSemilinearSelfEquiv E.ι E.σ E.fixes
          (P.M →ₗ[E.R₀] Q.M) x)) := by
  let : Algebra E.R₀ E.R := E.ι.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r f =>
      rw [homBaseChangeEquiv_tmul,
        baseChangeSemilinearSelfEquiv_tmul,
        homBaseChangeEquiv_tmul]
      apply LinearMap.ext
      intro y
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul s p =>
          rw [constantSemilinearModuleInternalHomAction_apply,
            constantSemilinearModule_semilinearAut_symm_tmul,
            LinearMap.smul_apply, LinearMap.baseChange_tmul]
          change baseChangeSemilinearSelfEquiv E.ι E.σ E.fixes Q.M
              ((r * E.σ.symm s) ⊗ₜ[E.R₀] f p) =
            (E.σ r • LinearMap.baseChange E.R f) (s ⊗ₜ[E.R₀] p)
          rw [baseChangeSemilinearSelfEquiv_tmul,
            LinearMap.smul_apply, LinearMap.baseChange_tmul]
          simp only [map_mul, E.σ.apply_symm_apply,
            TensorProduct.smul_tmul', smul_eq_mul]

private lemma constantSemilinearModuleInternalHomLinearEquiv_commute
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E (P.homModule Q)).M) :
    (SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q)).semilinearAut
      (constantSemilinearModuleInternalHomLinearEquiv E P Q x) =
    constantSemilinearModuleInternalHomLinearEquiv E P Q
      ((constantSemilinearModule E (P.homModule Q)).semilinearAut x) := by
  exact constantSemilinearModuleInternalHomLinearEquiv_commute_raw E P Q x

/-- The canonical isomorphism from the constant semilinear module on a Hom to
the internal Hom of the corresponding constant semilinear modules. -/
noncomputable def constantSemilinearModuleInternalHomIso
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    constantSemilinearModule E (P.homModule Q) ≅
      SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q) :=
  let e := constantSemilinearModuleInternalHomLinearEquiv E P Q
  { hom :=
      { toLinearMap := e.toLinearMap
        commute := by exact constantSemilinearModuleInternalHomLinearEquiv_commute E P Q }
    inv :=
      { toLinearMap := e.symm.toLinearMap
        commute := by
          intro x
          apply e.injective
          change e ((constantSemilinearModule E (P.homModule Q)).semilinearAut
              (e.symm x)) =
            e (e.symm
              ((SemilinearModule.internalHom (constantSemilinearModule E P)
                (constantSemilinearModule E Q)).semilinearAut x))
          rw [e.apply_symm_apply,
            ← constantSemilinearModuleInternalHomLinearEquiv_commute E P Q,
            e.apply_symm_apply] }
    hom_inv_id := by
      apply SemilinearModule.hom_ext
      ext x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply SemilinearModule.hom_ext
      ext x
      exact e.apply_symm_apply x }

@[simp]
lemma constantSemilinearModuleInternalHomIso_hom_toLinearMap
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleInternalHomIso E P Q).hom.toLinearMap =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).toLinearMap :=
  rfl

@[simp]
lemma constantSemilinearModuleInternalHomIso_inv_toLinearMap
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (constantSemilinearModuleInternalHomIso E P Q).inv.toLinearMap =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).symm.toLinearMap :=
  rfl

@[simp]
lemma constantSemilinearModuleInternalHomIso_hom_apply
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (x : (constantSemilinearModule E (P.homModule Q)).M) :
    (constantSemilinearModuleInternalHomIso E P Q).hom x =
      constantSemilinearModuleInternalHomLinearEquiv E P Q x :=
  rfl

@[simp]
lemma constantSemilinearModuleInternalHomIso_inv_apply
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (f : (SemilinearModule.internalHom (constantSemilinearModule E P)
      (constantSemilinearModule E Q)).M) :
    (constantSemilinearModuleInternalHomIso E P Q).inv f =
      (constantSemilinearModuleInternalHomLinearEquiv E P Q).symm f :=
  rfl

/-- The categorical constant internal-Hom comparison computes on pure tensors
through its carrier linear equivalence. -/
lemma constantSemilinearModuleInternalHomIso_hom_tmul
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀)
    (r : E.R) (f : P.M →ₗ[E.R₀] Q.M) :
    (constantSemilinearModuleInternalHomIso E P Q).hom
        (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
         r ⊗ₜ[E.R₀] f) =
      (letI : Algebra E.R₀ E.R := E.ι.toAlgebra
       r • LinearMap.baseChange E.R f) :=
  constantSemilinearModuleInternalHomLinearEquiv_tmul E P Q r f

end Novikov.Isocrystal.Abstract
