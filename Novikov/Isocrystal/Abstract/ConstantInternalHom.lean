module

public import Novikov.Isocrystal.Abstract.Constant -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Abstract.Dual -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.Hom
public import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (bundled Hom)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (action on coefficients)
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (isomorphism constructor)

/-!
# Internal Homs of constant semilinear modules

This file identifies the constant semilinear module attached to a Hom module
with the internal Hom of the corresponding constant semilinear modules. The
comparison is induced by the finite-projective Hom/base-change equivalence.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Isocrystal.Abstract

open Novikov.LinearAlgebra

universe u u₀ v w

/-- The internal Hom comparison for any chosen scalar action inducing the augmentation.
On `r ⊗ f` it is `r • f.baseChange E.R`, even for modules in different universes. -/
noncomputable def constantSemilinearModuleInternalHomIsoOfAlgebra
    (E : ExtendedRingWithAut.{u, u₀}) [a : Algebra E.R₀ E.R]
    (ha : algebraMap E.R₀ E.R = E.ι)
    (P : FiniteProjectiveModule.{u₀, v} E.R₀) (Q : FiniteProjectiveModule.{u₀, w} E.R₀) :
    constantSemilinearModuleOfAlgebra E ha (P.homModule Q) ≅
      SemilinearModule.internalHom (constantSemilinearModuleOfAlgebra E ha P)
        (constantSemilinearModuleOfAlgebra E ha Q) := by
  refine SemilinearModule.isoOfLinearEquiv
    (homBaseChangeEquiv (R := E.R₀) (M := P.M) (N := Q.M) E.R) ?_
  have he : a = E.ι.toAlgebra := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
  subst a
  let : Algebra E.R₀ E.R := E.ι.toAlgebra
  let U := constantSemilinearModule E P
  let V := constantSemilinearModule E Q
  let L := (E.R ⊗[E.R₀] P.M) →ₗ[E.R] E.R ⊗[E.R₀] Q.M
  let T : L ≃ₛₗ[E.σ.toRingHom] L := (SemilinearModule.internalHom U V).semilinearAut
  let e := homBaseChangeEquiv (R := E.R₀) (M := P.M) (N := Q.M) E.R
  change ∀ x : E.R ⊗[E.R₀] (P.M →ₗ[E.R₀] Q.M),
    T (e x) = e (baseChangeSemilinearSelfEquiv E.ι E.σ E.fixes _ x)
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r f =>
      have hfixed : T (LinearMap.baseChange E.R f) = LinearMap.baseChange E.R f := by
        apply LinearMap.ext
        intro y
        change V.semilinearAut (baseChangeMap E.ι f (U.semilinearAut.symm y)) =
          baseChangeMap E.ι f y
        exact (baseChangeSemilinearSelfEquiv_baseChangeMap E.ι E.σ E.fixes f
          (U.semilinearAut.symm y)).trans
            (congrArg (baseChangeMap E.ι f) (U.semilinearAut.apply_symm_apply y))
      rw [baseChangeSemilinearSelfEquiv_tmul]
      change T (r • LinearMap.baseChange E.R f) = E.σ r • LinearMap.baseChange E.R f
      rw [map_smulₛₗ, hfixed]
      rfl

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

/-- The canonical isomorphism from the constant semilinear module on a Hom to
the internal Hom of the corresponding constant semilinear modules. -/
noncomputable def constantSemilinearModuleInternalHomIso
    (E : ExtendedRingWithAut.{u, u₀})
    (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    constantSemilinearModule E (P.homModule Q) ≅
      SemilinearModule.internalHom (constantSemilinearModule E P)
        (constantSemilinearModule E Q) :=
  letI : Algebra E.R₀ E.R := E.ι.toAlgebra
  constantSemilinearModuleInternalHomIsoOfAlgebra E rfl P Q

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
