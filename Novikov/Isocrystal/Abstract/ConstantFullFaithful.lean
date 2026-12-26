module

public import Novikov.Isocrystal.Abstract.Constant -- shake: keep (constant functor)
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (isomorphism constructor)
public import Novikov.Isocrystal.Abstract.Dual -- shake: keep (internal Hom)
public import Novikov.LinearAlgebra.BaseChange.Hom
public import Novikov.LinearAlgebra.BaseChange.Flat
public import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (bundled Hom)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (action on coefficients)
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.LinearAlgebra.TensorProduct.Defs

/-!
# Full faithfulness of abstract constant semilinear modules

When the designated base ring is the full fixed ring, `constantSemilinearModuleFixedSectionsEquiv`
recovers the coefficient module from its constant extension. Applied to the module of linear maps,
this gives `constantSemilinearModuleHomEquiv` and hence full faithfulness. The fixed-ring
hypothesis is explicit, not part of `ExtendedRingWithAut` or a typeclass.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov.Isocrystal.Abstract

open Novikov.LinearAlgebra

universe u u₀ v w

/-! ## Internal Hom of constant modules -/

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
      have hfixed : T (LinearMap.baseChange E.R f) = LinearMap.baseChange E.R f :=
        (SemilinearModule.internalHom_semilinearAut_eq_self_iff U V _).mpr
          (baseChangeSemilinearSelfEquiv_baseChangeMap E.ι E.σ E.fixes f)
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

/-! ## Fixed tensors and full faithfulness -/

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

/-- For any scalar action inducing `E.ι`, the unit `p ↦ 1 ⊗ p` identifies the coefficient
module with the fixed sections of its constant extension. -/
noncomputable def constantSemilinearModuleFixedSectionsEquivOfAlgebra
    (E : ExtendedRingWithAut.{u, u₀}) [a : Algebra E.R₀ E.R]
    (ha : algebraMap E.R₀ E.R = E.ι) (hE : E.IsFixedRing)
    (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    P.M ≃ₗ[E.R₀] (constantSemilinearModuleOfAlgebra E ha P).fixedSectionsSubmodule E := by
  let f : P.M →ₗ[E.R₀] (constantSemilinearModuleOfAlgebra E ha P).fixedSectionsSubmodule E :=
    { toFun p := ⟨(1 : E.R) ⊗ₜ[E.R₀] p, by
        change E.σ 1 ⊗ₜ[E.R₀] p = (1 : E.R) ⊗ₜ[E.R₀] p
        rw [map_one]⟩
      map_add' p q := Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' r p := by
        apply Subtype.ext
        change (1 : E.R) ⊗ₜ[E.R₀] (r • p) = E.ι r • ((1 : E.R) ⊗ₜ[E.R₀] p)
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, ha, TensorProduct.smul_tmul']
        rfl }
  refine LinearEquiv.ofBijective f ?_
  have he : a = E.ι.toAlgebra := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
  subst a
  let := E.ι.toAlgebra
  constructor
  · intro p q h
    exact one_tmul_injective_of_injective (R := E.R₀) (S := E.R) hE.injective_ι
      (congrArg Subtype.val h)
  · intro x
    obtain ⟨p, hp⟩ := (constantSemilinearModule_fixed_iff E hE P x.val).mp x.property
    exact ⟨p, Subtype.ext hp.symm⟩

section FixedRing

variable (E : ExtendedRingWithAut.{u, u₀}) (hE : E.IsFixedRing)

/-- Recover the coefficient module as the fixed sections of its constant extension. -/
noncomputable def constantSemilinearModuleFixedSectionsEquiv
    (P : FiniteProjectiveModule.{u₀, v} E.R₀) :
    P.M ≃ₗ[E.R₀] (constantSemilinearModule E P).fixedSectionsSubmodule E :=
  letI := E.ι.toAlgebra
  constantSemilinearModuleFixedSectionsEquivOfAlgebra E rfl hE P

@[simp]
lemma coe_constantSemilinearModuleFixedSectionsEquiv_apply
    (P : FiniteProjectiveModule.{u₀, v} E.R₀) (p : P.M) :
    (constantSemilinearModuleFixedSectionsEquiv E hE P p).val =
      (letI := E.ι.toAlgebra; (1 : E.R) ⊗ₜ[E.R₀] p) := rfl

/-- Recover morphisms by taking fixed sections of the internal Hom comparison. -/
noncomputable def constantSemilinearModuleHomEquiv (P Q : FiniteProjectiveModule.{u₀, v} E.R₀) :
    (P ⟶ Q) ≃+ (constantSemilinearModule E P ⟶ constantSemilinearModule E Q) :=
  (constantSemilinearModuleFixedSectionsEquiv E hE (P.homModule Q)).toAddEquiv.trans
    ((SemilinearModule.fixedSectionsCongr (constantSemilinearModuleInternalHomIso E P Q)).trans
      (SemilinearModule.homAddEquivFixedSections _ _).symm)

@[simp]
lemma constantSemilinearModuleHomEquiv_apply {P Q : FiniteProjectiveModule.{u₀, v} E.R₀}
    (f : P ⟶ Q) :
    constantSemilinearModuleHomEquiv E hE P Q f = (constantSemilinearModuleFunctor E).map f := by
  let := E.ι.toAlgebra
  apply SemilinearModule.hom_ext
  exact (constantSemilinearModuleInternalHomIso_hom_tmul E P Q 1 f).trans (one_smul _ _)

/-- Under the fixed-ring hypothesis, the constant semilinear-module functor is fully faithful. -/
noncomputable def constantSemilinearModuleFunctor.fullyFaithful :
    (constantSemilinearModuleFunctor E :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful where
  preimage {P Q} := (constantSemilinearModuleHomEquiv E hE P Q).symm
  map_preimage {P Q} f := by
    rw [← constantSemilinearModuleHomEquiv_apply E hE]
    exact (constantSemilinearModuleHomEquiv E hE P Q).apply_symm_apply f
  preimage_map {P Q} f := by
    rw [← constantSemilinearModuleHomEquiv_apply E hE]
    exact (constantSemilinearModuleHomEquiv E hE P Q).symm_apply_apply f

end FixedRing

/-- The fixed-ring criterion works with any algebra structure inducing the augmentation.
Only the proof needs to identify the two scalar actions. -/
noncomputable def constantSemilinearModuleFunctorOfAlgebra.fullyFaithful
    (E : ExtendedRingWithAut.{u, u₀}) [a : Algebra E.R₀ E.R]
    (ha : algebraMap E.R₀ E.R = E.ι) (hE : E.IsFixedRing) :
    (constantSemilinearModuleFunctorOfAlgebra E ha :
      FiniteProjectiveModule.{u₀, v} E.R₀ ⥤
        SemilinearModule.{u, max u v} E.toRingWithAut).FullyFaithful := by
  rw [constantSemilinearModuleFunctorOfAlgebra_eq]
  exact constantSemilinearModuleFunctor.fullyFaithful E hE

end Novikov.Isocrystal.Abstract
