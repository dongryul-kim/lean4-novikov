module

public import Novikov.Descent.Abstract.Descent.InternalHomFunctor
public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (pullback comparison)
public import Novikov.Descent.Abstract.Descent.InternalHom -- shake: keep (internal Hom)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Projective.HomBaseChange -- shake: keep (Hom comparison)
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of internal Hom and naturality in both arguments
-/

@[expose] public section

open TensorProduct CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

/-- The Hom comparison for two successive base changes agrees with that for the
composite after identifying the source and target by `baseChangeAssoc`. -/
private lemma homBaseChangeEquiv_baseChangeAssoc
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T)
    (M N : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] :
    letI : Algebra R S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra R T := (g.comp f).toAlgebra
    LinearMap.llcomp T (T ⊗[S] (S ⊗[R] M)) _ _ (baseChangeAssoc f g N).toLinearMap ∘ₗ
        (homBaseChangeEquiv (R := S) (M := S ⊗[R] M) (N := S ⊗[R] N) T).toLinearMap ∘ₗ
        LinearMap.baseChange T (homBaseChangeEquiv (R := R) (M := M) (N := N) S).toLinearMap =
      LinearMap.lcomp T (T ⊗[R] N) (baseChangeAssoc f g M).toLinearMap ∘ₗ
        (homBaseChangeEquiv (R := R) (M := M) (N := N) T).toLinearMap ∘ₗ
        (baseChangeAssoc f g (M →ₗ[R] N)).toLinearMap := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  refine baseChange_ext₂ f g (M := M →ₗ[R] N) fun η => ?_
  refine baseChange_ext₂ f g (M := M) fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul, homBaseChangeEquiv_tmul,
    baseChangeAssoc_tmul, one_smul]

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

private lemma pullbackBaseChangeπ₁Assoc_eq_baseChangeAssoc
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    F.pullbackBaseChangeπ₁Assoc M = baseChangeAssoc F.f₁ D.π₁ M := by
  apply LinearEquiv.toLinearMap_injective
  refine baseChange_ext₂ F.f₁ D.π₁ (M := M) fun m => ?_
  simp only [LinearEquiv.coe_toLinearMap, pullbackBaseChangeπ₁Assoc_tmul, baseChangeAssoc_tmul]

private lemma pullbackBaseChangeπ₂Assoc_eq_baseChangeAssoc
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    F.pullbackBaseChangeπ₂Assoc M = baseChangeAssoc F.f₁ D.π₂ M := by
  apply LinearEquiv.toLinearMap_injective
  refine baseChange_ext₂ F.f₁ D.π₂ (M := M) fun m => ?_
  simp only [LinearEquiv.coe_toLinearMap, pullbackBaseChangeπ₂Assoc_tmul, baseChangeAssoc_tmul]

/-- The underlying linear map from the base change of an internal Hom to the
internal Hom of the base-changed descent data. -/
noncomputable def baseChangeInternalHomLinearMap (M N : DescentDatum C) :
    ((DescentDatum.internalHom M N).baseChange F).M →ₗ[D.R₁]
      (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)).M := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  dsimp [DescentDatum.internalHom, DescentDatum.baseChange]
  exact (LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁).toLinearMap

@[simp]
lemma baseChangeInternalHomLinearMap_apply (M N : DescentDatum C)
    (x : ((DescentDatum.internalHom M N).baseChange F).M)
    (y : (M.baseChange F).M) :
    (show (M.baseChange F).M →ₗ[D.R₁] (N.baseChange F).M from
      F.baseChangeInternalHomLinearMap M N x) y =
      ((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁) x) y := by
  rfl

/-- The underlying linear map `baseChangeInternalHomLinearMap` commutes with the
internal-Hom descent isomorphisms. -/
private lemma baseChangeInternalHomLinearMap_commute_φ (M N : DescentDatum C) :
    (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)).φ.toLinearMap ∘ₗ
        (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
         LinearMap.baseChange D.R₂ (F.baseChangeInternalHomLinearMap M N)) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       LinearMap.baseChange D.R₂ (F.baseChangeInternalHomLinearMap M N)) ∘ₗ
        ((DescentDatum.internalHom M N).baseChange F).φ.toLinearMap := by
    let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    let A : DescentDatum D := M.baseChange F
    let B : DescentDatum D := N.baseChange F
    let MN : DescentDatum C := DescentDatum.internalHom M N
    let H1C := letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
      Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁
    let H1D := letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
      Novikov.LinearAlgebra.homBaseChangeEquiv (R := D.R₁) (M := A.M) (N := B.M) D.R₂
    let H2D := letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
      Novikov.LinearAlgebra.homBaseChangeEquiv (R := D.R₁) (M := A.M) (N := B.M) D.R₂
    let Hπ₁C := letI : Algebra C.R₁ D.R₂ := (D.π₁.comp F.f₁).toAlgebra
      Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₂
    let Hπ₂C := letI : Algebra C.R₁ D.R₂ := (D.π₂.comp F.f₁).toAlgebra
      Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₂
    let P_M := pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M M.M M.φ
    let P_N := pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ N.M N.M N.φ
    let P_H := pullbackMap C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂
      (M.M →ₗ[C.R₁] N.M) (M.M →ₗ[C.R₁] N.M) (DescentDatum.internalHom M N).φ
    change (DescentDatum.internalHom A B).φ.toLinearMap ∘ₗ
        (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
         LinearMap.baseChange D.R₂ H1C.toLinearMap) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       LinearMap.baseChange D.R₂ H1C.toLinearMap) ∘ₗ
        (F.baseChangePhi MN).toLinearMap
    apply LinearMap.ext
    intro x
    apply H2D.injective
    apply LinearMap.ext
    intro y
    apply (F.pullbackBaseChangeπ₂Assoc N.M).injective
    simp only [LinearMap.comp_apply]
    have hleftConj := homBaseChangeEquiv_homConj D.π₁ D.π₂ A.M B.M A.φ B.φ
      ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
        LinearMap.baseChange D.R₂ H1C.toLinearMap) x)
    change H2D ((DescentDatum.internalHom A B).φ
        ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) x)) =
      B.φ.toLinearMap ∘ₗ H1D ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) x) ∘ₗ A.φ.symm.toLinearMap at hleftConj
    have hleft_y := LinearMap.congr_fun hleftConj y
    simp only [LinearMap.comp_apply] at hleft_y
    change (F.pullbackBaseChangeπ₂Assoc N.M)
        ((H2D ((DescentDatum.internalHom A B).φ
          ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
            LinearMap.baseChange D.R₂ H1C.toLinearMap) x))) y) =
      (F.pullbackBaseChangeπ₂Assoc N.M)
        ((H2D ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) (F.baseChangePhi MN x))) y)
    rw [hleft_y]
    have hB := LinearMap.congr_fun (F.baseChangePhi_assoc N)
      ((H1D ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) x)) (A.φ.symm y))
    change (F.pullbackBaseChangeπ₂Assoc N.M)
        (B.φ ((H1D ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) x)) (A.φ.symm y))) =
      P_N ((F.pullbackBaseChangeπ₁Assoc N.M)
        ((H1D ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) x)) (A.φ.symm y))) at hB
    change (F.pullbackBaseChangeπ₂Assoc N.M)
        (B.φ ((H1D ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) x)) (A.φ.symm y))) =
      (F.pullbackBaseChangeπ₂Assoc N.M)
        ((H2D ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) (F.baseChangePhi MN x))) y)
    rw [hB]
    have hH1 := LinearMap.congr_fun₂
      (homBaseChangeEquiv_baseChangeAssoc F.f₁ D.π₁ M.M N.M) x (A.φ.symm y)
    simp only [← F.pullbackBaseChangeπ₁Assoc_eq_baseChangeAssoc] at hH1
    change (F.pullbackBaseChangeπ₁Assoc N.M)
        ((H1D ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
          LinearMap.baseChange D.R₂ H1C.toLinearMap) x)) (A.φ.symm y)) =
      (Hπ₁C ((F.pullbackBaseChangeπ₁Assoc (M.M →ₗ[C.R₁] N.M)) x))
        ((F.pullbackBaseChangeπ₁Assoc M.M) (A.φ.symm y)) at hH1
    rw [hH1]
    have hMsymm := LinearMap.congr_fun (F.baseChangePhi_assoc_symm M) y
    change (F.pullbackBaseChangeπ₁Assoc M.M) (A.φ.symm y) =
      P_M.symm ((F.pullbackBaseChangeπ₂Assoc M.M) y) at hMsymm
    rw [hMsymm]
    have hH2 := LinearMap.congr_fun₂
      (homBaseChangeEquiv_baseChangeAssoc F.f₁ D.π₂ M.M N.M) (F.baseChangePhi MN x) y
    simp only [← F.pullbackBaseChangeπ₂Assoc_eq_baseChangeAssoc] at hH2
    change (F.pullbackBaseChangeπ₂Assoc N.M)
      ((H2D ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra;
        LinearMap.baseChange D.R₂ H1C.toLinearMap) (F.baseChangePhi MN x))) y) =
      (Hπ₂C ((F.pullbackBaseChangeπ₂Assoc (M.M →ₗ[C.R₁] N.M)) (F.baseChangePhi MN x)))
        ((F.pullbackBaseChangeπ₂Assoc M.M) y) at hH2
    rw [hH2]
    have hMN := LinearMap.congr_fun (F.baseChangePhi_assoc MN) x
    change (F.pullbackBaseChangeπ₂Assoc (M.M →ₗ[C.R₁] N.M)) (F.baseChangePhi MN x) =
      P_H ((F.pullbackBaseChangeπ₁Assoc (M.M →ₗ[C.R₁] N.M)) x) at hMN
    rw [hMN]
    have hconj := homBaseChangeEquiv_pullbackMap_homConj C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂
      M.M N.M M.φ N.φ ((F.pullbackBaseChangeπ₁Assoc (M.M →ₗ[C.R₁] N.M)) x)
    change Hπ₂C (P_H ((F.pullbackBaseChangeπ₁Assoc (M.M →ₗ[C.R₁] N.M)) x)) =
      P_N.toLinearMap ∘ₗ
        Hπ₁C ((F.pullbackBaseChangeπ₁Assoc (M.M →ₗ[C.R₁] N.M)) x) ∘ₗ
        P_M.symm.toLinearMap at hconj
    rw [hconj]
    rfl

/-- Base change of internal Homs maps to the internal Hom of the base changes. -/
noncomputable def baseChangeInternalHomHom (M N : DescentDatum C) :
    DescentDatum.Hom ((DescentDatum.internalHom M N).baseChange F)
      (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)) where
  toLinearMap := F.baseChangeInternalHomLinearMap M N
  commute_φ := by exact F.baseChangeInternalHomLinearMap_commute_φ M N

/-- Base change of an internal Hom is linearly equivalent to the internal Hom
of the base changes. -/
noncomputable def baseChangeInternalHomLinearEquiv (M N : DescentDatum C) :
    ((DescentDatum.internalHom M N).baseChange F).M ≃ₗ[D.R₁]
      (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)).M := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  dsimp [DescentDatum.internalHom, DescentDatum.baseChange]
  exact (Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁)

/-- The existing base-change map of an internal Hom is the forward map of the
linear equivalence. -/
@[simp]
lemma baseChangeInternalHomLinearEquiv_toLinearMap (M N : DescentDatum C) :
    (F.baseChangeInternalHomLinearEquiv M N).toLinearMap =
      F.baseChangeInternalHomLinearMap M N := by
  rfl

/-- The inverse morphism from the internal Hom of the base changes to the base
change of the internal Hom. -/
noncomputable def baseChangeInternalHomInvHom (M N : DescentDatum C) :
    DescentDatum.Hom (DescentDatum.internalHom (M.baseChange F) (N.baseChange F))
      ((DescentDatum.internalHom M N).baseChange F) where
  toLinearMap := (F.baseChangeInternalHomLinearEquiv M N).symm.toLinearMap
  commute_φ := by
    let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    let A : DescentDatum D := M.baseChange F
    let B : DescentDatum D := N.baseChange F
    let X : DescentDatum D := (DescentDatum.internalHom M N).baseChange F
    let Y : DescentDatum D := DescentDatum.internalHom A B
    let e := F.baseChangeInternalHomLinearEquiv M N
    let e₁ := letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
      LinearEquiv.baseChange D.R₁ D.R₂ X.M Y.M e
    let e₂ := letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
      LinearEquiv.baseChange D.R₁ D.R₂ X.M Y.M e
    have he₁ : baseChangeMap D.π₁ e.symm.toLinearMap = e₁.symm.toLinearMap := by
      let : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
      exact congrArg LinearEquiv.toLinearMap
        (LinearEquiv.baseChange_symm D.R₁ D.R₂ X.M Y.M e)
    have he₂ : baseChangeMap D.π₂ e.symm.toLinearMap = e₂.symm.toLinearMap := by
      let : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
      exact congrArg LinearEquiv.toLinearMap
        (LinearEquiv.baseChange_symm D.R₁ D.R₂ X.M Y.M e)
    change (X.φ.toLinearMap ∘ₗ baseChangeMap D.π₁ e.symm.toLinearMap =
      baseChangeMap D.π₂ e.symm.toLinearMap ∘ₗ Y.φ.toLinearMap)
    rw [he₁, he₂]
    apply Novikov.LinearAlgebra.linearMap_comp_symm_of_comp
    have he₁' : baseChangeMap D.π₁ e.toLinearMap = e₁.toLinearMap := by rfl
    have he₂' : baseChangeMap D.π₂ e.toLinearMap = e₂.toLinearMap := by rfl
    rw [← he₁', ← he₂']
    exact F.baseChangeInternalHomLinearMap_commute_φ M N

/-- Base change of an internal Hom is isomorphic to the internal Hom of the
base changes. -/
noncomputable def baseChangeInternalHomIso (M N : DescentDatum C) :
    (DescentDatum.internalHom M N).baseChange F ≅
      DescentDatum.internalHom (M.baseChange F) (N.baseChange F) :=
  DescentDatum.isoOfLinearEquiv (F.baseChangeInternalHomHom M N)
    (F.baseChangeInternalHomLinearEquiv M N) rfl

end CosimplicialRingHom

namespace DescentDatum

/-- The base-change linear equivalence of internal Homs is natural in both
variables. -/
lemma baseChangeInternalHomLinearEquiv_naturality {C D : CosimplicialRing}
    (F : CosimplicialRingHom C D)
    (M M' N N' : DescentDatum C) (f : M' ⟶ M) (g : N ⟶ N') :
    (F.baseChangeInternalHomLinearEquiv M' N').toLinearMap ∘ₗ
        baseChangeMap F.f₁ (internalHomMap f g).toLinearMap =
      (internalHomMap ((baseChangeFunctor F).map f)
        ((baseChangeFunctor F).map g)).toLinearMap ∘ₗ
        (F.baseChangeInternalHomLinearEquiv M N).toLinearMap := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  apply LinearMap.ext
  intro x
  simp only [CosimplicialRingHom.baseChangeInternalHomLinearEquiv_toLinearMap,
    internalHomMap_toLinearMap, baseChangeFunctor_obj, baseChangeFunctor_map,
    Hom.baseChange_toLinearMap]
  exact Novikov.LinearAlgebra.homBaseChangeEquiv_internalHomMap
    (S := D.R₁) f.toLinearMap g.toLinearMap x

end DescentDatum

end Novikov.Descent.Abstract
