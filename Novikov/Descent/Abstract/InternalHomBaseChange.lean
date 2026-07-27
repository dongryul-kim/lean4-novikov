import Novikov.Descent.Abstract.StructureSheaf

open TensorProduct CategoryTheory

/-!
# Internal-Hom base change in abstract descent

This file proves compatibility of the finite-projective Hom/base-change
equivalence with composition and cosimplicial pullback, packages base change
of an internal Hom as a morphism of descent data, and lifts codomain
isomorphisms to internal-Hom isomorphisms.
-/

namespace Novikov.Descent.Abstract
open Novikov.Miscellany


section HomBaseChangePrecomp

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {M N P : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
  [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]

/-- Compatibility of `homBaseChangeEquiv` with precomposition. -/
lemma homBaseChangeEquiv_precomp (f : M →ₗ[R] N)
    (x : S ⊗[R] (N →ₗ[R] P)) :
    (Novikov.Miscellany.homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : N →ₗ[R] P => g.comp f
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (N →ₗ[R] P) →ₗ[R] (M →ₗ[R] P))) x) =
    (Novikov.Miscellany.homBaseChangeEquiv (R := R) (M := N) (N := P) S x) ∘ₗ
      LinearMap.baseChange S f := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.add_comp]
  | tmul s g =>
      apply LinearMap.ext
      intro y
      simp [LinearMap.baseChange_tmul, LinearMap.baseChange_comp, LinearMap.smul_apply]

/-- Compatibility of `homBaseChangeEquiv` with postcomposition. -/
lemma homBaseChangeEquiv_postcomp (f : N →ₗ[R] P)
    (x : S ⊗[R] (M →ₗ[R] N)) :
    (Novikov.Miscellany.homBaseChangeEquiv (R := R) (M := M) (N := P) S)
      ((LinearMap.baseChange S
        ({ toFun := fun g : M →ₗ[R] N => f.comp g
           map_add' := by intro g h; ext m; simp
           map_smul' := by intro r g; ext m; simp } :
          (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] P))) x) =
    LinearMap.baseChange S f ∘ₗ
      (Novikov.Miscellany.homBaseChangeEquiv (R := R) (M := M) (N := N) S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.comp_add]
  | tmul s g =>
      apply LinearMap.ext
      intro y
      simp [LinearMap.baseChange_tmul, LinearMap.baseChange_comp, LinearMap.smul_apply]

/-- Applying `homBaseChangeEquiv` after `homConj` is conjugation by the two
base-change equivalences. -/
lemma homBaseChangeEquiv_homConj
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f₁ f₂ : R₁ →+* R₂)
    (M N : Type*) [AddCommGroup M] [Module R₁ M]
    [Module.Finite R₁ M] [Module.Projective R₁ M]
    [AddCommGroup N] [Module R₁ N]
    [Module.Finite R₁ N] [Module.Projective R₁ N]
    (φM : baseChange_along f₁ M ≃ₗ[R₂] baseChange_along f₂ M)
    (φN : baseChange_along f₁ N ≃ₗ[R₂] baseChange_along f₂ N)
    (x : baseChange_along f₁ (M →ₗ[R₁] N)) :
    (letI : Algebra R₁ R₂ := f₂.toAlgebra
     Novikov.Miscellany.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂)
        (homConj f₁ f₂ M N φM φN x) =
      φN.toLinearMap ∘ₗ
        ((letI : Algebra R₁ R₂ := f₁.toAlgebra
          Novikov.Miscellany.homBaseChangeEquiv (R := R₁) (M := M) (N := N) R₂) x) ∘ₗ
        φM.symm.toLinearMap := by
  ext y
  simp [homConj, LinearEquiv.arrowCongr_apply]

end HomBaseChangePrecomp

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

/-- Compatibility of `homBaseChangeEquiv` with the `π₁` pullback/base-change
associativity comparison for a cosimplicial-ring homomorphism. -/
lemma homBaseChangeEquiv_pullbackBaseChangeπ₁Assoc
    (M N : Type*) [AddCommGroup M] [Module C.R₁ M]
    [Module.Finite C.R₁ M] [Module.Projective C.R₁ M]
    [AddCommGroup N] [Module C.R₁ N]
    [Module.Finite C.R₁ N] [Module.Projective C.R₁ N]
    (x : baseChange_along D.π₁ (baseChange_along F.f₁ (M →ₗ[C.R₁] N))) :
    letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
    letI : Algebra C.R₁ D.R₂ := (D.π₁.comp F.f₁).toAlgebra
    letI : Module.Finite D.R₁ (baseChange_along F.f₁ M) :=
      Module.Finite.base_change C.R₁ D.R₁ M
    letI : Module.Projective D.R₁ (baseChange_along F.f₁ M) :=
      Novikov.Miscellany.baseChange_projective M
    letI : Module.Finite D.R₁ (baseChange_along F.f₁ N) :=
      Module.Finite.base_change C.R₁ D.R₁ N
    letI : Module.Projective D.R₁ (baseChange_along F.f₁ N) :=
      Novikov.Miscellany.baseChange_projective N
    (F.pullbackBaseChangeπ₁Assoc N).toLinearMap ∘ₗ
        (homBaseChangeEquiv (R := D.R₁) (M := baseChange_along F.f₁ M)
          (N := baseChange_along F.f₁ N) D.R₂)
          ((LinearMap.baseChange D.R₂
            (homBaseChangeEquiv (R := C.R₁) (M := M) (N := N) D.R₁).toLinearMap) x) =
      (homBaseChangeEquiv (R := C.R₁) (M := M) (N := N) D.R₂)
          ((F.pullbackBaseChangeπ₁Assoc (M →ₗ[C.R₁] N)).toLinearMap x) ∘ₗ
        (F.pullbackBaseChangeπ₁Assoc M).toLinearMap := by
  apply LinearMap.ext
  intro y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_apply]
      rw [hx₁, hx₂]
  | tmul a x0 =>
      induction x0 using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ =>
          letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
          rw [TensorProduct.tmul_add]
          simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_apply]
          rw [hx₁, hx₂]
      | tmul b η =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y₁ y₂ hy₁ hy₂ =>
              simp only [map_add]
              rw [hy₁, hy₂]
          | tmul c y0 =>
              induction y0 using TensorProduct.induction_on with
              | zero => simp
              | add y₁ y₂ hy₁ hy₂ =>
                  letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
                  rw [TensorProduct.tmul_add]
                  simp only [map_add]
                  rw [hy₁, hy₂]
              | tmul d m =>
                  simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
                    homBaseChangeEquiv_tmul, LinearMap.baseChange_smul,
                    LinearMap.coe_comp, LinearMap.coe_smul, Function.comp_apply,
                    Pi.smul_apply, map_smul, pullbackBaseChangeπ₁Assoc_tmul]
                  letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
                  have hp := F.pullbackBaseChangeπ₁Assoc_tmul N (b • c) d (η m)
                  exact (congrArg (fun z => a • z) hp).trans (by
                    letI : Algebra C.R₁ D.R₂ := (D.π₁.comp F.f₁).toAlgebra
                    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
                    congr 1
                    simp [Algebra.smul_def]
                    ring_nf)

/-- Compatibility of `homBaseChangeEquiv` with the `π₂` pullback/base-change
associativity comparison for a cosimplicial-ring homomorphism. -/
lemma homBaseChangeEquiv_pullbackBaseChangeπ₂Assoc
    (M N : Type*) [AddCommGroup M] [Module C.R₁ M]
    [Module.Finite C.R₁ M] [Module.Projective C.R₁ M]
    [AddCommGroup N] [Module C.R₁ N]
    [Module.Finite C.R₁ N] [Module.Projective C.R₁ N]
    (x : baseChange_along D.π₂ (baseChange_along F.f₁ (M →ₗ[C.R₁] N))) :
    letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
    letI : Algebra C.R₁ D.R₂ := (D.π₂.comp F.f₁).toAlgebra
    letI : Module.Finite D.R₁ (baseChange_along F.f₁ M) :=
      Module.Finite.base_change C.R₁ D.R₁ M
    letI : Module.Projective D.R₁ (baseChange_along F.f₁ M) :=
      Novikov.Miscellany.baseChange_projective M
    letI : Module.Finite D.R₁ (baseChange_along F.f₁ N) :=
      Module.Finite.base_change C.R₁ D.R₁ N
    letI : Module.Projective D.R₁ (baseChange_along F.f₁ N) :=
      Novikov.Miscellany.baseChange_projective N
    (F.pullbackBaseChangeπ₂Assoc N).toLinearMap ∘ₗ
        (homBaseChangeEquiv (R := D.R₁) (M := baseChange_along F.f₁ M)
          (N := baseChange_along F.f₁ N) D.R₂)
          ((LinearMap.baseChange D.R₂
            (homBaseChangeEquiv (R := C.R₁) (M := M) (N := N) D.R₁).toLinearMap) x) =
      (homBaseChangeEquiv (R := C.R₁) (M := M) (N := N) D.R₂)
          ((F.pullbackBaseChangeπ₂Assoc (M →ₗ[C.R₁] N)).toLinearMap x) ∘ₗ
        (F.pullbackBaseChangeπ₂Assoc M).toLinearMap := by
  apply LinearMap.ext
  intro y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_apply]
      rw [hx₁, hx₂]
  | tmul a x0 =>
      induction x0 using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ =>
          letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
          rw [TensorProduct.tmul_add]
          simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_apply]
          rw [hx₁, hx₂]
      | tmul b η =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y₁ y₂ hy₁ hy₂ =>
              simp only [map_add]
              rw [hy₁, hy₂]
          | tmul c y0 =>
              induction y0 using TensorProduct.induction_on with
              | zero => simp
              | add y₁ y₂ hy₁ hy₂ =>
                  letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                  rw [TensorProduct.tmul_add]
                  simp only [map_add]
                  rw [hy₁, hy₂]
              | tmul d m =>
                  simp only [LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
                    homBaseChangeEquiv_tmul, LinearMap.baseChange_smul,
                    LinearMap.coe_comp, LinearMap.coe_smul, Function.comp_apply,
                    Pi.smul_apply, map_smul, pullbackBaseChangeπ₂Assoc_tmul]
                  letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                  have hp := F.pullbackBaseChangeπ₂Assoc_tmul N (b • c) d (η m)
                  exact (congrArg (fun z => a • z) hp).trans (by
                    letI : Algebra C.R₁ D.R₂ := (D.π₂.comp F.f₁).toAlgebra
                    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
                    congr 1
                    simp [Algebra.smul_def]
                    ring_nf)

/-- The underlying linear map from the base change of an internal Hom to the
internal Hom of the base-changed descent data. -/
noncomputable def baseChangeInternalHomLinearMap (M N : DescentDatum C) :
    ((DescentDatum.internalHom M N).baseChange F).M →ₗ[D.R₁]
      (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)).M := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  dsimp [DescentDatum.internalHom, DescentDatum.baseChange]
  exact (Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁).toLinearMap

@[simp]
lemma baseChangeInternalHomLinearMap_apply (M N : DescentDatum C)
    (x : ((DescentDatum.internalHom M N).baseChange F).M)
    (y : (M.baseChange F).M) :
    (show (M.baseChange F).M →ₗ[D.R₁] (N.baseChange F).M from
      F.baseChangeInternalHomLinearMap M N x) y =
      ((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁) x) y := by
  rfl

/-- The underlying linear map `baseChangeInternalHomLinearMap` commutes with the
internal-Hom descent isomorphisms. -/
lemma baseChangeInternalHomLinearMap_commute_φ (M N : DescentDatum C) :
    (DescentDatum.internalHom (M.baseChange F) (N.baseChange F)).φ.toLinearMap ∘ₗ
        (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
         LinearMap.baseChange D.R₂ (F.baseChangeInternalHomLinearMap M N)) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       LinearMap.baseChange D.R₂ (F.baseChangeInternalHomLinearMap M N)) ∘ₗ
        ((DescentDatum.internalHom M N).baseChange F).φ.toLinearMap := by
    letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    let A : DescentDatum D := M.baseChange F
    let B : DescentDatum D := N.baseChange F
    let MN : DescentDatum C := DescentDatum.internalHom M N
    let H1C := letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₁
    let H1D := letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := D.R₁) (M := A.M) (N := B.M) D.R₂
    let H2D := letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := D.R₁) (M := A.M) (N := B.M) D.R₂
    let Hπ₁C := letI : Algebra C.R₁ D.R₂ := (D.π₁.comp F.f₁).toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₂
    let Hπ₂C := letI : Algebra C.R₁ D.R₂ := (D.π₂.comp F.f₁).toAlgebra
      Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := N.M) D.R₂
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
    have hH1 := LinearMap.congr_fun
      (F.homBaseChangeEquiv_pullbackBaseChangeπ₁Assoc M.M N.M x) (A.φ.symm y)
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
    have hH2 := LinearMap.congr_fun
      (F.homBaseChangeEquiv_pullbackBaseChangeπ₂Assoc M.M N.M (F.baseChangePhi MN x)) y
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
    have hconj := conj_lemma C.π₁ C.π₂ F.f₂ F.comm_π₁ F.comm_π₂ M.M N.M M.φ N.φ
      ((F.pullbackBaseChangeπ₁Assoc (M.M →ₗ[C.R₁] N.M)) x)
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
  commute_φ := F.baseChangeInternalHomLinearMap_commute_φ M N

end CosimplicialRingHom

namespace DescentDatum

/-- Postcomposition by a morphism of descent data induces a morphism on internal Homs. -/
noncomputable def internalHomCongrRightHom {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ≅ D) :
    DescentDatum.internalHom A B ⟶ DescentDatum.internalHom A D := by
  let postcomp : (A.M →ₗ[C.R₁] B.M) →ₗ[C.R₁] (A.M →ₗ[C.R₁] D.M) :=
    { toFun := fun g => i.hom.toLinearMap.comp g
      map_add' := by intro g h; ext x; simp
      map_smul' := by intro r g; ext x; simp }
  refine { toLinearMap := postcomp, commute_φ := ?_ }
  let H1B := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := B.M) C.R₂
  let H2B := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := B.M) C.R₂
  let H1D := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := D.M) C.R₂
  let H2D := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M) (N := D.M) C.R₂
  let bc1i := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    LinearMap.baseChange C.R₂ i.hom.toLinearMap
  let bc2i := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    LinearMap.baseChange C.R₂ i.hom.toLinearMap
  apply LinearMap.ext
  intro x
  apply H2D.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hpost1 : H1D ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        LinearMap.baseChange C.R₂ postcomp) x) = bc1i ∘ₗ H1B x := by
    letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    exact homBaseChangeEquiv_postcomp (S := C.R₂) i.hom.toLinearMap x
  have hpost2 (y : π₂s C (A.M →ₗ[C.R₁] B.M)) :
      H2D ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        LinearMap.baseChange C.R₂ postcomp) y) = bc2i ∘ₗ H2B y := by
    letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    exact homBaseChangeEquiv_postcomp (S := C.R₂) i.hom.toLinearMap y
  dsimp [DescentDatum.internalHom]
  have hleft := homBaseChangeEquiv_homConj C.π₁ C.π₂ A.M D.M A.φ D.φ
    ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x)
  change H2D ((homConj C.π₁ C.π₂ A.M D.M A.φ D.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x)) =
    D.φ.toLinearMap ∘ₗ
      H1D ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x) ∘ₗ
      A.φ.symm.toLinearMap at hleft
  change H2D ((homConj C.π₁ C.π₂ A.M D.M A.φ D.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ postcomp) x)) =
    H2D ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; LinearMap.baseChange C.R₂ postcomp)
      ((homConj C.π₁ C.π₂ A.M B.M A.φ B.φ) x))
  rw [hleft, hpost1]
  have hright0 := hpost2 ((homConj C.π₁ C.π₂ A.M B.M A.φ B.φ) x)
  rw [hright0]
  have hright := homBaseChangeEquiv_homConj C.π₁ C.π₂ A.M B.M A.φ B.φ x
  change H2B ((homConj C.π₁ C.π₂ A.M B.M A.φ B.φ) x) =
    B.φ.toLinearMap ∘ₗ H1B x ∘ₗ A.φ.symm.toLinearMap at hright
  rw [hright]
  ext y
  simp only [LinearMap.comp_apply]
  have hcomm := LinearMap.congr_fun i.hom.commute_φ ((H1B x) (A.φ.symm y))
  simp only [LinearMap.comp_apply] at hcomm
  exact hcomm

/-- An isomorphism in the codomain induces an isomorphism on internal Homs. -/
noncomputable def internalHomCongrRight {C : CosimplicialRing}
    (A B D : DescentDatum C) (i : B ≅ D) :
    DescentDatum.internalHom A B ≅ DescentDatum.internalHom A D where
  hom := internalHomCongrRightHom A B D i
  inv := internalHomCongrRightHom A D B i.symm
  hom_inv_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    change A.M →ₗ[C.R₁] B.M at f
    apply LinearMap.ext
    intro x
    change i.inv.toLinearMap (i.hom.toLinearMap (f x)) = f x
    have hlin : i.inv.toLinearMap ∘ₗ i.hom.toLinearMap = LinearMap.id :=
      congrArg DescentDatum.Hom.toLinearMap i.hom_inv_id
    exact LinearMap.congr_fun hlin (f x)
  inv_hom_id := by
    apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro f
    change A.M →ₗ[C.R₁] D.M at f
    apply LinearMap.ext
    intro x
    change i.hom.toLinearMap (i.inv.toLinearMap (f x)) = f x
    have hlin : i.hom.toLinearMap ∘ₗ i.inv.toLinearMap = LinearMap.id :=
      congrArg DescentDatum.Hom.toLinearMap i.inv_hom_id
    exact LinearMap.congr_fun hlin (f x)

end DescentDatum

end Novikov.Descent.Abstract
