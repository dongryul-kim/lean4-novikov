import Novikov.Descent.Abstract.InternalHomBaseChange

open TensorProduct CategoryTheory

/-!
# Duals and base change in abstract descent

This file defines dual descent data and dual morphisms, compares duals with
constant descent and cosimplicial base change, and records the corresponding
pointwise and naturality formulas.
-/

namespace Novikov.Descent.Abstract
open Novikov.Miscellany

namespace DescentDatum

/-- The dual descent datum, defined as the internal Hom into the structure sheaf. -/
noncomputable def dual {C : CosimplicialRing} (M : DescentDatum C) : DescentDatum C :=
  DescentDatum.internalHom M (structureSheaf C)

@[simp]
lemma dual_M {C : CosimplicialRing} (M : DescentDatum C) :
    M.dual.M = (M.M →ₗ[C.R₁] C.R₁) := rfl

/-- Applying the Hom/base-change equivalence to the descent isomorphism on the
dual datum unwraps it as conjugation by the descent isomorphism of `M` and the
structure sheaf.  This is a lightweight rewrite lemma for later duality
compatibility proofs. -/
lemma dual_φ_homBaseChangeEquiv {C : CosimplicialRing} (M : DescentDatum C)
    (x : π₁s C M.dual.M) :
    (let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      H2 (M.dual.φ x)) =
    (let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)) := by
  let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  change H2 (M.dual.φ x) = (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)
  dsimp [DescentDatum.dual, DescentDatum.internalHom]
  change H2 ((H1.trans ((M.φ.arrowCongr (structureSheaf C).φ).trans H2.symm)) x) = _
  exact H2.apply_symm_apply _

end DescentDatum

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

/-- The underlying linear equivalence comparing base change of a dual descent
module with the dual of the base-changed descent module.  This is the
Hom/base-change equivalence followed by the self-base-change identification of
the codomain ring. -/
noncomputable def baseChangeDualLinearEquiv (M : DescentDatum C) :
    (M.dual.baseChange F).M ≃ₗ[D.R₁] (M.baseChange F).dual.M := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact (Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := C.R₁) D.R₁).trans
    (LinearEquiv.congrRight (baseChangeSelfEquiv F.f₁))

lemma baseChangeDualLinearEquiv_apply (M : DescentDatum C)
    (x : (M.dual.baseChange F).M) (y : (M.baseChange F).M) :
    (let h : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := baseChangeDualLinearEquiv F M x;
      h y) =
      (baseChangeSelfEquiv F.f₁)
        (((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra;
          Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M)
            (N := C.R₁) D.R₁) x) y) := rfl

/-- Compatibility of the base-change/dual comparison with double-dual evaluation:
base-changing the inverse of `Module.evalEquiv` and then pairing with a
base-changed functional agrees with first viewing the double-dual element via
`baseChangeDualLinearEquiv`. -/
lemma baseChangeDualLinearEquiv_doubleDual_symm_apply (M : DescentDatum C)
    (z : (M.dual.dual.baseChange F).M) (x : (M.dual.baseChange F).M) :
    (let β : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M x
     β ((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       LinearMap.baseChange D.R₁ (Module.evalEquiv C.R₁ M.M).symm.toLinearMap) z)) =
    (let γ : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual z
     γ x) := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let bcEval : (M.dual.dual.baseChange F).M →ₗ[D.R₁] (M.baseChange F).M :=
    LinearMap.baseChange D.R₁ (Module.evalEquiv C.R₁ M.M).symm.toLinearMap
  change (show (M.baseChange F).M →ₗ[D.R₁] D.R₁ from F.baseChangeDualLinearEquiv M x)
      (bcEval z) =
    (show (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ from F.baseChangeDualLinearEquiv M.dual z) x
  induction z using TensorProduct.induction_on generalizing x with
  | zero =>
      let L : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M x
      let γ0 : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual 0
      change L (bcEval 0) = γ0 x
      calc
        L (bcEval 0) = L 0 := by rw [map_zero bcEval]
        _ = 0 := map_zero L
        _ = γ0 x := by
          have hγ0 : γ0 = 0 := by
            exact map_zero (F.baseChangeDualLinearEquiv M.dual)
          rw [hγ0]
          rfl
  | add z₁ z₂ hz₁ hz₂ =>
      let L : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M x
      let γsum : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual (z₁ + z₂)
      let γ₁ : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual z₁
      let γ₂ : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual z₂
      change L (bcEval (z₁ + z₂)) = γsum x
      calc
        L (bcEval (z₁ + z₂)) = L (bcEval z₁ + bcEval z₂) := by
          exact congrArg L (map_add bcEval z₁ z₂)
        _ = L (bcEval z₁) + L (bcEval z₂) := map_add L _ _
        _ = γ₁ x + γ₂ x := by
          rw [show L (bcEval z₁) = γ₁ x by simpa [L, γ₁, bcEval] using hz₁ x]
          rw [show L (bcEval z₂) = γ₂ x by simpa [L, γ₂, bcEval] using hz₂ x]
        _ = (γ₁ + γ₂) x := rfl
        _ = γsum x := by
          have hγ : γsum = γ₁ + γ₂ := by
            have h := map_add (F.baseChangeDualLinearEquiv M.dual) z₁ z₂
            change γsum = γ₁ + γ₂ at h
            exact h
          exact (LinearMap.congr_fun hγ x).symm
  | tmul a z0 =>
      induction x using TensorProduct.induction_on with
      | zero =>
          let L0 : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M 0
          let γ : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual (a ⊗ₜ[C.R₁] z0)
          change L0 (bcEval (a ⊗ₜ[C.R₁] z0)) = γ 0
          calc
            L0 (bcEval (a ⊗ₜ[C.R₁] z0)) = 0 := by
              have hL0 : L0 = 0 := by
                exact map_zero (F.baseChangeDualLinearEquiv M)
              rw [hL0]
              rfl
            _ = γ 0 := (map_zero γ).symm
      | add x₁ x₂ hx₁ hx₂ =>
          let Lsum : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M (x₁ + x₂)
          let L₁ : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M x₁
          let L₂ : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M x₂
          let γ : (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M.dual (a ⊗ₜ[C.R₁] z0)
          change Lsum (bcEval (a ⊗ₜ[C.R₁] z0)) = γ (x₁ + x₂)
          calc
            Lsum (bcEval (a ⊗ₜ[C.R₁] z0)) = (L₁ + L₂) (bcEval (a ⊗ₜ[C.R₁] z0)) := by
              have hL : Lsum = L₁ + L₂ := by
                have h := map_add (F.baseChangeDualLinearEquiv M) x₁ x₂
                change Lsum = L₁ + L₂ at h
                exact h
              exact LinearMap.congr_fun hL _
            _ = L₁ (bcEval (a ⊗ₜ[C.R₁] z0)) + L₂ (bcEval (a ⊗ₜ[C.R₁] z0)) := rfl
            _ = γ x₁ + γ x₂ := by
              rw [show L₁ (bcEval (a ⊗ₜ[C.R₁] z0)) = γ x₁ by simpa [L₁, γ, bcEval] using hx₁]
              rw [show L₂ (bcEval (a ⊗ₜ[C.R₁] z0)) = γ x₂ by simpa [L₂, γ, bcEval] using hx₂]
            _ = γ (x₁ + x₂) := (map_add γ x₁ x₂).symm
      | tmul b x0 =>
          change (show (M.baseChange F).M →ₗ[D.R₁] D.R₁ from
              F.baseChangeDualLinearEquiv M (b ⊗ₜ[C.R₁] x0))
              (bcEval (a ⊗ₜ[C.R₁] z0)) =
            (show (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ from
              F.baseChangeDualLinearEquiv M.dual (a ⊗ₜ[C.R₁] z0)) (b ⊗ₜ[C.R₁] x0)
          dsimp [bcEval]
          have hbc :
              (LinearMap.baseChange D.R₁ (Module.evalEquiv C.R₁ M.M).symm.toLinearMap)
                (a ⊗ₜ[C.R₁] z0) =
              a ⊗ₜ[C.R₁] ((Module.evalEquiv C.R₁ M.M).symm.toLinearMap z0) := by
            exact LinearMap.baseChange_tmul (Module.evalEquiv C.R₁ M.M).symm.toLinearMap a z0
          calc
            (show (M.baseChange F).M →ₗ[D.R₁] D.R₁ from
                F.baseChangeDualLinearEquiv M (b ⊗ₜ[C.R₁] x0))
                ((LinearMap.baseChange D.R₁ (Module.evalEquiv C.R₁ M.M).symm.toLinearMap)
                  (a ⊗ₜ[C.R₁] z0)) =
              (show (M.baseChange F).M →ₗ[D.R₁] D.R₁ from
                F.baseChangeDualLinearEquiv M (b ⊗ₜ[C.R₁] x0))
                (a ⊗ₜ[C.R₁] ((Module.evalEquiv C.R₁ M.M).symm.toLinearMap z0)) := by
                exact congrArg (fun u =>
                  (show (M.baseChange F).M →ₗ[D.R₁] D.R₁ from
                    F.baseChangeDualLinearEquiv M (b ⊗ₜ[C.R₁] x0)) u) hbc
            _ = (show (M.dual.baseChange F).M →ₗ[D.R₁] D.R₁ from
                F.baseChangeDualLinearEquiv M.dual (a ⊗ₜ[C.R₁] z0)) (b ⊗ₜ[C.R₁] x0) := by
              change (baseChangeSelfEquiv F.f₁)
                  (((homBaseChangeEquiv D.R₁) (b ⊗ₜ[C.R₁] x0))
                    (a ⊗ₜ[C.R₁] ((Module.evalEquiv C.R₁ M.M).symm z0))) =
                (baseChangeSelfEquiv F.f₁)
                  (((homBaseChangeEquiv D.R₁) (a ⊗ₜ[C.R₁] z0)) (b ⊗ₜ[C.R₁] x0))
              erw [homBaseChangeEquiv_tmul D.R₁ b (show Module.Dual C.R₁ M.M from x0),
                homBaseChangeEquiv_tmul D.R₁ a
                  (show Module.Dual C.R₁ (Module.Dual C.R₁ M.M) from z0)]
              simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul]
              change (baseChangeSelfEquiv F.f₁)
                  (b • a ⊗ₜ[C.R₁]
                    ((show Module.Dual C.R₁ M.M from x0)
                      ((Module.evalEquiv C.R₁ M.M).symm
                        (show Module.Dual C.R₁ (Module.Dual C.R₁ M.M) from z0)))) =
                (baseChangeSelfEquiv F.f₁)
                  (a • b ⊗ₜ[C.R₁]
                    ((show Module.Dual C.R₁ (Module.Dual C.R₁ M.M) from z0)
                      (show Module.Dual C.R₁ M.M from x0)))
              rw [Module.apply_evalEquiv_symm_apply C.R₁ M.M
                (show Module.Dual C.R₁ M.M from x0)
                (show Module.Dual C.R₁ (Module.Dual C.R₁ M.M) from z0)]
              simp [baseChangeSelfEquiv_tmul]
              ring

end CosimplicialRingHom


/-- The dual of a constant descent datum is the constant descent datum of the
ordinary dual module. -/
noncomputable def constantDescentDatum_dual (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    constantDescentDatum E (M →ₗ[E.R₀] E.R₀) ≅ (constantDescentDatum E M).dual :=
  Iso.trans (constantDescentDatum_internalHom E M E.R₀)
    (DescentDatum.internalHomCongrRight (constantDescentDatum E M)
      (constantDescentDatum E E.R₀) (structureSheaf E.toCosimplicialRing)
      (constantDescentDatumUnitIso E))

/-- The forward underlying map of the constant-dual comparison is
postcomposition by the unit comparison after the Hom/base-change equivalence. -/
@[simp]
lemma constantDescentDatum_dual_hom_toLinearMap (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    (constantDescentDatum_dual E M).hom.toLinearMap =
      (LinearMap.llcomp (σ₁₂ := RingHom.id E.R₁) (σ₁₃ := RingHom.id E.R₁)
          E.R₁ (constantDescentDatum E M).M
          (constantDescentDatum E E.R₀).M (structureSheaf E.toCosimplicialRing).M
          (constantDescentDatumUnitIso E).hom.toLinearMap).comp
        ((letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
          (Novikov.Miscellany.homBaseChangeEquiv (R := E.R₀) (M := M) (N := E.R₀) E.R₁).toLinearMap)) := by
  rw [constantDescentDatum_dual]
  simp [DescentDatum.internalHomCongrRight,
    DescentDatum.internalHomCongrRightHom_toLinearMap]
  rfl

/-- Pairing formula: the constant-dual comparison on a pure tensor pairs by
the base-changed coefficient-level functional. -/
lemma constantDescentDatum_dual_hom_apply (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (s t : E.R₁) (f : M →ₗ[E.R₀] E.R₀) (m : M) :
    (let h : (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; E.R₁ ⊗[E.R₀] M) →ₗ[E.R₁] E.R₁ :=
       (constantDescentDatum_dual E M).hom.toLinearMap
         (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; s ⊗ₜ[E.R₀] f)
     h (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; t ⊗ₜ[E.R₀] m)) =
    E.π₀ (f m) * (s * t) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      (((Novikov.Miscellany.homBaseChangeEquiv (R := E.R₀) (M := M) (N := E.R₀) E.R₁)
        (s ⊗ₜ[E.R₀] f)) (t ⊗ₜ[E.R₀] m)) = E.π₀ (f m) * (s * t)
  rw [homBaseChangeEquiv_tmul]
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      (s • ((LinearMap.baseChange E.R₁ f) (t ⊗ₜ[E.R₀] m))) = E.π₀ (f m) * (s * t)
  rw [LinearMap.baseChange_tmul]
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      (s • (t ⊗ₜ[E.R₀] f m)) = E.π₀ (f m) * (s * t)
  rw [TensorProduct.smul_tmul']
  change (constantDescentDatumUnitIso E).hom.toLinearMap
      ((s * t) ⊗ₜ[E.R₀] f m) = E.π₀ (f m) * (s * t)
  rw [constantDescentDatumUnitIso_hom_tmul]

/-- The inverse underlying map of the constant-dual comparison is the
precomposition by the inverse unit comparison after the inverse Hom/base-change
equivalence. -/
@[simp]
lemma constantDescentDatum_dual_inv_toLinearMap (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    (constantDescentDatum_dual E M).inv.toLinearMap =
      ((letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        (Novikov.Miscellany.homBaseChangeEquiv (R := E.R₀) (M := M) (N := E.R₀) E.R₁).symm.toLinearMap)).comp
        (LinearMap.llcomp (σ₁₂ := RingHom.id E.R₁) (σ₁₃ := RingHom.id E.R₁)
          E.R₁ (constantDescentDatum E M).M
          (structureSheaf E.toCosimplicialRing).M (constantDescentDatum E E.R₀).M
          (constantDescentDatumUnitIso E).inv.toLinearMap) := by
  rw [constantDescentDatum_dual]
  simp [DescentDatum.internalHomCongrRight,
    DescentDatum.internalHomCongrRightHom_toLinearMap]
  rfl

namespace DescentDatum.Hom

variable {C : CosimplicialRing} {M N : DescentDatum C}

/-- Dual of a morphism of descent data, obtained by precomposition. -/
noncomputable def dual (f : M ⟶ N) : N.dual ⟶ M.dual := by
  let precomp : (N.M →ₗ[C.R₁] C.R₁) →ₗ[C.R₁] (M.M →ₗ[C.R₁] C.R₁) :=
    { toFun := fun g => g.comp f.toLinearMap
      map_add' := by intro g h; ext x; simp
      map_smul' := by intro r g; ext x; simp }
  refine { toLinearMap := precomp, commute_φ := ?_ }
  let O : DescentDatum C := structureSheaf C
  let H1M := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := O.M) C.R₂
  let H2M := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := O.M) C.R₂
  let H1N := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := N.M) (N := O.M) C.R₂
  let H2N := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := N.M) (N := O.M) C.R₂
  let bc1f := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    LinearMap.baseChange C.R₂ f.toLinearMap
  let bc2f := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    LinearMap.baseChange C.R₂ f.toLinearMap
  apply LinearMap.ext
  intro x
  apply H2M.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hpre1 : H1M ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        LinearMap.baseChange C.R₂ precomp) x) = H1N x ∘ₗ bc1f := by
    letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    exact Novikov.Miscellany.homBaseChangeEquiv_precomp
      (S := C.R₂) f.toLinearMap x
  have hpre2 (y : π₂s C (N.M →ₗ[C.R₁] C.R₁)) :
      H2M ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
          LinearMap.baseChange C.R₂ precomp) y) = H2N y ∘ₗ bc2f := by
    letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    exact Novikov.Miscellany.homBaseChangeEquiv_precomp
      (S := C.R₂) f.toLinearMap y
  have hf_symm : bc1f ∘ₗ M.φ.symm.toLinearMap =
      N.φ.symm.toLinearMap ∘ₗ bc2f := by
    apply LinearMap.ext
    intro y
    have h := LinearMap.congr_fun f.commute_φ (M.φ.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← h, LinearEquiv.symm_apply_apply]
  dsimp [DescentDatum.dual, DescentDatum.internalHom]
  have hleft := homBaseChangeEquiv_homConj C.π₁ C.π₂ M.M O.M M.φ O.φ
    ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x)
  change H2M ((homConj C.π₁ C.π₂ M.M O.M M.φ O.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x)) =
    O.φ.toLinearMap ∘ₗ
      (H1M ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x)) ∘ₗ
      M.φ.symm.toLinearMap at hleft
  change H2M ((homConj C.π₁ C.π₂ M.M O.M M.φ O.φ)
      ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; LinearMap.baseChange C.R₂ precomp) x)) =
    H2M ((letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; LinearMap.baseChange C.R₂ precomp)
      ((homConj C.π₁ C.π₂ N.M O.M N.φ O.φ) x))
  rw [hleft, hpre1]
  have hright0 := hpre2 ((homConj C.π₁ C.π₂ N.M O.M N.φ O.φ) x)
  rw [hright0]
  have hright := homBaseChangeEquiv_homConj C.π₁ C.π₂ N.M O.M N.φ O.φ x
  change H2N ((homConj C.π₁ C.π₂ N.M O.M N.φ O.φ) x) =
    O.φ.toLinearMap ∘ₗ H1N x ∘ₗ N.φ.symm.toLinearMap at hright
  rw [hright]
  ext y
  simp only [LinearMap.comp_apply]
  have h_eval := LinearMap.congr_fun hf_symm y
  simp only [LinearMap.comp_apply] at h_eval
  rw [← h_eval]

@[simp]
lemma dual_toLinearMap_apply {C : CosimplicialRing} {M N : DescentDatum C}
    (f : M ⟶ N) (g : N.M →ₗ[C.R₁] C.R₁) :
    f.dual.toLinearMap g = g.comp f.toLinearMap := rfl

end DescentDatum.Hom

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

/-- Base change of a dual descent datum maps canonically to the dual of the
base-changed descent datum. -/
noncomputable def baseChangeDualHom (M : DescentDatum C) :
    DescentDatum.Hom (M.dual.baseChange F) ((M.baseChange F).dual) :=
  F.baseChangeInternalHomHom M (structureSheaf C) ≫
    DescentDatum.internalHomCongrRightHom (M.baseChange F)
      ((structureSheaf C).baseChange F) (structureSheaf D)
      (F.structureSheafBaseChangeIso.hom)

@[simp]
lemma baseChangeDualHom_toLinearMap (M : DescentDatum C) :
    (F.baseChangeDualHom M).toLinearMap =
      (F.baseChangeDualLinearEquiv M).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

/-- The inverse morphism to `baseChangeDualHom`, with underlying linear map the
inverse of `baseChangeDualLinearEquiv`.  We keep this as a `DescentDatum.Hom`
rather than an abstract `Iso`, since the two abstract descent objects can live in
slightly different universe levels even though their Hom type is well formed. -/
noncomputable def baseChangeDualInvHom (M : DescentDatum C) :
    DescentDatum.Hom ((M.baseChange F).dual) (M.dual.baseChange F) := by
  let e := F.baseChangeDualLinearEquiv M
  refine { toLinearMap := e.symm.toLinearMap, commute_φ := ?_ }
  let B := letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
    LinearEquiv.baseChange D.R₁ D.R₂ _ _ e
  let G := letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
    LinearEquiv.baseChange D.R₁ D.R₂ _ _ e
  have h := (F.baseChangeDualHom M).commute_φ
  rw [F.baseChangeDualHom_toLinearMap M] at h
  exact Novikov.Miscellany.linearMap_comp_symm_of_comp (B := B) (C := G) h

@[simp]
lemma baseChangeDualInvHom_toLinearMap (M : DescentDatum C) :
    (F.baseChangeDualInvHom M).toLinearMap =
      (F.baseChangeDualLinearEquiv M).symm.toLinearMap := rfl

/-- The forward dual base-change morphism followed by the inverse is the
identity on the underlying linear maps. -/
lemma baseChangeDualHom_toLinearMap_comp_inv (M : DescentDatum C) :
    (F.baseChangeDualHom M).toLinearMap ∘ₗ (F.baseChangeDualInvHom M).toLinearMap =
      LinearMap.id := by
  apply LinearMap.ext
  intro y
  simp only [DescentDatum.dual_M, baseChangeDualHom_toLinearMap, baseChangeDualInvHom_toLinearMap,
    LinearEquiv.comp_coe]
  exact (F.baseChangeDualLinearEquiv M).apply_symm_apply y

/-- The inverse dual base-change morphism followed by the forward is the
identity on the underlying linear maps. -/
lemma baseChangeDualInvHom_toLinearMap_comp_hom (M : DescentDatum C) :
    (F.baseChangeDualInvHom M).toLinearMap ∘ₗ (F.baseChangeDualHom M).toLinearMap =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [DescentDatum.dual_M, baseChangeDualInvHom_toLinearMap, baseChangeDualHom_toLinearMap,
    LinearEquiv.comp_coe, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearMap.id_coe, id_eq]
  exact (F.baseChangeDualLinearEquiv M).symm_apply_apply x

universe u

/-- Same-universe packaging of the dual base-change comparison as an
isomorphism of descent data. -/
noncomputable def baseChangeDualIso {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    M.dual.baseChange F ≅ (M.baseChange F).dual :=
  DescentDatum.isoOfLinearEquiv (F.baseChangeDualHom M)
    (F.baseChangeDualLinearEquiv M) rfl

/-- The forward underlying map of the same-universe dual comparison is the
dual base-change linear equivalence. -/
@[simp]
lemma baseChangeDualIso_hom_toLinearMap {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    (F.baseChangeDualIso M).hom.toLinearMap =
      (F.baseChangeDualLinearEquiv M).toLinearMap :=
  rfl

/-- The inverse underlying map of the same-universe dual comparison is the
inverse dual base-change linear equivalence. -/
@[simp]
lemma baseChangeDualIso_inv_toLinearMap {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    (F.baseChangeDualIso M).inv.toLinearMap =
      (F.baseChangeDualLinearEquiv M).symm.toLinearMap :=
  rfl


/-- The base-change/dual linear equivalence is natural for dual morphisms, at
 the level of pairings. -/
lemma baseChangeDualLinearEquiv_dual_apply {A B : DescentDatum C} (f : A ⟶ B)
    (x : (B.dual.baseChange F).M) (y : (A.baseChange F).M) :
    (let β : (A.baseChange F).M →ₗ[D.R₁] D.R₁ :=
      baseChangeDualLinearEquiv F A
        ((DescentDatum.Hom.baseChange F f.dual).toLinearMap x)
     β y) =
    (let α : (B.baseChange F).M →ₗ[D.R₁] D.R₁ :=
      baseChangeDualLinearEquiv F B x
     α ((DescentDatum.Hom.baseChange F f).toLinearMap y)) := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let H_A := Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := A.M)
    (N := (structureSheaf C).M) D.R₁
  let H_B := Novikov.Miscellany.homBaseChangeEquiv (R := C.R₁) (M := B.M)
    (N := (structureSheaf C).M) D.R₁
  let precomp : (B.M →ₗ[C.R₁] (structureSheaf C).M) →ₗ[C.R₁]
      (A.M →ₗ[C.R₁] (structureSheaf C).M) :=
    { toFun := fun g => g.comp f.toLinearMap
      map_add' := by intro g h; ext m; simp
      map_smul' := by intro r g; ext m; simp }
  have hpre : H_A ((LinearMap.baseChange D.R₁ precomp) x) =
      H_B x ∘ₗ LinearMap.baseChange D.R₁ f.toLinearMap := by
    simpa [H_A, H_B, precomp] using
      (Novikov.Miscellany.homBaseChangeEquiv_precomp
        (S := D.R₁) f.toLinearMap x)
  rw [baseChangeDualLinearEquiv_apply, baseChangeDualLinearEquiv_apply]
  change (baseChangeSelfEquiv F.f₁)
      (H_A ((LinearMap.baseChange D.R₁ precomp) x) y) =
    (baseChangeSelfEquiv F.f₁)
      ((H_B x) ((LinearMap.baseChange D.R₁ f.toLinearMap) y))
  rw [hpre]
  rfl

/-- The base-change/dual comparison is natural in the dualized morphism, as an
equality of underlying linear maps. -/
lemma baseChangeDualHom_naturality {A B : DescentDatum C} (f : A ⟶ B) :
    (F.baseChangeDualHom A).toLinearMap ∘ₗ
        (DescentDatum.Hom.baseChange F (DescentDatum.Hom.dual f)).toLinearMap =
      (DescentDatum.Hom.dual (DescentDatum.Hom.baseChange F f)).toLinearMap ∘ₗ
        (F.baseChangeDualHom B).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply]
  erw [DescentDatum.Hom.dual_toLinearMap_apply]
  exact baseChangeDualLinearEquiv_dual_apply F f x y

/-- The base-change/dual comparison is natural in the dualized morphism, as an
equality of descent-data morphisms. -/
lemma baseChangeDualHom_naturality_hom {A B : DescentDatum C} (f : A ⟶ B) :
    DescentDatum.Hom.baseChange F (DescentDatum.Hom.dual f) ≫ F.baseChangeDualHom A =
      F.baseChangeDualHom B ≫ DescentDatum.Hom.dual (DescentDatum.Hom.baseChange F f) := by
  apply DescentDatum.hom_ext
  rw [DescentDatum.comp_toLinearMap, DescentDatum.comp_toLinearMap]
  exact baseChangeDualHom_naturality F f

/-- Evaluation form of naturality for a dualized morphism out of a dual object:
after applying the inverse double-dual evaluation for `M`, pairing with a
base-changed functional agrees with pairing the source functional against the
base-changed original morphism. -/
lemma baseChangeDualLinearEquiv_dual_eval_symm_apply (M : DescentDatum C) {B : DescentDatum C}
    (f : M.dual ⟶ B)
    (x : (B.dual.baseChange F).M) (y : (M.dual.baseChange F).M) :
    (let β : (M.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv M y
     β ((letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       LinearMap.baseChange D.R₁ (Module.evalEquiv C.R₁ M.M).symm.toLinearMap)
        ((DescentDatum.Hom.baseChange F f.dual).toLinearMap x))) =
    (let α : (B.baseChange F).M →ₗ[D.R₁] D.R₁ := F.baseChangeDualLinearEquiv B x
     α ((DescentDatum.Hom.baseChange F f).toLinearMap y)) := by
  rw [F.baseChangeDualLinearEquiv_doubleDual_symm_apply M]
  exact F.baseChangeDualLinearEquiv_dual_apply f x y

end CosimplicialRingHom

end Novikov.Descent.Abstract
