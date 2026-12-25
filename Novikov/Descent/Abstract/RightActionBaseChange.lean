module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.RightAction

/-! # Right-action/base-change coherence

This module supplies the generic descended-action comparison for a
cosimplicial-ring morphism intertwining the level-one and level-two actions.
No level-three intertwining is needed because the descended action is
characterized at level two; the extended-action facade separately bundles all
three levelwise intertwinings. The proof transports between the stored
base-change module instances and the canonical tensor carriers; the final
injectivity step uses only the effective second-face unit map, so it does not
unfold the separate flat-module equalizer witness.
-/

public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

universe uM uC₁ uC₂ uC₃ uD₁ uD₂ uD₃

namespace CosimplicialRing.RightAction

/-- The second-face pullback comparison intertwines the conjugated actions
before descent, using only the level-two intertwining. -/
private lemma action₂_baseChange
    {C : CosimplicialRing.{uC₁, uC₂, uC₃}}
    {D : CosimplicialRing.{uD₁, uD₂, uD₃}}
    (a : CosimplicialRing.RightAction C)
    (b : CosimplicialRing.RightAction D)
    (F : CosimplicialRingHom C D)
    (hσ₂ : RingEquivIntertwines a.σ₂ b.σ₂ F.f₂)
    (M : DescentDatum.{uM, uC₁, uC₂, uC₃} C)
    (x : π₂s D (M.baseChange F).M) :
    F.pullbackBaseChangeπ₂ M.M
        (baseChangeMap D.π₂ (DescentDatum.baseChangeCarrierEquiv F M).toLinearMap
          (b.action₂ (M.baseChange F) x)) =
      baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂ (π₂s C M.M) (π₂s C M.M)
        (a.action₂ M) (F.pullbackBaseChangeπ₂ M.M
          (baseChangeMap D.π₂ (DescentDatum.baseChangeCarrierEquiv F M).toLinearMap x)) := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let rawAdd : AddCommGroup (baseChangeAlong F.f₁ M.M) := inferInstance
  let rawMod : Module D.R₁ (baseChangeAlong F.f₁ M.M) := inferInstance
  let N := M.baseChange F
  let : AddCommGroup N.M := N.instAddCommGroup
  let : Module D.R₁ N.M := N.instModule
  have hadd : N.instAddCommGroup = rawAdd := by
    apply AddCommGroup.ext
    rfl
  have hmod : N.instModule = rawMod := by
    apply Module.ext
    rfl
  have hp₁ :
      @π₁s D N.M N.instAddCommGroup N.instModule =
        @π₁s D (baseChangeAlong F.f₁ M.M) rawAdd rawMod := by
    cases hadd.symm
    cases hmod.symm
    rfl
  have hp₂ :
      @π₂s D N.M N.instAddCommGroup N.instModule =
        @π₂s D (baseChangeAlong F.f₁ M.M) rawAdd rawMod := by
    cases hadd.symm
    cases hmod.symm
    rfl
  let e₁ :
      @π₁s D N.M N.instAddCommGroup N.instModule ≃ₗ[D.R₂]
        @π₁s D (baseChangeAlong F.f₁ M.M) rawAdd rawMod :=
    { toFun := fun x => cast hp₁ x
      invFun := fun y => cast hp₁.symm y
      left_inv := by intro x; cases hadd.symm; cases hmod.symm; cases hp₁; rfl
      right_inv := by intro y; cases hadd.symm; cases hmod.symm; cases hp₁; rfl
      map_add' := by intro x y; cases hadd.symm; cases hmod.symm; cases hp₁; rfl
      map_smul' := by intro r x; cases hadd.symm; cases hmod.symm; cases hp₁; rfl }
  let e₂ :
      @π₂s D N.M N.instAddCommGroup N.instModule ≃ₗ[D.R₂]
        @π₂s D (baseChangeAlong F.f₁ M.M) rawAdd rawMod :=
    { toFun := fun x => cast hp₂ x
      invFun := fun y => cast hp₂.symm y
      left_inv := by intro x; cases hadd.symm; cases hmod.symm; cases hp₂; rfl
      right_inv := by intro y; cases hadd.symm; cases hmod.symm; cases hp₂; rfl
      map_add' := by intro x y; cases hadd.symm; cases hmod.symm; cases hp₂; rfl
      map_smul' := by intro r x; cases hadd.symm; cases hmod.symm; cases hp₂; rfl }
  let : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
  let φbc := F.baseChangePhi M
  have hφ (y : @π₁s D N.M N.instAddCommGroup N.instModule) :
      e₂ (N.φ y) = φbc (e₁ y) := by
    dsimp [e₁, e₂, φbc, N]
    cases hadd.symm
    cases hmod.symm
    cases hp₁
    cases hp₂
    rfl
  let e₀ := DescentDatum.baseChangeCarrierEquiv F M
  let T_Bold :
      @π₁s D N.M N.instAddCommGroup N.instModule ≃ₛₗ[b.σ₂.toRingHom]
        @π₁s D N.M N.instAddCommGroup N.instModule :=
    baseChangeSemilinearSelfEquiv D.π₁ b.σ₂ b.σ₂_fixes_π₁ N.M
  let : AddCommGroup (baseChangeAlong F.f₁ M.M) := rawAdd
  let : Module D.R₁ (baseChangeAlong F.f₁ M.M) := rawMod
  let : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
  let T_A : π₁s C M.M ≃ₛₗ[a.σ₂.toRingHom] π₁s C M.M :=
    baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M
  let T_B : π₁s D (baseChangeAlong F.f₁ M.M) ≃ₛₗ[b.σ₂.toRingHom]
      π₁s D (baseChangeAlong F.f₁ M.M) :=
    baseChangeSemilinearSelfEquiv D.π₁ b.σ₂ b.σ₂_fixes_π₁
      (baseChangeAlong F.f₁ M.M)
  let T_bc₁ : (D.R₂ ⊗[C.R₂] π₁s C M.M) ≃ₛₗ[b.σ₂.toRingHom]
      (D.R₂ ⊗[C.R₂] π₁s C M.M) :=
    baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂
      (π₁s C M.M) (π₁s C M.M) T_A
  have hpb (y : π₁s D (baseChangeAlong F.f₁ M.M)) :
      F.pullbackBaseChangeπ₁ M.M (T_B y) =
        T_bc₁ (F.pullbackBaseChangeπ₁ M.M y) := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
        rw [T_B.map_add, (F.pullbackBaseChangeπ₁ M.M).map_add,
          (F.pullbackBaseChangeπ₁ M.M).map_add, T_bc₁.map_add, hy, hz]
    | tmul r y =>
        induction y using TensorProduct.inductionOn with
        | add y z hy hz =>
            rw [TensorProduct.tmul_add, T_B.map_add,
              (F.pullbackBaseChangeπ₁ M.M).map_add,
              (F.pullbackBaseChangeπ₁ M.M).map_add, T_bc₁.map_add, hy, hz]
        | tmul s m =>
            rw [baseChangeSemilinearSelfEquiv_tmul]
            with_reducible erw [CosimplicialRingHom.pullbackBaseChangeπ₁_tmul]
            with_reducible erw [CosimplicialRingHom.pullbackBaseChangeπ₁_tmul]
            rw [baseChangeSemilinearMapEquiv_tmul]
            rw [baseChangeSemilinearSelfEquiv_tmul]
            congr 1
            · rw [Algebra.smul_def, Algebra.smul_def, map_mul]
              congr 1
              exact (congrFun (congrArg DFunLike.coe
                b.σ₂_fixes_π₁.comp_eq) s).symm
            · rw [map_one]
  let φbc₀ : (D.R₂ ⊗[C.R₂] π₁s C M.M) ≃ₗ[D.R₂]
      (D.R₂ ⊗[C.R₂] π₂s C M.M) :=
    LinearEquiv.baseChange C.R₂ D.R₂ (π₁s C M.M) (π₂s C M.M) M.φ
  have hφ₀ (y : @π₁s D N.M N.instAddCommGroup N.instModule) :
      F.pullbackBaseChangeπ₂ M.M (e₂ (N.φ y)) =
        φbc₀ (F.pullbackBaseChangeπ₁ M.M (e₁ y)) := by
    rw [hφ y]
    simp [φbc, φbc₀, CosimplicialRingHom.baseChangePhi,
      LinearEquiv.trans_apply]
  let T_bc₂ : (D.R₂ ⊗[C.R₂] π₂s C M.M) ≃ₛₗ[b.σ₂.toRingHom]
      (D.R₂ ⊗[C.R₂] π₂s C M.M) :=
    baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂
      (π₂s C M.M) (π₂s C M.M) (a.action₂ M)
  have hTphi (y : D.R₂ ⊗[C.R₂] π₁s C M.M) :
      T_bc₂ (φbc₀ y) = φbc₀ (T_bc₁ y) := by
    have hcomm (z : π₁s C M.M) :
        (a.action₂ M) (M.φ z) = M.φ (T_A z) := by
      change ((M.φ.symm.trans T_A).trans M.φ) (M.φ z) = M.φ (T_A z)
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change T_bc₂ (baseChangeMap F.f₂ M.φ y) =
      baseChangeMap F.f₂ M.φ (T_bc₁ y)
    exact baseChangeSemilinearMapEquiv_baseChangeMap
      F.f₂ a.σ₂ b.σ₂ hσ₂ T_A (a.action₂ M) M.φ M.φ hcomm y
  have hT (y : @π₁s D N.M N.instAddCommGroup N.instModule) :
      e₁ (T_Bold y) = T_B (e₁ y) := by
    dsimp [e₁, T_B, T_Bold]
    cases hadd.symm
    cases hmod.symm
    cases hp₁
    rfl
  have hact (x : @π₂s D N.M N.instAddCommGroup N.instModule) :
      F.pullbackBaseChangeπ₂ M.M (e₂ (b.action₂ N x)) =
        T_bc₂ (F.pullbackBaseChangeπ₂ M.M (e₂ x)) := by
    change F.pullbackBaseChangeπ₂ M.M
        (e₂ (N.φ (T_Bold (N.φ.symm x)))) =
      T_bc₂ (F.pullbackBaseChangeπ₂ M.M (e₂ x))
    rw [hφ₀ (T_Bold (N.φ.symm x)), hT]
    rw [hpb]
    rw [← hTphi]
    rw [← hφ₀ (N.φ.symm x)]
    simp only [LinearEquiv.apply_symm_apply]
  have hpb₂e (z : @π₂s D N.M N.instAddCommGroup N.instModule) :
      baseChangeMap D.π₂ e₀.toLinearMap z = e₂ z := by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul r m =>
        rw [baseChangeMap_tmul]
        dsimp [e₀, e₂]
        cases hadd.symm
        cases hmod.symm
        cases hp₂
        rfl
  change F.pullbackBaseChangeπ₂ M.M (baseChangeMap D.π₂ e₀.toLinearMap (b.action₂ N x)) =
    T_bc₂ (F.pullbackBaseChangeπ₂ M.M (baseChangeMap D.π₂ e₀.toLinearMap x))
  rw [hpb₂e, hpb₂e]
  exact hact x

/-- Descended actions commute with scalar extension along a cosimplicial-ring
morphism intertwining `σ₁` and `σ₂`. No `σ₃` intertwining is required for this
level-two characterization. -/
theorem descendedAction_baseChange
    {C : CosimplicialRing.{uC₁, uC₂, uC₃}}
    {D : CosimplicialRing.{uD₁, uD₂, uD₃}}
    (a : CosimplicialRing.RightAction C)
    (b : CosimplicialRing.RightAction D)
    (F : CosimplicialRingHom C D)
    (hσ₁ : RingEquivIntertwines a.σ₁ b.σ₁ F.f₁)
    (hσ₂ : RingEquivIntertwines a.σ₂ b.σ₂ F.f₂)
    (hC : CosimplicialRing.EffectiveSecondFace.{uM, uC₁, uC₂, uC₃} C)
    (hEqC : CosimplicialRing.EffectiveSecondFaceEqualizer.{uM, uC₁, uC₂, uC₃} C hC)
    (hD : CosimplicialRing.EffectiveSecondFace.{max uD₁ uM, uD₁, uD₂, uD₃} D)
    (hEqD : CosimplicialRing.EffectiveSecondFaceEqualizer.{max uD₁ uM, uD₁, uD₂, uD₃} D hD)
    (M : DescentDatum.{uM, uC₁, uC₂, uC₃} C)
    (x : (M.baseChange F).M) :
    DescentDatum.baseChangeCarrierEquiv F M
        (b.descendedAction hD hEqD (M.baseChange F) x) =
      baseChangeSemilinearMapEquiv F.f₁ a.σ₁ b.σ₁ hσ₁ M.M M.M
        (a.descendedAction hC hEqC M)
        (DescentDatum.baseChangeCarrierEquiv F M x) := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
  let N := M.baseChange F
  let e₀ := DescentDatum.baseChangeCarrierEquiv F M
  let Tsrc : baseChangeAlong F.f₁ M.M ≃ₛₗ[b.σ₁.toRingHom]
      baseChangeAlong F.f₁ M.M :=
    baseChangeSemilinearMapEquiv F.f₁ a.σ₁ b.σ₁ hσ₁ M.M M.M
      (a.descendedAction hC hEqC M)
  let T_bc₂ : (D.R₂ ⊗[C.R₂] π₂s C M.M) ≃ₛₗ[b.σ₂.toRingHom]
      (D.R₂ ⊗[C.R₂] π₂s C M.M) :=
    baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂
      (π₂s C M.M) (π₂s C M.M) (a.action₂ M)
  let : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
  let : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
  have hunit_src (x : baseChangeAlong F.f₁ M.M) :
      T_bc₂ (F.pullbackBaseChangeπ₂ M.M
        (hD.oneTmul (baseChangeAlong F.f₁ M.M) x)) =
        F.pullbackBaseChangeπ₂ M.M
          (hD.oneTmul (baseChangeAlong F.f₁ M.M) (Tsrc x)) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
        rw [(hD.oneTmul (baseChangeAlong F.f₁ M.M)).map_add,
          (F.pullbackBaseChangeπ₂ M.M).map_add, T_bc₂.map_add,
          Tsrc.map_add,
          (hD.oneTmul (baseChangeAlong F.f₁ M.M)).map_add,
          (F.pullbackBaseChangeπ₂ M.M).map_add,
          hx, hy]
    | tmul s m =>
        rw [baseChangeSemilinearMapEquiv_tmul]
        with_reducible erw [CosimplicialRingHom.pullbackBaseChangeπ₂_tmul]
        rw [baseChangeSemilinearMapEquiv_tmul]
        change b.σ₂ (s • 1) ⊗ₜ[C.R₂]
            (a.action₂ M) ((1 : C.R₂) ⊗ₜ[C.R₁] m) =
          F.pullbackBaseChangeπ₂ M.M
            ((1 : D.R₂) ⊗ₜ[D.R₁]
              (b.σ₁ s ⊗ₜ[C.R₁] (a.descendedAction hC hEqC M) m))
        rw [CosimplicialRingHom.pullbackBaseChangeπ₂_tmul]
        have hspec := a.descendedAction_spec hC hEqC M m
        change (a.action₂ M) ((1 : C.R₂) ⊗ₜ[C.R₁] m) =
          (1 : C.R₂) ⊗ₜ[C.R₁] (a.descendedAction hC hEqC M m) at hspec
        rw [hspec]
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
        change b.σ₂ (D.π₂ s) ⊗ₜ[C.R₂]
            ((1 : C.R₂) ⊗ₜ[C.R₁] (a.descendedAction hC hEqC M m)) =
          D.π₂ (b.σ₁ s) ⊗ₜ[C.R₂]
            ((1 : C.R₂) ⊗ₜ[C.R₁] (a.descendedAction hC hEqC M m))
        rw [b.σ₂_intertwines_π₂.apply]
  have hdesc (x : N.M) :
      e₀ (b.descendedAction hD hEqD N x) = Tsrc (e₀ x) := by
    apply hD.oneTmul_injective (baseChangeAlong F.f₁ M.M)
    apply (F.pullbackBaseChangeπ₂ M.M).injective
    calc
      F.pullbackBaseChangeπ₂ M.M
          (hD.oneTmul (baseChangeAlong F.f₁ M.M)
            (e₀ (b.descendedAction hD hEqD N x))) =
          F.pullbackBaseChangeπ₂ M.M
            (baseChangeMap D.π₂ e₀.toLinearMap
              (hD.oneTmul N.M (b.descendedAction hD hEqD N x))) := by
                have hu := hD.oneTmul_baseChangeMap e₀.toLinearMap
                  (b.descendedAction hD hEqD N x)
                exact (congrArg (F.pullbackBaseChangeπ₂ M.M) hu).symm
      _ = F.pullbackBaseChangeπ₂ M.M
            (baseChangeMap D.π₂ e₀.toLinearMap (b.action₂ N (hD.oneTmul N.M x))) := by
              rw [b.descendedAction_spec hD hEqD N x]
      _ = T_bc₂ (F.pullbackBaseChangeπ₂ M.M
            (baseChangeMap D.π₂ e₀.toLinearMap (hD.oneTmul N.M x))) :=
              action₂_baseChange a b F hσ₂ M (hD.oneTmul N.M x)
      _ = T_bc₂ (F.pullbackBaseChangeπ₂ M.M
            (hD.oneTmul (baseChangeAlong F.f₁ M.M) (e₀ x))) := by
            have hu := hD.oneTmul_baseChangeMap e₀.toLinearMap x
            exact congrArg (fun z => T_bc₂
              (F.pullbackBaseChangeπ₂ M.M z)) hu
      _ = F.pullbackBaseChangeπ₂ M.M
            (hD.oneTmul (baseChangeAlong F.f₁ M.M) (Tsrc (e₀ x))) :=
            hunit_src (e₀ x)
  exact hdesc x


end CosimplicialRing.RightAction

end Novikov.Descent.Abstract
