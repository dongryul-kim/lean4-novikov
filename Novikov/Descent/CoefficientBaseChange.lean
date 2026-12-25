module

public import Novikov.Descent.Abstract.ExtendedRightAction -- shake: keep (direct API dependency)
public import Novikov.Descent.CoefficientMap
public import Novikov.Descent.Isocrystal
public import Novikov.Isocrystal.BaseChange

/-!
# Coefficient base change for descended isocrystals

This file proves that forming the isocrystal associated to real Novikov descent
data commutes with extension of the coefficient ring.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.Miscellany
open Novikov.Descent.Abstract

namespace Novikov.Descent

universe u

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A B : Type u} [CommRing A] [CommRing B]

/-- Coefficient extension commutes with Frobenius on the second coordinate. -/
lemma F2_comp_realCCoeffHom_f₂ (f : A →+* B) :
    (F2 (Λ := Λ) B).comp (realCCoeffHom f).f₂ =
      (realCCoeffHom f).f₂.comp (F2 (Λ := Λ) A) := by
  apply RingHom.ext
  intro x
  apply Novikov.NovikovSeries.ext
  intro d
  change f (x.val (Novikov.scaleCoordinate (Λ := Λ) (1 : Fin 2) d)) =
    f (x.val (Novikov.scaleCoordinate (Λ := Λ) (1 : Fin 2) d))
  rfl

/-- Coefficient extension intertwines the bundled second-coordinate Frobenius
ring equivalences. -/
lemma F2Equiv_intertwines_realCCoeffHom_f₂ (f : A →+* B) :
    RingEquivIntertwines (F2Equiv (Λ := Λ) A) (F2Equiv (Λ := Λ) B)
      (realCCoeffHom f).f₂ :=
  ⟨F2_comp_realCCoeffHom_f₂ (Λ := Λ) f⟩

/-- Coefficient extension commutes with inverse Frobenius on the second
coordinate. -/
lemma F2Inv_comp_realCCoeffHom_f₂ (f : A →+* B) :
    (F2Inv (Λ := Λ) B).comp (realCCoeffHom f).f₂ =
      (realCCoeffHom f).f₂.comp (F2Inv (Λ := Λ) A) :=
  (F2Equiv_intertwines_realCCoeffHom_f₂ (Λ := Λ) f).symm_comp_eq

/-- Coefficient extension commutes with Frobenius on the third coordinate. -/
lemma F3_comp_realCCoeffHom_f₃ (f : A →+* B) :
    (F3 (Λ := Λ) B).comp (realCCoeffHom f).f₃ =
      (realCCoeffHom f).f₃.comp (F3 (Λ := Λ) A) := by
  apply RingHom.ext
  intro x
  apply Novikov.NovikovSeries.ext
  intro d
  change f (x.val (Novikov.scaleCoordinate (Λ := Λ) (2 : Fin 3) d)) =
    f (x.val (Novikov.scaleCoordinate (Λ := Λ) (2 : Fin 3) d))
  rfl

/-- Coefficient extension intertwines the bundled third-coordinate Frobenius
ring equivalences. -/
lemma F3Equiv_intertwines_realCCoeffHom_f₃ (f : A →+* B) :
    RingEquivIntertwines (F3Equiv (Λ := Λ) A) (F3Equiv (Λ := Λ) B)
      (realCCoeffHom f).f₃ :=
  ⟨F3_comp_realCCoeffHom_f₃ (Λ := Λ) f⟩

/-- Coefficient extension commutes with inverse Frobenius on the third
coordinate. -/
lemma F3Inv_comp_realCCoeffHom_f₃ (f : A →+* B) :
    (F3Inv (Λ := Λ) B).comp (realCCoeffHom f).f₃ =
      (realCCoeffHom f).f₃.comp (F3Inv (Λ := Λ) A) :=
  (F3Equiv_intertwines_realCCoeffHom_f₃ (Λ := Λ) f).symm_comp_eq

/-- The coefficientwise extended morphism preserves the concrete extended
right action at levels one, two, and three. -/
theorem realFrobeniusExtendedRightActionHom (f : A →+* B) :
    ExtendedCosimplicialRing.RightAction.Hom
      (realFrobeniusExtendedRightAction (Λ := Λ) A)
      (realFrobeniusExtendedRightAction (Λ := Λ) B)
      (realExtendedCoeffHom f) where
  σ₁_intertwines_f₁ := by
    exact ⟨frobeniusRingHom_comp_baseChange (Λ := Λ) f⟩
  σ₂_intertwines_f₂ := F2Equiv_intertwines_realCCoeffHom_f₂ (Λ := Λ) f
  σ₃_intertwines_f₃ := F3Equiv_intertwines_realCCoeffHom_f₃ (Λ := Λ) f

/-- The concrete coefficient-map action morphism comes with an effective
target: its unit-injectivity and flat equalizer witnesses are the canonical
real Novikov witnesses at the target coefficient ring. -/
theorem realFrobeniusExtendedRightActionHom_preserves_effectiveness
    (f : A →+* B) :
    ∃ _h : ExtendedCosimplicialRing.RightAction.Hom
        (realFrobeniusExtendedRightAction (Λ := Λ) A)
        (realFrobeniusExtendedRightAction (Λ := Λ) B)
        (realExtendedCoeffHom f),
      CosimplicialRing.EffectiveSecondFace (realC B) ∧
        CosimplicialRing.EffectiveSecondFaceEqualizer (realC B)
          (realEffectiveSecondFace B) := by
  exact ⟨realFrobeniusExtendedRightActionHom (Λ := Λ) f,
    realEffectiveSecondFace B, realEffectiveSecondFaceEqualizer B⟩

/-- The comparison between pullback after coefficient base change and
coefficient base change after pullback intertwines the Frobenius twist on the
`π₁` pullback. -/
lemma pullbackBaseChangeπ₁_F2
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : π₁s (realC B) (baseChangeAlong (realCCoeffHom f).f₁ M.M)) :
    let F := realCCoeffHom f
    let T_B := baseChangeSemilinearSelfEquiv (realC B).π₁ (F2Equiv (Λ := Λ) B)
      (F2Equiv_fixes_π₁ (Λ := Λ) B) (baseChangeAlong F.f₁ M.M)
    let T_A := baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M
    F.pullbackBaseChangeπ₁ M.M (T_B x) =
      baseChangeSemilinearMapEquiv F.f₂ (F2Equiv (Λ := Λ) A)
        (F2Equiv (Λ := Λ) B) (F2Equiv_intertwines_realCCoeffHom_f₂ f)
        (π₁s (realC A) M.M) (π₁s (realC A) M.M) T_A
        (F.pullbackBaseChangeπ₁ M.M x) := by
  dsimp only
  let : Algebra (realC A).R₁ (realC B).R₁ := (realCCoeffHom f).f₁.toAlgebra
  let : Algebra (realC A).R₂ (realC B).R₂ := (realCCoeffHom f).f₂.toAlgebra
  let : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
  let : Algebra (realC B).R₁ (realC B).R₂ := (realC B).π₁.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
      | tmul s m =>
          rw [baseChangeSemilinearSelfEquiv_tmul]
          rw [CosimplicialRingHom.pullbackBaseChangeπ₁_tmul]
          rw [CosimplicialRingHom.pullbackBaseChangeπ₁_tmul]
          rw [baseChangeSemilinearMapEquiv_tmul]
          rw [baseChangeSemilinearSelfEquiv_tmul]
          congr 1
          · rw [Algebra.smul_def, Algebra.smul_def, map_mul]
            congr 1
            exact (congrFun (congrArg DFunLike.coe
              (F2_comp_π₁_eq (Λ := Λ) B)) s).symm
          · rw [map_one]

/-- The pullback comparison along `π₂` intertwines the Frobenius `FM2` of a
descent datum with the coefficient-base-changed `FM2`. -/
lemma pullbackBaseChangeπ₂_FM2
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : π₂s (realC B) (baseChangeAlong (realCCoeffHom f).f₁ M.M)) :
    let F := realCCoeffHom f
    let N := M.baseChange F
    F.pullbackBaseChangeπ₂ M.M (FM2 (Λ := Λ) B N x) =
      baseChangeSemilinearMapEquiv F.f₂ (F2Equiv (Λ := Λ) A)
        (F2Equiv (Λ := Λ) B) (F2Equiv_intertwines_realCCoeffHom_f₂ f)
        (π₂s (realC A) M.M) (π₂s (realC A) M.M) (FM2 (Λ := Λ) A M)
        (F.pullbackBaseChangeπ₂ M.M x) := by
  dsimp only
  let F := realCCoeffHom f
  let : Algebra (realC A).R₁ (realC B).R₁ := F.f₁.toAlgebra
  let : Algebra (realC A).R₂ (realC B).R₂ := F.f₂.toAlgebra
  let T_A : π₁s (realC A) M.M ≃ₛₗ[F2 (Λ := Λ) A] π₁s (realC A) M.M :=
    baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M
  let N := M.baseChange F
  change π₂s (realC B) N.M at x
  let T_B : π₁s (realC B) N.M ≃ₛₗ[F2 (Λ := Λ) B] π₁s (realC B) N.M :=
    baseChangeSemilinearSelfEquiv (realC B).π₁ (F2Equiv (Λ := Λ) B)
      (F2Equiv_fixes_π₁ (Λ := Λ) B) N.M
  let T_bc : ((realC B).R₂ ⊗[(realC A).R₂] (π₁s (realC A) M.M)) ≃ₛₗ[F2 (Λ := Λ) B]
      ((realC B).R₂ ⊗[(realC A).R₂] (π₁s (realC A) M.M)) :=
    baseChangeSemilinearMapEquiv F.f₂ (F2Equiv (Λ := Λ) A)
      (F2Equiv (Λ := Λ) B) (F2Equiv_intertwines_realCCoeffHom_f₂ f)
      (π₁s (realC A) M.M) (π₁s (realC A) M.M) T_A
  let FM_bc : ((realC B).R₂ ⊗[(realC A).R₂] (π₂s (realC A) M.M)) ≃ₛₗ[F2 (Λ := Λ) B]
      ((realC B).R₂ ⊗[(realC A).R₂] (π₂s (realC A) M.M)) :=
    baseChangeSemilinearMapEquiv F.f₂ (F2Equiv (Λ := Λ) A)
      (F2Equiv (Λ := Λ) B) (F2Equiv_intertwines_realCCoeffHom_f₂ f)
      (π₂s (realC A) M.M) (π₂s (realC A) M.M) (FM2 (Λ := Λ) A M)
  let φbc : ((realC B).R₂ ⊗[(realC A).R₂] (π₁s (realC A) M.M)) ≃ₗ[(realC B).R₂]
      ((realC B).R₂ ⊗[(realC A).R₂] (π₂s (realC A) M.M)) :=
    LinearEquiv.baseChange (realC A).R₂ (realC B).R₂
      (π₁s (realC A) M.M) (π₂s (realC A) M.M) M.φ
  rw [FM2_apply (Λ := Λ) B N x]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  erw [show N.φ = F.baseChangePhi M by rfl]
  change F.pullbackBaseChangeπ₂ M.M
      ((F.baseChangePhi M) (T_B ((F.baseChangePhi M).symm x))) =
    FM_bc (F.pullbackBaseChangeπ₂ M.M x)
  rw [show F.pullbackBaseChangeπ₂ M.M
      ((F.baseChangePhi M) (T_B ((F.baseChangePhi M).symm x))) =
      φbc (F.pullbackBaseChangeπ₁ M.M (T_B ((F.baseChangePhi M).symm x))) by
        exact (F.pullbackBaseChangeπ₂ M.M).apply_symm_apply _]
  erw [pullbackBaseChangeπ₁_F2 (Λ := Λ) f M ((F.baseChangePhi M).symm x)]
  change φbc (T_bc (F.pullbackBaseChangeπ₁ M.M ((F.baseChangePhi M).symm x))) =
    FM_bc (F.pullbackBaseChangeπ₂ M.M x)
  rw [show F.pullbackBaseChangeπ₁ M.M ((F.baseChangePhi M).symm x) =
      φbc.symm (F.pullbackBaseChangeπ₂ M.M x) by
        exact (F.pullbackBaseChangeπ₁ M.M).apply_symm_apply _]
  generalize F.pullbackBaseChangeπ₂ M.M x = y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r z =>
      rw [LinearEquiv.baseChange_symm_tmul]
      rw [baseChangeSemilinearMapEquiv_tmul]
      rw [LinearEquiv.baseChange_tmul]
      rw [baseChangeSemilinearMapEquiv_tmul]
      rfl

/-- The descended Frobenius commutes with coefficient base change on tensors of
the form `1 ⊗ m`. -/
lemma descentFrobeniusToFun_baseChange_one_tmul
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    let F := realCCoeffHom f
    let N := M.baseChange F
    letI : Algebra (realC A).R₁ (realC B).R₁ := F.f₁.toAlgebra
    descentFrobeniusToFun (Λ := Λ) B N
        ((1 : (realC B).R₁) ⊗ₜ[(realC A).R₁] m) =
      ((1 : (realC B).R₁) ⊗ₜ[(realC A).R₁]
        descentFrobeniusToFun (Λ := Λ) A M m) := by
  dsimp only
  let F := realCCoeffHom f
  let N := M.baseChange F
  let : Algebra (realC A).R₁ (realC B).R₁ := F.f₁.toAlgebra
  apply oneTmulπ₂_injective (A := B) N.M
  erw [← descentFrobeniusToFun_spec (Λ := Λ) B N]
  apply (F.pullbackBaseChangeπ₂ M.M).injective
  erw [pullbackBaseChangeπ₂_FM2 f M]
  let : Algebra (realC A).R₂ (realC B).R₂ := F.f₂.toAlgebra
  let : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
  let : Algebra (realC B).R₁ (realC B).R₂ := (realC B).π₂.toAlgebra
  have hp (q : M.M) :
      F.pullbackBaseChangeπ₂ M.M
          (oneTmulπ₂ (A := B) (M.baseChange F).M
            ((1 : (realC B).R₁) ⊗ₜ[(realC A).R₁] q)) =
        ((1 : (realC B).R₂) ⊗ₜ[(realC A).R₂]
          oneTmulπ₂ (A := A) M.M q) := by
    simp only [oneTmulπ₂_apply]
    convert F.pullbackBaseChangeπ₂_tmul M.M (1 : (realC B).R₂)
      (1 : (realC B).R₁) q using 1
    · rfl
    · simp
  dsimp only [N]
  rw [hp]
  rw [baseChangeSemilinearMapEquiv_tmul]
  rw [descentFrobeniusToFun_spec]
  rw [hp]
  simp only [map_one]

/-- Pointwise semilinearity of the descended Frobenius, stated with the
one-variable Novikov-series scalar action made explicit. -/
lemma descentFrobeniusToFun_smul
    (A : Type u) [CommRing A]
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (r : (realC A).R₁) (m : M.M) :
    letI : Module (RealNovikovSeries A) M.M := by
      dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
      exact M.instModule
    descentFrobeniusToFun (Λ := Λ) A M
        ((show RealNovikovSeries A from r) • m) =
      (Novikov.frobeniusRingHom (Λ := Λ) (A := A) r) •
        descentFrobeniusToFun (Λ := Λ) A M m := by
  let : Module (RealNovikovSeries A) M.M := by
    dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
    exact M.instModule
  exact (descentFrobenius (Λ := Λ) A M).map_smul' r m

/-- The descended Frobenius commutes with coefficient base change on every
pure tensor. -/
lemma descentFrobeniusToFun_baseChange_tmul
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (r : (realC B).R₁) (m : M.M) :
    let F := realCCoeffHom f
    let N := M.baseChange F
    letI : Algebra (realC A).R₁ (realC B).R₁ := F.f₁.toAlgebra
    descentFrobeniusToFun (Λ := Λ) B N (r ⊗ₜ[(realC A).R₁] m) =
      ((Novikov.frobeniusRingHom (Λ := Λ) (A := B) r) ⊗ₜ[(realC A).R₁]
        descentFrobeniusToFun (Λ := Λ) A M m : N.M) := by
  dsimp only
  let F := realCCoeffHom f
  let N := M.baseChange F
  let : Algebra (realC A).R₁ (realC B).R₁ := F.f₁.toAlgebra
  let z : N.M := (1 : (realC B).R₁) ⊗ₜ[(realC A).R₁] m
  have h_tensor : (r ⊗ₜ[(realC A).R₁] m : N.M) = r • z := by
    change (r ⊗ₜ[(realC A).R₁] m : baseChangeAlong F.f₁ M.M) =
      r • ((1 : (realC B).R₁) ⊗ₜ[(realC A).R₁] m)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h_smul : descentFrobeniusToFun (Λ := Λ) B N (r • z) =
      (show (realC B).R₁ from
        Novikov.frobeniusRingHom (Λ := Λ) (A := B) r) •
        descentFrobeniusToFun (Λ := Λ) B N z := by
    let : Module (RealNovikovSeries B) N.M := by
      dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
      exact N.instModule
    exact descentFrobeniusToFun_smul B N r z
  rw [h_tensor, h_smul]
  dsimp only [z]
  rw [descentFrobeniusToFun_baseChange_one_tmul f M m]
  change (show (realC B).R₁ from
      Novikov.frobeniusRingHom (Λ := Λ) (A := B) r) •
      ((1 : (realC B).R₁) ⊗ₜ[(realC A).R₁]
        descentFrobeniusToFun (Λ := Λ) A M m) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- On the common underlying tensor product, the descended Frobenius after
coefficient base change is the Frobenius of the base-changed isocrystal.  This
is the concrete specialization of generic descended-action/base-change
coherence. -/
lemma descentFrobenius_baseChange
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : baseChangeAlong (realCCoeffHom f).f₁ M.M) :
    descentFrobeniusToFun (Λ := Λ) B (M.baseChange (realCCoeffHom f)) x =
      (Novikov.baseChange f ((descentToIsocrystal (Λ := Λ) A).obj M)).frobeniusEquiv x := by
  have h :=
    (realFrobeniusExtendedRightActionHom (Λ := Λ) f).descendedAction_baseChange
      (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
      (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B) M x
  change
    (realFrobeniusRightAction (Λ := Λ) B).descendedAction
        (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B)
        (M.baseChange (realCCoeffHom f)) x = _ at h
  rw [descendedAction_apply_eq_descentFrobeniusToFun (Λ := Λ) B
    (M.baseChange (realCCoeffHom f)) x] at h
  exact h

/-- The concrete descended action after coefficient base change agrees with
Frobenius on the coefficient-base-changed isocrystal. -/
lemma descendedAction_baseChange
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : baseChangeAlong (realCCoeffHom f).f₁ M.M) :
    (realFrobeniusRightAction (Λ := Λ) B).descendedAction
        (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B)
        (M.baseChange (realCCoeffHom f)) x =
      (Novikov.baseChange f ((descentToIsocrystal (Λ := Λ) A).obj M)).frobeniusEquiv x := by
  rw [descendedAction_apply_eq_descentFrobeniusToFun (Λ := Λ) B
    (M.baseChange (realCCoeffHom f)) x]
  exact descentFrobenius_baseChange (Λ := Λ) f M x

private lemma descentFrobenius_apply
    (A : Type u) [CommRing A]
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A) (m : M.M) :
    descentFrobenius (Λ := Λ) A M m =
      descentFrobeniusToFun (Λ := Λ) A M m := rfl

/-- Frobenius compatibility in the object types used by the two isocrystal
constructions. -/
lemma descentToIsocrystal_baseChange_frobenius
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : (Novikov.baseChange f ((descentToIsocrystal (Λ := Λ) A).obj M)).M) :
    ((descentToIsocrystal (Λ := Λ) B).obj
        (M.baseChange (realCCoeffHom f))).frobeniusEquiv x =
      (Novikov.baseChange f ((descentToIsocrystal (Λ := Λ) A).obj M)).frobeniusEquiv x := by
  dsimp only [descentToIsocrystal, descentToIsocrystalObj]
  erw [descentFrobenius_apply (Λ := Λ) B
    (M.baseChange (realCCoeffHom f))]
  let x' : baseChangeAlong (realCCoeffHom f).f₁ M.M := x
  exact descentFrobenius_baseChange (Λ := Λ) f M x'

/-- Forming the isocrystal associated to descent data commutes, objectwise,
with extension of the coefficient ring. -/
noncomputable def descentToIsocrystalBaseChangeIso
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A) :
    Novikov.baseChange f ((descentToIsocrystal (Λ := Λ) A).obj M) ≅
      (descentToIsocrystal (Λ := Λ) B).obj
        (M.baseChange (realCCoeffHom f)) := by
  let X := Novikov.baseChange f ((descentToIsocrystal (Λ := Λ) A).obj M)
  let Y := (descentToIsocrystal (Λ := Λ) B).obj
    (M.baseChange (realCCoeffHom f))
  let hom : X ⟶ Y :=
    { toLinearMap := by
        dsimp only [X, Y]
        exact LinearMap.id
      commute_frobenius := by
        intro x
        change Y.frobeniusEquiv x = X.frobeniusEquiv x
        exact descentToIsocrystal_baseChange_frobenius (Λ := Λ) f M x }
  let inv : Y ⟶ X :=
    { toLinearMap := by
        dsimp only [X, Y]
        exact LinearMap.id
      commute_frobenius := by
        intro x
        change X.frobeniusEquiv x = Y.frobeniusEquiv x
        exact (descentToIsocrystal_baseChange_frobenius (Λ := Λ) f M x).symm }
  exact
    { hom := hom
      inv := inv
      hom_inv_id := by
        apply Novikov.NovikovIsocrystal.hom_ext
        rfl
      inv_hom_id := by
        apply Novikov.NovikovIsocrystal.hom_ext
        rfl }

end Novikov.Descent
