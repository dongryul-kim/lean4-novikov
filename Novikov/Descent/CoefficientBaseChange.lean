module

public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear action)
public import Novikov.Descent.Abstract.RightActionBaseChange -- shake: keep (action comparison)
public import Novikov.Descent.Abstract.ExtendedRightAction -- shake: keep (direct API dependency)
public import Novikov.Descent.CoefficientMap
public import Novikov.Descent.Isocrystal
public import Novikov.Isocrystal.BaseChange
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (scalar extension)
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (effectiveness)
import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Frobenius -- shake: keep (one-variable ring homomorphism)
import Novikov.Series.Frobenius.Coordinate -- shake: keep (coordinate scaling)

/-!
# Coefficient base change for descended isocrystals

This file proves that forming the isocrystal associated to real Novikov descent
data commutes with extension of the coefficient ring.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra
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
  apply NovikovSeries.ext
  intro d
  change f (x.coeff (Novikov.scaleCoordinate (Λ := Λ) (1 : Fin 2) d)) =
    f (x.coeff (Novikov.scaleCoordinate (Λ := Λ) (1 : Fin 2) d))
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
  apply NovikovSeries.ext
  intro d
  change f (x.coeff (Novikov.scaleCoordinate (Λ := Λ) (2 : Fin 3) d)) =
    f (x.coeff (Novikov.scaleCoordinate (Λ := Λ) (2 : Fin 3) d))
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
    exact (Novikov.Isocrystal.Abstract.realNovikovRingWithAutHom (Λ := Λ) f).intertwines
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
        (F.pullbackBaseChangeπ₁ M.M x) :=
  (realFrobeniusRightAction (Λ := Λ) A).action₁_baseChange
    (realFrobeniusRightAction (Λ := Λ) B) (realCCoeffHom f)
    (F2Equiv_intertwines_realCCoeffHom_f₂ f) M x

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
        (F.pullbackBaseChangeπ₂ M.M x) :=
  (realFrobeniusRightAction (Λ := Λ) A).action₂_baseChange
    (realFrobeniusRightAction (Λ := Λ) B) (realCCoeffHom f)
    (F2Equiv_intertwines_realCCoeffHom_f₂ f) M x

/-- On the common underlying tensor product, the descended Frobenius after
coefficient base change is the Frobenius of the base-changed isocrystal.  This
is the concrete specialization of generic descended-action/base-change
coherence. -/
lemma descentFrobenius_baseChange
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : baseChangeAlong (realCCoeffHom f).f₁ M.M) :
    descentFrobeniusToFun (Λ := Λ) B (M.baseChange (realCCoeffHom f)) x =
      (((descentToIsocrystal (Λ := Λ) A).obj M).baseChange f).frobeniusEquiv x := by
  exact (realFrobeniusExtendedRightActionHom (Λ := Λ) f).descendedAction_baseChange
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B) M x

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
  let := (realCCoeffHom f).f₁.toAlgebra
  refine (descentFrobenius_baseChange (Λ := Λ) f M (1 ⊗ₜ[(realC A).R₁] m)).trans ?_
  exact congrArg (fun t : (realC B).R₁ => t ⊗ₜ[(realC A).R₁]
    descentFrobeniusToFun (Λ := Λ) A M m) (map_one (frobeniusRingHom (Λ := Λ) (A := B)))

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
  let := (realCCoeffHom f).f₁.toAlgebra
  exact descentFrobenius_baseChange (Λ := Λ) f M (r ⊗ₜ[(realC A).R₁] m)

/-- The concrete descended action after coefficient base change agrees with
Frobenius on the coefficient-base-changed isocrystal. -/
lemma descendedAction_baseChange
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : baseChangeAlong (realCCoeffHom f).f₁ M.M) :
    (realFrobeniusRightAction (Λ := Λ) B).descendedAction
        (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B)
        (M.baseChange (realCCoeffHom f)) x =
      (((descentToIsocrystal (Λ := Λ) A).obj M).baseChange f).frobeniusEquiv x := by
  rw [descendedAction_apply_eq_descentFrobeniusToFun (Λ := Λ) B
    (M.baseChange (realCCoeffHom f)) x]
  exact descentFrobenius_baseChange (Λ := Λ) f M x

/-- Frobenius compatibility in the object types used by the two isocrystal
constructions. -/
lemma descentToIsocrystal_baseChange_frobenius
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A)
    (x : (((descentToIsocrystal (Λ := Λ) A).obj M).baseChange f).M) :
    ((descentToIsocrystal (Λ := Λ) B).obj
        (M.baseChange (realCCoeffHom f))).frobeniusEquiv x =
      (((descentToIsocrystal (Λ := Λ) A).obj M).baseChange f).frobeniusEquiv x := by
  exact descentFrobenius_baseChange (Λ := Λ) f M x

/-- Formation of the isocrystal commutes naturally with extension of coefficients. -/
noncomputable def descentToIsocrystalBaseChangeNatIso (f : A →+* B) :
    descentToIsocrystal (Λ := Λ) A ⋙ NovikovIsocrystal.baseChangeFunctor f ≅
      baseChangeFunctor (realCCoeffHom f) ⋙ descentToIsocrystal (Λ := Λ) B :=
  ((realFrobeniusExtendedRightActionHom (Λ := Λ) f).descendedActionBaseChangeNatIso
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    (realEffectiveSecondFace B) (realEffectiveSecondFaceEqualizer B)).symm

/-- Forming the isocrystal associated to descent data commutes, objectwise,
with extension of the coefficient ring. -/
noncomputable def descentToIsocrystalBaseChangeIso
    (f : A →+* B)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A) :
    ((descentToIsocrystal (Λ := Λ) A).obj M).baseChange f ≅
      (descentToIsocrystal (Λ := Λ) B).obj
        (M.baseChange (realCCoeffHom f)) :=
  (descentToIsocrystalBaseChangeNatIso (Λ := Λ) f).app M

end Novikov.Descent
