module

public import Novikov.Descent.Abstract.Constant -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.ConstantBaseChange.RingHom
public import Novikov.Descent.Abstract.RightAction -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.RightActionBaseChange -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Abstract.Constant

/-!
# Extended right actions and constant compatibility

An extended right action is a right action on an extended cosimplicial ring
whose level-one automorphism fixes the image of the augmentation `π₀`.  Its
level-one data package into an `ExtendedRingWithAut`, so SM1's constant
semilinear-module functor applies with the action `s ⊗ p ↦ σ₁(s) ⊗ p`.  The
central theorem identifies the descended action on a constant descent datum
with that canonical constant action, and the objectwise and natural
isomorphisms express `constantDescentDatumFunctor E ⋙ descendedActionFunctor ≅
constantSemilinearModuleFunctor E`; the canonical second-face unit map makes
this comparison intrinsic to the effectiveness interface.
-/

@[expose] public section

namespace Novikov.Descent.Abstract

open CategoryTheory TensorProduct Novikov.LinearAlgebra
open Novikov.Isocrystal.Abstract

/-- An extended right action: a right action on an extended cosimplicial ring
whose level-one automorphism fixes the image of the augmentation `π₀`. -/
structure ExtendedCosimplicialRing.RightAction (E : ExtendedCosimplicialRing)
    extends CosimplicialRing.RightAction E.toCosimplicialRing where
  /-- `σ₁` fixes the image of the augmentation `π₀`. -/
  σ₁_fixes_π₀ : RingEquivFixes σ₁ E.π₀

namespace ExtendedCosimplicialRing.RightAction

universe u u₀ u₁ u₂ u₃
universe uE₀ uE₁ uE₂ uE₃ uD₀ uD₁ uD₂ uD₃ uH₀ uH₁ uH₂ uH₃ uM uN

variable (E : ExtendedCosimplicialRing.{u₀, u₃, u₂, u₁}) (a : RightAction E)

/-- The extended ring-with-automorphism data at level one: the main ring is
`E.R₁`, the automorphism is `σ₁`, the base ring is `E.R₀`, and the extension
is `E.π₀`.  SM1's constant semilinear-module functor applies to this data. -/
abbrev toExtendedRingWithAut : ExtendedRingWithAut where
  R := E.R₁
  σ := a.σ₁
  R₀ := E.R₀
  ι := E.π₀
  fixes := a.σ₁_fixes_π₀

/-- The level-one `RingWithAut` of the extended action agrees with the plain
right action's. -/
lemma toRingWithAut_eq :
    a.toRightAction.toRingWithAut = a.toExtendedRingWithAut.toRingWithAut := by
  rfl

/-- An extended cosimplicial-ring map preserves right actions when it
intertwines all three levelwise automorphisms. -/
structure Hom
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (a : RightAction E) (b : RightAction D)
    (F : ExtendedCosimplicialRingHom E D) : Prop where
  /-- Intertwining at level one. -/
  σ₁_intertwines_f₁ : RingEquivIntertwines a.σ₁ b.σ₁ F.f₁
  /-- Intertwining at level two. -/
  σ₂_intertwines_f₂ : RingEquivIntertwines a.σ₂ b.σ₂ F.f₂
  /-- Intertwining at level three. -/
  σ₃_intertwines_f₃ : RingEquivIntertwines a.σ₃ b.σ₃ F.f₃

/-- The level-one part of an action-preserving extended map is a morphism of
rings with automorphism. -/
noncomputable def toRingWithAutHom
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (a : RightAction E) (b : RightAction D)
    (F : ExtendedCosimplicialRingHom E D) (h : Hom a b F) :
    RingWithAut.Hom a.toRingWithAut b.toRingWithAut :=
  { toRingHom := F.f₁
    intertwines := h.σ₁_intertwines_f₁ }

/-- The full action-preserving extended map induces the corresponding
`ExtendedRingWithAut.Hom`, including the level-zero compatibility. -/
noncomputable def toExtendedRingWithAutHom
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    (a : RightAction E) (b : RightAction D)
    (F : ExtendedCosimplicialRingHom E D) (h : Hom a b F) :
    ExtendedRingWithAut.Hom a.toExtendedRingWithAut b.toExtendedRingWithAut :=
  { toRingWithAutHom := toRingWithAutHom a b F h
    toRingHom₀ := F.f₀
    comm_ι := by
      exact F.comm_π₀ }

/-- The identity extended map preserves every extended right action. -/
theorem Hom.id
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    (a : RightAction E) :
    Hom a a (ExtendedCosimplicialRingHom.id E) where
  σ₁_intertwines_f₁ := RingEquivIntertwines.id a.σ₁
  σ₂_intertwines_f₂ := RingEquivIntertwines.id a.σ₂
  σ₃_intertwines_f₃ := RingEquivIntertwines.id a.σ₃

/-- Action-preserving extended maps are closed under composition. -/
theorem Hom.comp
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    {H : ExtendedCosimplicialRing.{uH₀, uH₃, uH₂, uH₁}}
    {a : RightAction E} {b : RightAction D} {c : RightAction H}
    {F : ExtendedCosimplicialRingHom E D}
    {G : ExtendedCosimplicialRingHom D H}
    (hg : Hom b c G) (hf : Hom a b F) :
    Hom a c (G.comp F) where
  σ₁_intertwines_f₁ := by
    rw [ExtendedCosimplicialRingHom.comp_f₁]
    exact hg.σ₁_intertwines_f₁.comp hf.σ₁_intertwines_f₁
  σ₂_intertwines_f₂ := by
    rw [ExtendedCosimplicialRingHom.comp_f₂]
    exact hg.σ₂_intertwines_f₂.comp hf.σ₂_intertwines_f₂
  σ₃_intertwines_f₃ := by
    rw [ExtendedCosimplicialRingHom.comp_f₃]
    exact hg.σ₃_intertwines_f₃.comp hf.σ₃_intertwines_f₃

/-- Scalar extension of a semilinear equivalence along an action-preserving
extended morphism.  This is the SM1 map underlying the descended-action
base-change comparison. -/
noncomputable def Hom.baseChangeSemilinearMapEquiv
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    {a : RightAction E} {b : RightAction D}
    {F : ExtendedCosimplicialRingHom E D} (h : Hom a b F)
    (M : Type uM) [AddCommGroup M] [Module E.R₁ M]
    (N : Type uN) [AddCommGroup N] [Module E.R₁ N]
    (φ : M ≃ₛₗ[a.σ₁.toRingHom] N) :
    baseChangeAlong F.f₁ M ≃ₛₗ[b.σ₁.toRingHom] baseChangeAlong F.f₁ N :=
  Novikov.LinearAlgebra.baseChangeSemilinearMapEquiv F.f₁ a.σ₁ b.σ₁
    h.σ₁_intertwines_f₁ M N φ

@[simp]
lemma Hom.baseChangeSemilinearMapEquiv_tmul
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    {a : RightAction E} {b : RightAction D}
    {F : ExtendedCosimplicialRingHom E D} (h : Hom a b F)
    (M : Type uM) [AddCommGroup M] [Module E.R₁ M]
    (N : Type uN) [AddCommGroup N] [Module E.R₁ N]
    (φ : M ≃ₛₗ[a.σ₁.toRingHom] N) (s : D.R₁) (m : M) :
    h.baseChangeSemilinearMapEquiv M N φ
      (letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra; s ⊗ₜ[E.R₁] m) =
      (letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra;
       b.σ₁ s ⊗ₜ[E.R₁] φ m) := by
  exact Novikov.LinearAlgebra.baseChangeSemilinearMapEquiv_tmul
    F.f₁ a.σ₁ b.σ₁ h.σ₁_intertwines_f₁ M N φ s m

/-- An action-preserving extended morphism intertwines descended actions after
transporting the base-changed descent datum to the canonical tensor carrier. -/
theorem Hom.descendedAction_baseChange
    {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
    {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}
    {a : RightAction E} {b : RightAction D}
    {F : ExtendedCosimplicialRingHom E D}
    (h : Hom a b F)
    (hE : CosimplicialRing.EffectiveSecondFace.{uM, uE₁, uE₂, uE₃}
      E.toCosimplicialRing)
    (hEqE : CosimplicialRing.EffectiveSecondFaceEqualizer.{uM, uE₁, uE₂, uE₃}
      E.toCosimplicialRing hE)
    (hD : CosimplicialRing.EffectiveSecondFace.{max uD₁ uM, uD₁, uD₂, uD₃}
      D.toCosimplicialRing)
    (hEqD : CosimplicialRing.EffectiveSecondFaceEqualizer.{max uD₁ uM, uD₁, uD₂, uD₃}
      D.toCosimplicialRing hD)
    (M : DescentDatum.{uM, uE₁, uE₂, uE₃} E.toCosimplicialRing)
    (x : (M.baseChange F.toCosimplicialRingHom).M) :
    DescentDatum.baseChangeCarrierEquiv F.toCosimplicialRingHom M
        (b.toRightAction.descendedAction hD hEqD
          (M.baseChange F.toCosimplicialRingHom) x) =
      h.baseChangeSemilinearMapEquiv M.M M.M
        (a.toRightAction.descendedAction hE hEqE M)
        (DescentDatum.baseChangeCarrierEquiv F.toCosimplicialRingHom M x) := by
  exact CosimplicialRing.RightAction.descendedAction_baseChange
    a.toRightAction b.toRightAction F.toCosimplicialRingHom
    h.σ₁_intertwines_f₁ h.σ₂_intertwines_f₂ hE hEqE hD hEqD M x

/-- The descended action on a constant descent datum agrees with the canonical
constant semilinear action `s ⊗ p ↦ σ₁(s) ⊗ p`. -/
theorem descendedAction_constant
    (h : CosimplicialRing.EffectiveSecondFace.{max u u₁} E.toCosimplicialRing)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer E.toCosimplicialRing h)
    (M : Type u) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    a.toRightAction.descendedAction h hEq (constantDescentDatum E M) =
      baseChangeSemilinearSelfEquiv E.π₀ a.σ₁ a.σ₁_fixes_π₀ M := by
  let Mdd := constantDescentDatum E M
  let c := baseChangeSemilinearSelfEquiv E.π₀ a.σ₁ a.σ₁_fixes_π₀ M
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
      change a.descendedAction h hEq Mdd
          ((letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; r ⊗ₜ[E.R₀] m)) =
        (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; a.σ₁ r ⊗ₜ[E.R₀] m)
      have hsmul : (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; r ⊗ₜ[E.R₀] m) =
          r • (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m) := by
        change (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; r ⊗ₜ[E.R₀] m) =
          (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (r • (1 : E.R₁)) ⊗ₜ[E.R₀] m)
        congr 1
        rw [Algebra.smul_def]
        simp
      have hsmul' : (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; a.σ₁ r ⊗ₜ[E.R₀] m) =
          a.σ₁ r • (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m) := by
        change (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; a.σ₁ r ⊗ₜ[E.R₀] m) =
          (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (a.σ₁ r • (1 : E.R₁)) ⊗ₜ[E.R₀] m)
        congr 1
        rw [Algebra.smul_def]
        simp
      have hgen : a.descendedAction h hEq Mdd
          (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m) =
          (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m) := by
        apply h.oneTmul_injective Mdd.M
        have hspec : h.oneTmul Mdd.M (a.descendedAction h hEq Mdd
            (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m)) =
            a.action₂ Mdd (h.oneTmul Mdd.M
              (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
          change h.oneTmul Mdd.M (a.descendedActionToFun h hEq Mdd
              (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m)) =
            a.action₂ Mdd (h.oneTmul Mdd.M
              (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m))
          exact (a.descendedActionToFun_spec h hEq Mdd
            (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; (1 : E.R₁) ⊗ₜ[E.R₀] m)).symm
        exact hspec.trans
          (constantDescentDatum_conj_apply_unit E a.σ₂ a.σ₂_fixes_π₁ M m)
      rw [hsmul]
      let z : Mdd.M :=
        letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        (1 : E.R₁) ⊗ₜ[E.R₀] m
      have hmap := map_smulₛₗ (a.descendedAction h hEq Mdd) r z
      exact hmap.trans ((congrArg (fun t : Mdd.M => a.σ₁ r • t) hgen).trans hsmul'.symm)
  | add x y hx hy =>
      exact ((a.descendedAction h hEq Mdd).map_add x y).trans
        ((congrArg₂ HAdd.hAdd hx hy).trans (c.map_add x y).symm)

/-- Arbitrary-pure-tensor form of `constantDescentDatum_conj_apply_unit`: the
conjugated level-two action on a constant descent datum acts on the tensor
coefficient. -/
theorem constantDescent_action₂_tmul
    (a : CosimplicialRing.RightAction E.toCosimplicialRing)
    (M : Type u) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (r : E.R₂) (m : M) :
    a.action₂ (constantDescentDatum E M)
        (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
         letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
         r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       a.σ₂ r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  let Mdd := constantDescentDatum E M
  have hsmul : (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
        r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) =
      r • (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
        (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
    change (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
        r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (r • (1 : E.R₂)) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))
    congr 1
    rw [Algebra.smul_def]
    simp
  have hsmul' : (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
        a.σ₂ r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) =
      a.σ₂ r • (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
        (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
    change (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
        a.σ₂ r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (a.σ₂ r • (1 : E.R₂)) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))
    congr 1
    rw [Algebra.smul_def]
    simp
  let z : π₂s E.toCosimplicialRing Mdd.M :=
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
    (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)
  have hmap := map_smulₛₗ (a.action₂ Mdd) r z
  have hfixed := constantDescentDatum_conj_apply_unit E a.σ₂ a.σ₂_fixes_π₁ M m
  exact (congrArg (a.action₂ Mdd) hsmul).trans
    (hmap.trans ((congrArg (fun t : π₂s E.toCosimplicialRing Mdd.M => a.σ₂ r • t)
      hfixed).trans hsmul'.symm))

/-- The descended object of a constant descent datum is isomorphic to the
constant semilinear module: both carry the carrier `E.R₁ ⊗[E.R₀] P.M` and the
canonical `σ₁`-semilinear action. -/
noncomputable def constantDescentSemilinearIso
    (h : CosimplicialRing.EffectiveSecondFace.{max u u₁} E.toCosimplicialRing)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer E.toCosimplicialRing h)
    (P : FiniteProjectiveModule.{u₀, u} E.R₀) :
    (a.toRightAction.descendedActionFunctor h hEq).obj (constantDescentDatum E P.M) ≅
      constantSemilinearModule a.toExtendedRingWithAut P :=
  { hom :=
      { toLinearMap := LinearMap.id (R := E.R₁) (M := (constantDescentDatum E P.M).M)
        commute := by
          intro x
          change (constantSemilinearModule a.toExtendedRingWithAut P).semilinearAut x =
            (a.toRightAction.descendedAction h hEq (constantDescentDatum E P.M)) x
          exact (LinearEquiv.ext_iff.mp
            (descendedAction_constant E a h hEq P.M) x).symm }
    inv :=
      { toLinearMap := LinearMap.id (R := E.R₁) (M := (constantDescentDatum E P.M).M)
        commute := by
          intro x
          change (a.toRightAction.descendedAction h hEq (constantDescentDatum E P.M)) x =
            (constantSemilinearModule a.toExtendedRingWithAut P).semilinearAut x
          exact LinearEquiv.ext_iff.mp
            (descendedAction_constant E a h hEq P.M) x }
    hom_inv_id := by
      apply SemilinearModule.hom_ext
      rfl
    inv_hom_id := by
      apply SemilinearModule.hom_ext
      rfl }

/-- Natural version of `constantDescentSemilinearIso`:
`constantDescentDatumFunctor E ⋙ descendedActionFunctor ≅
constantSemilinearModuleFunctor E`. -/
noncomputable def constantDescentSemilinearNatIso
    (h : CosimplicialRing.EffectiveSecondFace.{max u u₁} E.toCosimplicialRing)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer E.toCosimplicialRing h) :
    (constantDescentDatumFunctor E :
      FiniteProjectiveModule.{u₀, u} E.R₀ ⥤
        DescentDatum.{max u u₁, u₁, u₂, u₃} E.toCosimplicialRing) ⋙
        a.toRightAction.descendedActionFunctor h hEq ≅
      constantSemilinearModuleFunctor a.toExtendedRingWithAut :=
  NatIso.ofComponents (fun P => constantDescentSemilinearIso E a h hEq P) (by
    intro P Q f
    apply SemilinearModule.Hom.ext
    intro x
    rfl)

/-- The forward constant comparison is the identity on the common tensor
carrier. -/
lemma constantDescentSemilinearIso_hom_apply
    (h : CosimplicialRing.EffectiveSecondFace.{max u u₁} E.toCosimplicialRing)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer E.toCosimplicialRing h)
    (P : FiniteProjectiveModule.{u₀, u} E.R₀)
    (x : ((a.toRightAction.descendedActionFunctor h hEq).obj
      (constantDescentDatum E P.M)).M) :
    (constantDescentSemilinearIso E a h hEq P).hom.toLinearMap x = x :=
  rfl

/-- The inverse constant comparison is the identity on the common tensor
carrier. -/
lemma constantDescentSemilinearIso_inv_apply
    (h : CosimplicialRing.EffectiveSecondFace.{max u u₁} E.toCosimplicialRing)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer E.toCosimplicialRing h)
    (P : FiniteProjectiveModule.{u₀, u} E.R₀)
    (x : (constantSemilinearModule a.toExtendedRingWithAut P).M) :
    (constantDescentSemilinearIso E a h hEq P).inv.toLinearMap x = x :=
  rfl

/-- Naturality of the forward constant comparison, in application form. -/
lemma constantDescentSemilinearNatIso_hom_naturality
    (h : CosimplicialRing.EffectiveSecondFace.{max u u₁} E.toCosimplicialRing)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer E.toCosimplicialRing h)
    {P Q : FiniteProjectiveModule.{u₀, u} E.R₀} (f : P ⟶ Q) :
    (constantDescentSemilinearNatIso E a h hEq).hom.app P ≫
        (constantSemilinearModuleFunctor a.toExtendedRingWithAut).map f =
      ((constantDescentDatumFunctor E) ⋙
        a.toRightAction.descendedActionFunctor h hEq).map f ≫
      (constantDescentSemilinearNatIso E a h hEq).hom.app Q := by
  exact (constantDescentSemilinearNatIso E a h hEq).hom.naturality f

/-- Naturality of the inverse constant comparison, in application form. -/
lemma constantDescentSemilinearNatIso_inv_naturality
    (h : CosimplicialRing.EffectiveSecondFace.{max u u₁} E.toCosimplicialRing)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer E.toCosimplicialRing h)
    {P Q : FiniteProjectiveModule.{u₀, u} E.R₀} (f : P ⟶ Q) :
    (constantDescentSemilinearNatIso E a h hEq).inv.app P ≫
        (constantDescentDatumFunctor E ⋙
          a.toRightAction.descendedActionFunctor h hEq).map f =
      (constantSemilinearModuleFunctor a.toExtendedRingWithAut).map f ≫
        (constantDescentSemilinearNatIso E a h hEq).inv.app Q := by
  exact (constantDescentSemilinearNatIso E a h hEq).inv.naturality f

end ExtendedCosimplicialRing.RightAction

end Novikov.Descent.Abstract
