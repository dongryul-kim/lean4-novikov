module

public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (scalar extension)
public import Novikov.Descent.Abstract.Constant -- shake: keep (constant descent)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (augmented morphisms)
public import Novikov.Descent.Abstract.Effectiveness -- shake: keep (effectiveness hypotheses)
public import Novikov.Descent.Abstract.RightAction -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.RightActionBaseChange -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Abstract.BaseChange -- shake: keep (semilinear base change)
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (semilinear isomorphisms)
public import Novikov.Isocrystal.Abstract.Constant
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (generators)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear action)
public import Mathlib.CategoryTheory.NatIso
import Mathlib.Tactic.Simps.Basic

/-!
# Extended right actions and constant compatibility

An extended right action is a right action on an extended cosimplicial ring
whose level-one automorphism fixes the image of the augmentation `π₀`.  Its
level-one data package into an `ExtendedRingWithAut`, so the constant
semilinear-module functor applies with the action `s ⊗ p ↦ σ₁(s) ⊗ p`.  The
central theorem identifies the descended action on a constant descent datum
with that canonical constant action, and the objectwise and natural
isomorphisms express `DescentDatum.constantFunctor E ⋙ descendedActionFunctor ≅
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
is `E.π₀`. -/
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

section Morphisms

variable {E : ExtendedCosimplicialRing.{uE₀, uE₃, uE₂, uE₁}}
  {D : ExtendedCosimplicialRing.{uD₀, uD₃, uD₂, uD₁}}

/-- An extended cosimplicial-ring map preserves right actions when it
intertwines all three levelwise automorphisms. -/
structure Hom (a : RightAction E) (b : RightAction D)
    (F : ExtendedCosimplicialRing.Hom E D) : Prop where
  /-- Intertwining at level one. -/
  σ₁_intertwines_f₁ : RingEquivIntertwines a.σ₁ b.σ₁ F.f₁
  /-- Intertwining at level two. -/
  σ₂_intertwines_f₂ : RingEquivIntertwines a.σ₂ b.σ₂ F.f₂
  /-- Intertwining at level three. -/
  σ₃_intertwines_f₃ : RingEquivIntertwines a.σ₃ b.σ₃ F.f₃

/-- The level-one part of an action-preserving extended map is a morphism of
rings with automorphism. -/
noncomputable def toRingWithAutHom (a : RightAction E) (b : RightAction D)
    (F : ExtendedCosimplicialRing.Hom E D) (h : Hom a b F) :
    RingWithAut.Hom a.toRingWithAut b.toRingWithAut :=
  { toRingHom := F.f₁
    intertwines := h.σ₁_intertwines_f₁ }

/-- The full action-preserving extended map induces the corresponding
`ExtendedRingWithAut.Hom`, including the level-zero compatibility. -/
noncomputable def toExtendedRingWithAutHom (a : RightAction E) (b : RightAction D)
    (F : ExtendedCosimplicialRing.Hom E D) (h : Hom a b F) :
    ExtendedRingWithAut.Hom a.toExtendedRingWithAut b.toExtendedRingWithAut :=
  { toRingWithAutHom := toRingWithAutHom a b F h
    toRingHom₀ := F.f₀
    comm_ι := F.comm_π₀ }

/-- The identity extended map preserves every extended right action. -/
theorem Hom.id (a : RightAction E) :
    Hom a a (ExtendedCosimplicialRing.Hom.id E) where
  σ₁_intertwines_f₁ := RingEquivIntertwines.id a.σ₁
  σ₂_intertwines_f₂ := RingEquivIntertwines.id a.σ₂
  σ₃_intertwines_f₃ := RingEquivIntertwines.id a.σ₃

/-- Action-preserving extended maps are closed under composition. -/
theorem Hom.comp
    {H : ExtendedCosimplicialRing.{uH₀, uH₃, uH₂, uH₁}}
    {a : RightAction E} {b : RightAction D} {c : RightAction H}
    {F : ExtendedCosimplicialRing.Hom E D}
    {G : ExtendedCosimplicialRing.Hom D H}
    (hg : Hom b c G) (hf : Hom a b F) :
    Hom a c (G.comp F) where
  σ₁_intertwines_f₁ := by
    rw [ExtendedCosimplicialRing.Hom.comp_f₁]
    exact hg.σ₁_intertwines_f₁.comp hf.σ₁_intertwines_f₁
  σ₂_intertwines_f₂ := by
    rw [ExtendedCosimplicialRing.Hom.comp_f₂]
    exact hg.σ₂_intertwines_f₂.comp hf.σ₂_intertwines_f₂
  σ₃_intertwines_f₃ := by
    rw [ExtendedCosimplicialRing.Hom.comp_f₃]
    exact hg.σ₃_intertwines_f₃.comp hf.σ₃_intertwines_f₃

variable {a : RightAction E} {b : RightAction D} {F : E.Hom D} (h : Hom a b F)

/-- Scalar extension of a semilinear equivalence along an action-preserving map. -/
noncomputable def Hom.baseChangeSemilinearMapEquiv
    (M : Type uM) [AddCommGroup M] [Module E.R₁ M]
    (N : Type uN) [AddCommGroup N] [Module E.R₁ N]
    (φ : M ≃ₛₗ[a.σ₁.toRingHom] N) :
    baseChangeAlong F.f₁ M ≃ₛₗ[b.σ₁.toRingHom] baseChangeAlong F.f₁ N :=
  Novikov.LinearAlgebra.baseChangeSemilinearMapEquiv F.f₁ a.σ₁ b.σ₁
    h.σ₁_intertwines_f₁ M N φ

@[simp]
lemma Hom.baseChangeSemilinearMapEquiv_tmul
    (M : Type uM) [AddCommGroup M] [Module E.R₁ M]
    (N : Type uN) [AddCommGroup N] [Module E.R₁ N]
    (φ : M ≃ₛₗ[a.σ₁.toRingHom] N) (s : D.R₁) (m : M) :
    h.baseChangeSemilinearMapEquiv M N φ
      (letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra; s ⊗ₜ[E.R₁] m) =
      (letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra;
       b.σ₁ s ⊗ₜ[E.R₁] φ m) := by
  exact Novikov.LinearAlgebra.baseChangeSemilinearMapEquiv_tmul
    F.f₁ a.σ₁ b.σ₁ h.σ₁_intertwines_f₁ M N φ s m

variable (hE : E.EffectiveSecondFace.{uM}) (hEqE : E.EffectiveSecondFaceEqualizer hE)
  (hD : D.EffectiveSecondFace.{max uD₁ uM}) (hEqD : D.EffectiveSecondFaceEqualizer hD)

/-- An action-preserving extended morphism intertwines descended actions. -/
theorem Hom.descendedAction_baseChange
    (M : DescentDatum.{uM, uE₁, uE₂, uE₃} E.toCosimplicialRing)
    (x : (M.baseChange F.toCosimplicialRingHom).M) :
    b.toRightAction.descendedAction hD hEqD (M.baseChange F.toCosimplicialRingHom) x =
      h.baseChangeSemilinearMapEquiv M.M M.M (a.toRightAction.descendedAction hE hEqE M) x := by
  exact CosimplicialRing.RightAction.descendedAction_baseChange
    a.toRightAction b.toRightAction F.toCosimplicialRingHom
    h.σ₁_intertwines_f₁ h.σ₂_intertwines_f₂ hE hEqE hD hEqD M x

/-- Descending the action before or after scalar extension gives naturally isomorphic
semilinear modules. The comparison is the identity on the common tensor carrier. -/
@[simps! hom_app inv_app]
noncomputable def Hom.descendedActionBaseChangeNatIso :
    baseChangeFunctor F.toCosimplicialRingHom ⋙ b.descendedActionFunctor hD hEqD ≅
      a.descendedActionFunctor hE hEqE ⋙
        SemilinearModule.baseChangeFunctor (a.toRingWithAutHom b F h) := by
  refine NatIso.ofComponents (fun M => ?_) (fun f => ?_)
  · exact SemilinearModule.isoOfLinearEquiv
      (LinearEquiv.refl D.R₁ (M.baseChange F.toCosimplicialRingHom).M)
      fun x => (h.descendedAction_baseChange hE hEqE hD hEqD M x).symm
  · exact SemilinearModule.Hom.ext fun _ => rfl

end Morphisms

variable (h : E.EffectiveSecondFace.{max u u₁}) (hEq : E.EffectiveSecondFaceEqualizer h)

/-- The descended action on a constant descent datum agrees with the canonical
constant semilinear action `s ⊗ p ↦ σ₁(s) ⊗ p`. -/
theorem descendedAction_constant (M : Type u) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    a.toRightAction.descendedAction h hEq (DescentDatum.constant E M) =
      baseChangeSemilinearSelfEquiv E.π₀ a.σ₁ a.σ₁_fixes_π₀ M := by
  let X := DescentDatum.constant E M
  apply LinearEquiv.toLinearMap_injective
  refine baseChange_ext E.π₀ (M := M) fun m => ?_
  change a.descendedAction h hEq X (baseChangeUnit E.π₀ m) =
    baseChangeSemilinearSelfEquiv E.π₀ a.σ₁ a.σ₁_fixes_π₀ M (baseChangeUnit E.π₀ m)
  rw [baseChangeUnit_apply, baseChangeSemilinearSelfEquiv_tmul, map_one]
  exact a.descendedAction_of_mem_fixedSections h hEq X (DescentDatum.constant_delta_unit E M m)

/-- On a constant generator only the level-two coefficient moves. -/
theorem constantDescent_action₂_tmul
    (a : CosimplicialRing.RightAction E.toCosimplicialRing)
    (M : Type u) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (r : E.R₂) (m : M) :
    a.action₂ (DescentDatum.constant E M)
        (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
         letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
         r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       a.σ₂ r ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  let := E.π₂.toAlgebra
  let X := DescentDatum.constant E M
  have hδ := DescentDatum.constant_delta_unit E M m
  have h := (congrArg (a.action₂ X) hδ.symm).trans ((a.action₂_delta X _).trans hδ)
  let x := baseChangeUnit E.π₀ m
  refine (congrArg (a.action₂ X) (tmul_eq_smul_one_tmul (R := E.R₁) r x)).trans ?_
  refine (map_smulₛₗ (a.action₂ X) r (baseChangeUnit E.π₂ x)).trans ?_
  exact (congrArg (a.σ₂ r • ·) h).trans (tmul_eq_smul_one_tmul (R := E.R₁) (a.σ₂ r) x).symm

/-- The descended object of a constant descent datum is isomorphic to the
constant semilinear module: both carry the carrier `E.R₁ ⊗[E.R₀] P.M` and the
canonical `σ₁`-semilinear action. -/
noncomputable def constantDescentSemilinearIso (P : FiniteProjectiveModule.{u₀, u} E.R₀) :
    (a.toRightAction.descendedActionFunctor h hEq).obj (DescentDatum.constant E P.M) ≅
      constantSemilinearModule a.toExtendedRingWithAut P :=
  SemilinearModule.isoOfLinearEquiv (LinearEquiv.refl E.R₁ (DescentDatum.constant E P.M).M)
    fun x => (LinearEquiv.ext_iff.mp (descendedAction_constant E a h hEq P.M) x).symm

/-- Natural version of `constantDescentSemilinearIso`:
`DescentDatum.constantFunctor E ⋙ descendedActionFunctor ≅
constantSemilinearModuleFunctor E`. -/
noncomputable def constantDescentSemilinearNatIso :
    (DescentDatum.constantFunctor E :
      FiniteProjectiveModule.{u₀, u} E.R₀ ⥤
        DescentDatum.{max u u₁, u₁, u₂, u₃} E.toCosimplicialRing) ⋙
        a.toRightAction.descendedActionFunctor h hEq ≅
      constantSemilinearModuleFunctor a.toExtendedRingWithAut :=
  NatIso.ofComponents (constantDescentSemilinearIso E a h hEq)
    (fun _ => SemilinearModule.Hom.ext fun _ => rfl)

/-- The forward constant comparison is the identity on the common tensor
carrier. -/
lemma constantDescentSemilinearIso_hom_apply (P : FiniteProjectiveModule.{u₀, u} E.R₀)
    (x : ((a.toRightAction.descendedActionFunctor h hEq).obj
      (DescentDatum.constant E P.M)).M) :
    (constantDescentSemilinearIso E a h hEq P).hom.toLinearMap x = x :=
  rfl

/-- The inverse constant comparison is the identity on the common tensor
carrier. -/
lemma constantDescentSemilinearIso_inv_apply (P : FiniteProjectiveModule.{u₀, u} E.R₀)
    (x : (constantSemilinearModule a.toExtendedRingWithAut P).M) :
    (constantDescentSemilinearIso E a h hEq P).inv.toLinearMap x = x :=
  rfl

/-- Naturality of the forward constant comparison, in application form. -/
lemma constantDescentSemilinearNatIso_hom_naturality
    {P Q : FiniteProjectiveModule.{u₀, u} E.R₀} (f : P ⟶ Q) :
    (constantDescentSemilinearNatIso E a h hEq).hom.app P ≫
        (constantSemilinearModuleFunctor a.toExtendedRingWithAut).map f =
      ((DescentDatum.constantFunctor E) ⋙
        a.toRightAction.descendedActionFunctor h hEq).map f ≫
      (constantDescentSemilinearNatIso E a h hEq).hom.app Q := by
  exact (constantDescentSemilinearNatIso E a h hEq).hom.naturality f

/-- Naturality of the inverse constant comparison, in application form. -/
lemma constantDescentSemilinearNatIso_inv_naturality
    {P Q : FiniteProjectiveModule.{u₀, u} E.R₀} (f : P ⟶ Q) :
    (constantDescentSemilinearNatIso E a h hEq).inv.app P ≫
        (DescentDatum.constantFunctor E ⋙
          a.toRightAction.descendedActionFunctor h hEq).map f =
      (constantSemilinearModuleFunctor a.toExtendedRingWithAut).map f ≫
        (constantDescentSemilinearNatIso E a h hEq).inv.app Q := by
  exact (constantDescentSemilinearNatIso E a h hEq).inv.naturality f

end ExtendedCosimplicialRing.RightAction

end Novikov.Descent.Abstract
