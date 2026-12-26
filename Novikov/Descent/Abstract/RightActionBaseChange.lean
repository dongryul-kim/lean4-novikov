module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (face comparisons)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.Descent.Abstract.RightAction
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension generators)
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (compatible automorphisms)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear action)
import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (underlying module)

/-!
# Right actions and base change

The descended action is characterized at level two, so it suffices to intertwine the
level-one and level-two actions. We compare the two actions on generators and use
injectivity of the second-face unit map.
-/

public section

open TensorProduct Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract.CosimplicialRing.RightAction

universe uM uC₁ uC₂ uC₃ uD₁ uD₂ uD₃

variable {C : CosimplicialRing.{uC₁, uC₂, uC₃}} {D : CosimplicialRing.{uD₁, uD₂, uD₃}}
  (a : RightAction C) (b : RightAction D) (F : CosimplicialRing.Hom C D)

/-- The first-face comparison intertwines the actions on the coefficient factors. -/
lemma action₁_baseChange (hσ₂ : RingEquivIntertwines a.σ₂ b.σ₂ F.f₂)
    (M : DescentDatum C) (y : π₁s D (baseChangeAlong F.f₁ M.M)) :
    F.pullbackBaseChangeπ₁ M.M
        (baseChangeSemilinearSelfEquiv D.π₁ b.σ₂ b.σ₂_fixes_π₁ (baseChangeAlong F.f₁ M.M) y) =
      baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂ (π₁s C M.M) (π₁s C M.M)
        (baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M)
        (F.pullbackBaseChangeπ₁ M.M y) := by
  let t := baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M
  let u := baseChangeSemilinearSelfEquiv D.π₁ b.σ₂ b.σ₂_fixes_π₁ (baseChangeAlong F.f₁ M.M)
  let v := baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂ (π₁s C M.M) (π₁s C M.M) t
  let p := F.pullbackBaseChangeπ₁ M.M
  suffices p.toLinearMap.comp u.toLinearMap = v.toLinearMap.comp p.toLinearMap from
    LinearMap.congr_fun this y
  refine baseChange_ext D.π₁ (M := baseChangeAlong F.f₁ M.M) fun x => ?_
  change p (u (baseChangeUnit D.π₁ x)) = v (p (baseChangeUnit D.π₁ x))
  let := F.f₁.toAlgebra
  let := D.π₁.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    simp only [p, u, v, t, baseChangeUnit_apply, baseChangeSemilinearSelfEquiv_tmul,
      CosimplicialRing.Hom.pullbackBaseChangeπ₁_tmul, baseChangeSemilinearMapEquiv_tmul,
      map_one, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, b.σ₂_fixes_π₁.apply]

/-- Conjugating the first-face comparison by the descent isomorphisms gives the
comparison on the second face. -/
lemma action₂_baseChange (hσ₂ : RingEquivIntertwines a.σ₂ b.σ₂ F.f₂)
    (M : DescentDatum C) (x : π₂s D (M.baseChange F).M) :
    F.pullbackBaseChangeπ₂ M.M (b.action₂ (M.baseChange F) x) =
      baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂ (π₂s C M.M) (π₂s C M.M)
        (a.action₂ M) (F.pullbackBaseChangeπ₂ M.M x) := by
  let T := baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M
  let U := baseChangeSemilinearSelfEquiv D.π₁ b.σ₂ b.σ₂_fixes_π₁ (baseChangeAlong F.f₁ M.M)
  have hφ (y : π₁s D (baseChangeAlong F.f₁ M.M)) :
      F.pullbackBaseChangeπ₂ M.M (F.baseChangeφ M y) =
        baseChangeMap F.f₂ M.φ.toLinearMap (F.pullbackBaseChangeπ₁ M.M y) := by
    simp only [CosimplicialRing.Hom.baseChangeφ, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    rfl
  have hcomm (z : π₁s C M.M) : a.action₂ M (M.φ z) = M.φ (T z) := by
    simp only [action₂, T, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  let V := baseChangeSemilinearMapEquiv F.f₂ a.σ₂ b.σ₂ hσ₂ (π₂s C M.M) (π₂s C M.M) (a.action₂ M)
  let y := (F.baseChangeφ M).symm x
  change F.pullbackBaseChangeπ₂ M.M (F.baseChangeφ M (U y)) = V (F.pullbackBaseChangeπ₂ M.M x)
  rw [hφ, action₁_baseChange a b F hσ₂]
  refine (baseChangeSemilinearMapEquiv_baseChangeMap F.f₂ a.σ₂ b.σ₂ hσ₂ T
    (a.action₂ M) M.φ M.φ hcomm (F.pullbackBaseChangeπ₁ M.M y)).symm.trans ?_
  exact congrArg V ((hφ y).symm.trans
    (congrArg (F.pullbackBaseChangeπ₂ M.M) ((F.baseChangeφ M).apply_symm_apply x)))

/-- Descended actions commute with scalar extension along a cosimplicial-ring
morphism intertwining `σ₁` and `σ₂`. No level-three intertwining is required. -/
theorem descendedAction_baseChange
    (hσ₁ : RingEquivIntertwines a.σ₁ b.σ₁ F.f₁)
    (hσ₂ : RingEquivIntertwines a.σ₂ b.σ₂ F.f₂)
    (hC : EffectiveSecondFace.{uM, uC₁, uC₂, uC₃} C)
    (hEqC : EffectiveSecondFaceEqualizer.{uM, uC₁, uC₂, uC₃} C hC)
    (hD : EffectiveSecondFace.{max uD₁ uM, uD₁, uD₂, uD₃} D)
    (hEqD : EffectiveSecondFaceEqualizer.{max uD₁ uM, uD₁, uD₂, uD₃} D hD)
    (M : DescentDatum.{uM, uC₁, uC₂, uC₃} C) (x : (M.baseChange F).M) :
    b.descendedAction hD hEqD (M.baseChange F) x =
      baseChangeSemilinearMapEquiv F.f₁ a.σ₁ b.σ₁ hσ₁ M.M M.M (a.descendedAction hC hEqC M) x := by
  let T := baseChangeSemilinearMapEquiv F.f₁ a.σ₁ b.σ₁ hσ₁ M.M M.M (a.descendedAction hC hEqC M)
  suffices h : (b.descendedAction hD hEqD (M.baseChange F)).toLinearMap = T.toLinearMap from
    LinearMap.congr_fun h x
  refine baseChange_ext F.f₁ (M := M.M) fun m => ?_
  change b.descendedAction hD hEqD (M.baseChange F) (baseChangeUnit F.f₁ m) = T _
  apply hD.oneTmul_injective (M.baseChange F).M
  refine (b.descendedAction_spec hD hEqD (M.baseChange F) (baseChangeUnit F.f₁ m)).symm.trans ?_
  apply (F.pullbackBaseChangeπ₂ M.M).injective
  refine (action₂_baseChange a b F hσ₂ M _).trans ?_
  have hspec := a.descendedAction_spec hC hEqC M m
  simp only [secondFaceUnit_apply] at hspec
  let := D.π₂.toAlgebra
  dsimp +instances only [DescentDatum.baseChange, FiniteProjectiveModule.baseChange]
  simp only [secondFaceUnit_apply, T, baseChangeUnit_apply,
    CosimplicialRing.Hom.pullbackBaseChangeπ₂_tmul, baseChangeSemilinearMapEquiv_tmul, one_smul,
    map_one, hspec]

end Novikov.Descent.Abstract.CosimplicialRing.RightAction
