module

public import Novikov.Descent.Abstract.Basic -- shake: keep (generator criterion)
public import Novikov.Descent.Abstract.Category -- shake: keep (descent morphisms)
public import Novikov.Descent.Abstract.Effectiveness -- shake: keep (second-face unit)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Abstract.RightAction
public import Novikov.Descent.Abstract.Semilinear -- shake: keep (recovery square)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (generators)
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Recovering morphisms from a descended action

An underlying map that preserves the range of `delta` after extension along the second
face intertwines the bottom maps of the recovery diagram. Evaluating this identity on
unit tensors recovers the descent square. For an equivariant map it suffices that the
level-two fixed points of the target lie in the range of `delta`.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

variable {C : CosimplicialRing}

namespace DescentDatum

variable {M N : DescentDatum C} (f : M.M →ₗ[C.R₁] N.M)

/-- Intertwining the bottom maps can be checked on the image of `delta`. -/
lemma recoverBottomMap_naturality_of_mem_range_delta
    (hr : ∀ m, baseChangeMap C.π₂ f (M.delta m) ∈ Set.range N.delta) :
    N.recoverBottomMap.comp (baseChangeMap C.π₂ f) =
      (baseChangeMap C.ρ₃ f).comp M.recoverBottomMap := by
  refine M.ext_of_delta fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← M.π₁₃Star_delta, ← C.π₁₃Star_baseChangeMap]
  obtain ⟨n, hn⟩ := hr m
  rw [← hn, N.π₁₃Star_delta]

/-- If the second pullback preserves the range of `delta`, injectivity of the two
inclusions on the target recovers the descent square. -/
lemma commute_φ_of_mem_range_delta (hu : Function.Injective (C.secondFaceUnit N.M))
    (hi : Function.Injective N.recoverBottomMap)
    (hr : ∀ m, baseChangeMap C.π₂ f (M.delta m) ∈ Set.range N.delta) :
    N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ f = baseChangeMap C.π₂ f ∘ₗ M.φ.toLinearMap := by
  refine (commute_φ_iff f).mpr fun m => ?_
  obtain ⟨n, hn⟩ := hr m
  suffices f m = n by rw [this, hn]
  apply hu
  apply hi
  have he := LinearMap.congr_fun (recoverBottomMap_naturality_of_mem_range_delta f hr)
    (baseChangeUnit C.π₂ m)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, baseChangeMap_unit, M.recoverBottomMap_unit,
    ← C.π₂₃Star_baseChangeMap, ← hn, ← N.recoverBottomMap_unit] at he
  exact he

end DescentDatum

namespace CosimplicialRing.RightAction

universe v w

variable (a : C.RightAction) (h : C.EffectiveSecondFace.{v})
  (hEq : C.EffectiveSecondFaceEqualizer h)
  (h' : C.EffectiveSecondFace.{w}) (hEq' : C.EffectiveSecondFaceEqualizer h')
  {M : DescentDatum.{v} C} {N : DescentDatum.{w} C}

/-- Equivariance of the carrier map implies equivariance on the second pullback. -/
lemma action₂_naturality_of_commute (f : M.M →ₗ[C.R₁] N.M)
    (hf : ∀ m, a.descendedAction h' hEq' N (f m) = f (a.descendedAction h hEq M m))
    (x : π₂s C M.M) :
    baseChangeMap C.π₂ f (a.action₂ M x) = a.action₂ N (baseChangeMap C.π₂ f x) := by
  let g := baseChangeMap C.π₂ f
  suffices g.comp (a.action₂ M).toLinearMap = (a.action₂ N).toLinearMap.comp g from
    LinearMap.congr_fun this x
  refine baseChange_ext C.π₂ (M := M.M) fun m => ?_
  change g (a.action₂ M (C.secondFaceUnit M.M m)) = a.action₂ N (g (C.secondFaceUnit M.M m))
  unfold g
  rw [a.descendedAction_spec h hEq, C.secondFaceUnit_baseChangeMap,
    C.secondFaceUnit_baseChangeMap, a.descendedAction_spec h' hEq', hf]

/-- An equivariant map respects descent if the target can be recovered from its
level-two fixed points and its bottom inclusion is injective. -/
lemma commute_φ_of_commute_descendedAction
    (hr : ∀ x, a.action₂ N x = x → ∃ n, N.delta n = x)
    (hi : Function.Injective N.recoverBottomMap) (f : M.M →ₗ[C.R₁] N.M)
    (hf : ∀ m, a.descendedAction h' hEq' N (f m) = f (a.descendedAction h hEq M m)) :
    N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ f = baseChangeMap C.π₂ f ∘ₗ M.φ.toLinearMap := by
  refine DescentDatum.commute_φ_of_mem_range_delta f (h'.oneTmul_injective N.M) hi fun m => hr _ ?_
  rw [← a.action₂_naturality_of_commute h hEq h' hEq' f hf, a.action₂_delta]

/-- The descended-action functor is fully faithful under the two recovery hypotheses. -/
noncomputable def fullyFaithful
    (hr : ∀ (N : DescentDatum.{v} C) x, a.action₂ N x = x → ∃ n, N.delta n = x)
    (hi : ∀ N : DescentDatum.{v} C, Function.Injective N.recoverBottomMap) :
    (a.descendedActionFunctor h hEq).FullyFaithful where
  preimage {_ N} f :=
    ⟨f.toLinearMap, a.commute_φ_of_commute_descendedAction h hEq h hEq (hr N) (hi N) _ f.commute⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end CosimplicialRing.RightAction

end Novikov.Descent.Abstract
