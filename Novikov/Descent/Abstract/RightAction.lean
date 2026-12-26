module

public import Novikov.Descent.Abstract.Category -- shake: keep (morphisms)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.Descent.Abstract.Effectiveness
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face maps)
public import Novikov.Descent.Abstract.Semilinear
public import Novikov.Isocrystal.Abstract.Category
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (extensionality)
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (compatible automorphisms)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear action)
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Right semilinear actions

A last-vertex action conjugates the scalar automorphisms on the first pullback to
semilinear actions on the second pullback and the triple overlap. The cocycle makes the
two triple-overlap actions agree. The level-two action preserves the face equalizer,
so under second-face effectiveness it induces a semilinear automorphism on the carrier.

The coordinate Frobenius on real Novikov series gives an example in
`Novikov.Descent.Isocrystal.PullbackFrobenius`.
-/

@[expose] public section

open CategoryTheory
open Novikov.Isocrystal.Abstract

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra

/-- A right- or last-vertex action on a truncated cosimplicial ring: bundled
automorphisms `σ₁`, `σ₂`, `σ₃` at levels one, two, three with the five
last-vertex face laws

```text
σ₂ ∘ π₁  = π₁            σ₂ ∘ π₂  = π₂ ∘ σ₁
σ₃ ∘ π₁₂ = π₁₂           σ₃ ∘ π₁₃ = π₁₃ ∘ σ₂
                             σ₃ ∘ π₂₃ = π₂₃ ∘ σ₂
```

These imply that `σ₃` fixes `ρ₁` and `ρ₂` and intertwines `ρ₃`
with `σ₁` (see `σ₃_fixes_ρ₁`, `σ₃_fixes_ρ₂`, `σ₃_intertwines_ρ₃`). -/
structure CosimplicialRing.RightAction (C : CosimplicialRing) where
  /-- The level-one automorphism. -/
  σ₁ : C.R₁ ≃+* C.R₁
  /-- The level-two automorphism. -/
  σ₂ : C.R₂ ≃+* C.R₂
  /-- The level-three automorphism. -/
  σ₃ : C.R₃ ≃+* C.R₃
  /-- `σ₂ ∘ π₁ = π₁`. -/
  σ₂_fixes_π₁ : RingEquivFixes σ₂ C.π₁
  /-- `σ₂ ∘ π₂ = π₂ ∘ σ₁`. -/
  σ₂_intertwines_π₂ : RingEquivIntertwines σ₁ σ₂ C.π₂
  /-- `σ₃ ∘ π₁₂ = π₁₂`. -/
  σ₃_fixes_π₁₂ : RingEquivFixes σ₃ C.π₁₂
  /-- `σ₃ ∘ π₁₃ = π₁₃ ∘ σ₂`. -/
  σ₃_intertwines_π₁₃ : RingEquivIntertwines σ₂ σ₃ C.π₁₃
  /-- `σ₃ ∘ π₂₃ = π₂₃ ∘ σ₂`. -/
  σ₃_intertwines_π₂₃ : RingEquivIntertwines σ₂ σ₃ C.π₂₃

namespace CosimplicialRing.RightAction

variable {C : CosimplicialRing} (a : RightAction C)

/-- `σ₃` fixes `ρ₁ = π₁₂ ∘ π₁`. -/
theorem σ₃_fixes_ρ₁ : RingEquivFixes a.σ₃ C.ρ₁ :=
  RingEquivFixes.comp a.σ₃_fixes_π₁₂ C.π₁

/-- `σ₃` fixes the middle vertex, viewed through the `12` face. -/
theorem σ₃_fixes_ρ₂ : RingEquivFixes a.σ₃ C.ρ₂ := by
  rw [C.ρ₂_eq_π₁₂_π₂]
  exact a.σ₃_fixes_π₁₂.comp C.π₂

/-- The automorphisms intertwine the last vertex maps. -/
theorem σ₃_intertwines_ρ₃ : RingEquivIntertwines a.σ₁ a.σ₃ C.ρ₃ :=
  a.σ₃_intertwines_π₂₃.comp a.σ₂_intertwines_π₂

/-- The level-two conjugated action: conjugate the `σ₂`-semilinear scalar
self-map on `π₁^* M` by the descent isomorphism.  This is the generic `FM2`;
at the concrete `realFrobeniusRightAction` it is definitionally `FM2` (see
`action₂_eq_FM2`). -/
noncomputable def action₂ (M : DescentDatum C) :
    π₂s C M.M ≃ₛₗ[a.σ₂.toRingHom] π₂s C M.M :=
  (M.φ.symm.trans (baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M)).trans M.φ

/-- The level-three conjugated action through the `13` face: conjugate the
`σ₃`-semilinear scalar self-map on `ρ₁^* M` by `pullbackMap₁₃`.  This is the
generic `fm3Face13`; at the concrete `realFrobeniusRightAction` it is
definitionally `fm3Face13` (see `action₃₁₃_eq_FM3_13`). -/
noncomputable def action₃₁₃ (M : DescentDatum C) :
    ρ₃s C M.M ≃ₛₗ[a.σ₃.toRingHom] ρ₃s C M.M :=
  ((pullbackMap₁₃ C M.M M.φ).symm.trans
    (baseChangeSemilinearSelfEquiv C.ρ₁ a.σ₃ a.σ₃_fixes_ρ₁ M.M)).trans
    (pullbackMap₁₃ C M.M M.φ)

/-- The level-three conjugated action through the `23` face.  This is the
generic `fm3Face23`; at the concrete `realFrobeniusRightAction` it is
definitionally `fm3Face23` (see `action₃₂₃_eq_FM3_23`). -/
noncomputable def action₃₂₃ (M : DescentDatum C) :
    ρ₃s C M.M ≃ₛₗ[a.σ₃.toRingHom] ρ₃s C M.M :=
  ((pullbackMap₂₃ C M.M M.φ).symm.trans
    (baseChangeSemilinearSelfEquiv C.ρ₂ a.σ₃ a.σ₃_fixes_ρ₂ M.M)).trans
    (pullbackMap₂₃ C M.M M.φ)

/-- Evaluation of the level-three action through the `13` face. -/
theorem action₃₁₃_apply (M : DescentDatum C) (y : ρ₃s C M.M) :
    a.action₃₁₃ M y = pullbackMap₁₃ C M.M M.φ
      (baseChangeSemilinearSelfEquiv C.ρ₁ a.σ₃ a.σ₃_fixes_ρ₁ M.M
        ((pullbackMap₁₃ C M.M M.φ).symm y)) := rfl

/-- Evaluation of the level-three action through the `23` face. -/
theorem action₃₂₃_apply (M : DescentDatum C) (y : ρ₃s C M.M) :
    a.action₃₂₃ M y = pullbackMap₂₃ C M.M M.φ
      (baseChangeSemilinearSelfEquiv C.ρ₂ a.σ₃ a.σ₃_fixes_ρ₂ M.M
        ((pullbackMap₂₃ C M.M M.φ).symm y)) := rfl

/-- The two level-three constructions agree. -/
theorem action₃₁₃_eq_action₃₂₃ (M : DescentDatum C) :
    action₃₁₃ a M = action₃₂₃ a M := by
  apply LinearEquiv.ext
  intro y
  rw [a.action₃₁₃_apply, a.action₃₂₃_apply]
  exact M.pullbackMap₁₃_conj_eq_pullbackMap₂₃_conj a.σ₃ a.σ₃_fixes_π₁₂ y

/-- The common level-three action; by convention the `13` construction. -/
noncomputable def action₃ (M : DescentDatum C) :
    ρ₃s C M.M ≃ₛₗ[a.σ₃.toRingHom] ρ₃s C M.M :=
  action₃₁₃ a M

/-- Extension along `π₁₃` intertwines the actions on the two overlaps. -/
theorem π₁₃Star_action₂ (M : DescentDatum C) (x : π₂s C M.M) :
    C.π₁₃Star M.M (a.action₂ M x) = a.action₃ M (C.π₁₃Star M.M x) :=
  M.baseChangeAlongHom_conj C.π₁₃ C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
    a.σ₂ a.σ₃ a.σ₂_fixes_π₁ a.σ₃_intertwines_π₁₃ x

/-- Extension along `π₂₃` intertwines the actions on the two overlaps. -/
theorem π₂₃Star_action₂ (M : DescentDatum C) (x : π₂s C M.M) :
    C.π₂₃Star M.M (a.action₂ M x) = a.action₃ M (C.π₂₃Star M.M x) := by
  rw [action₃, a.action₃₁₃_eq_action₃₂₃ M]
  exact M.baseChangeAlongHom_conj C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm
    a.σ₂ a.σ₃ a.σ₂_fixes_π₁ a.σ₃_intertwines_π₂₃ x

/-- The conjugated action fixes the image of every descent generator. -/
@[simp]
lemma action₂_delta (M : DescentDatum C) (m : M.M) : a.action₂ M (M.delta m) = M.delta m := by
  simp only [action₂, M.delta_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    baseChangeSemilinearSelfEquiv_tmul, map_one]

/-- Naturality at level two can be checked on descent generators. -/
theorem action₂_naturality {M N : DescentDatum C} (f : DescentDatum.Hom M N) (x : π₂s C M.M) :
    baseChangeMap C.π₂ f.toLinearMap (a.action₂ M x) =
      a.action₂ N (baseChangeMap C.π₂ f.toLinearMap x) := by
  let g := baseChangeMap C.π₂ f.toLinearMap
  suffices g.comp (a.action₂ M).toLinearMap = (a.action₂ N).toLinearMap.comp g from
    LinearMap.congr_fun this x
  refine M.ext_of_delta fun m => ?_
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, action₂_delta, ← f.commute_delta]

/-- Naturality at level three follows by extending along the `13` face. -/
theorem action₃_naturality {M N : DescentDatum C} (f : DescentDatum.Hom M N) (y : ρ₃s C M.M) :
    baseChangeMap C.ρ₃ f.toLinearMap (a.action₃ M y) =
      a.action₃ N (baseChangeMap C.ρ₃ f.toLinearMap y) := by
  let g := baseChangeMap C.ρ₃ f.toLinearMap
  suffices g.comp (a.action₃ M).toLinearMap = (a.action₃ N).toLinearMap.comp g from
    LinearMap.congr_fun this y
  refine baseChange_ext C.ρ₃ (M := M.M) fun m => ?_
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← C.π₁₃Star_unit,
    ← a.π₁₃Star_action₂, ← C.π₁₃Star_baseChangeMap, a.action₂_naturality]

/-- The level-two automorphism preserves and reflects the face equalizer. -/
theorem action₂_mem_equalizer_iff (M : DescentDatum C) (x : π₂s C M.M) :
    C.π₁₃Star M.M (a.action₂ M x) = C.π₂₃Star M.M (a.action₂ M x) ↔
      C.π₁₃Star M.M x = C.π₂₃Star M.M x := by
  rw [a.π₁₃Star_action₂, a.π₂₃Star_action₂, (a.action₃ M).injective.eq_iff]

/-- The inverse also preserves and reflects the face equalizer. -/
theorem action₂_symm_mem_equalizer_iff (M : DescentDatum C) (x : π₂s C M.M) :
    C.π₁₃Star M.M ((a.action₂ M).symm x) = C.π₂₃Star M.M ((a.action₂ M).symm x) ↔
      C.π₁₃Star M.M x = C.π₂₃Star M.M x := by
  rw [← a.action₂_mem_equalizer_iff, LinearEquiv.apply_symm_apply]

section Descent

universe v

variable (h : C.EffectiveSecondFace.{v}) (hEq : C.EffectiveSecondFaceEqualizer h)
  (M : DescentDatum.{v} C)

/-- Restrict the conjugated action to the face equalizer and transfer it to `M`. -/
private noncomputable def actionEquiv : M.M ≃ M.M :=
  let i := hEq.equiv M.M
  (i.trans ((a.action₂ M).toEquiv.subtypeEquiv
    (fun x => (a.action₂_mem_equalizer_iff M x).symm))).trans i.symm

private lemma actionEquiv_spec (m : M.M) :
    C.secondFaceUnit M.M ((a.actionEquiv h hEq M).toFun m) =
      a.action₂ M (C.secondFaceUnit M.M m) := by
  let i := hEq.equiv M.M
  exact congrArg Subtype.val (i.apply_symm_apply
    ⟨a.action₂ M (i m).val, (a.action₂_mem_equalizer_iff M _).mpr (i m).property⟩)

/-- The induced action is semilinear for the level-one automorphism. -/
@[no_expose]
noncomputable def descendedAction : M.M ≃ₛₗ[a.σ₁.toRingHom] M.M where
  toEquiv := a.actionEquiv h hEq M
  map_add' m n := by
    apply h.oneTmul_injective M.M
    simp only [map_add, actionEquiv_spec]
  map_smul' r m := by
    apply h.oneTmul_injective M.M
    rw [actionEquiv_spec, map_smul (C.secondFaceUnit M.M), map_smul (C.secondFaceUnit M.M),
      actionEquiv_spec]
    exact (map_smulₛₗ (a.action₂ M) (C.π₂ r) (C.secondFaceUnit M.M m)).trans
      (congrArg (· • a.action₂ M (C.secondFaceUnit M.M m)) (a.σ₂_intertwines_π₂.apply r))

/-- The second-face unit intertwines the two actions. -/
theorem descendedAction_spec (m : M.M) :
    a.action₂ M (C.secondFaceUnit M.M m) = C.secondFaceUnit M.M (a.descendedAction h hEq M m) :=
  (a.actionEquiv_spec h hEq M m).symm

/-- The second-face unit also intertwines the inverse actions. -/
theorem descendedAction_symm_spec (m : M.M) :
    (a.action₂ M).symm (C.secondFaceUnit M.M m) =
      C.secondFaceUnit M.M ((a.descendedAction h hEq M).symm m) := by
  apply (a.action₂ M).injective
  rw [LinearEquiv.apply_symm_apply, a.descendedAction_spec h hEq, LinearEquiv.apply_symm_apply]

/-- Every fixed section is invariant under the descended action. -/
lemma descendedAction_of_mem_fixedSections {m : M.M} (hm : m ∈ M.fixedSections) :
    a.descendedAction h hEq M m = m := by
  apply h.oneTmul_injective M.M
  rw [← a.descendedAction_spec]
  change M.delta m = baseChangeUnit C.π₂ m at hm
  exact (congrArg (a.action₂ M) hm.symm).trans ((a.action₂_delta M m).trans hm)

end Descent

/-- Naturality of the descended action in the descent datum. -/
theorem descendedAction_naturality (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    {M N : DescentDatum C} (f : M ⟶ N) (m : M.M) :
    f.toLinearMap (descendedAction a h hEq M m) = descendedAction a h hEq N (f.toLinearMap m) := by
  apply h.oneTmul_injective N.M
  rw [← C.secondFaceUnit_baseChangeMap, ← descendedAction_spec, a.action₂_naturality,
    C.secondFaceUnit_baseChangeMap, descendedAction_spec]

/-- The level-one `RingWithAut` attached to a right action. -/
abbrev toRingWithAut : Novikov.Isocrystal.Abstract.RingWithAut where
  R := C.R₁
  σ := a.σ₁

/-- The descended-action functor from descent data to the category
of finite-projective semilinear modules. -/
noncomputable def descendedActionFunctor (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h) :
    DescentDatum C ⥤ Novikov.Isocrystal.Abstract.SemilinearModule a.toRingWithAut where
  obj M := { M := M.M, semilinearAut := descendedAction a h hEq M }
  map f :=
    { toLinearMap := f.toLinearMap
      commute := fun x => (descendedAction_naturality a h hEq f x).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (h : CosimplicialRing.EffectiveSecondFace C)
  (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)

instance : (a.descendedActionFunctor h hEq).Additive where
  map_add := rfl

instance : (a.descendedActionFunctor h hEq).Faithful where
  map_injective := fun {_ _} f g he => DescentDatum.hom_ext f g
    (congrArg SemilinearModule.Hom.toLinearMap he)

instance : (a.descendedActionFunctor h hEq).ReflectsIsomorphisms where
  reflects f _ := (DescentDatum.isIso_iff_bijective f).mpr
    (SemilinearModule.isoToLinearEquiv (asIso ((a.descendedActionFunctor h hEq).map f))).bijective

end CosimplicialRing.RightAction

end Novikov.Descent.Abstract
