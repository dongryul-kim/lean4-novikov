module

public import Novikov.Descent.Abstract.Descent -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.PullbackBaseChange
public import Novikov.Descent.Abstract.Semilinear
public import Novikov.Isocrystal.Abstract.Category
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (direct API dependency)

/-!
# Right semilinear actions

A right- or last-vertex action on a truncated cosimplicial ring packages the
coordinate-Frobenius data used to conjugate descent isomorphisms: bundled
automorphisms `σ₁`, `σ₂`, `σ₃` at levels one, two, three together with the five
last-vertex face laws of A4.19.  The three `ρ` compatibilities are derived, and
for every descent datum the conjugated level-two and level-three actions are
constructed; the two level-three constructions agree, and the actions satisfy
face compatibility and morphism naturality.  Under an action-independent
`EffectiveSecondFace` interface, the level-two action descends to a
`σ₁`-semilinear equivalence on the carrier, natural in the datum, giving the
descended-action functor to the SM1 semilinear-module category.  The concrete
coordinate Frobenius `realFrobeniusRightAction` in
`Novikov/Descent/Isocrystal/PullbackFrobenius.lean` recovers `FM2`, `fm3Face13`,
and `fm3Face23` from these generic actions.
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

of A4.19.  These imply that `σ₃` fixes `ρ₁` and `ρ₂` and intertwines `ρ₃`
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

/-- The canonical second-face unit map `m ↦ 1 ⊗ m` into `π₂^* M`. -/
noncomputable def CosimplicialRing.secondFaceUnit (C : CosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] : M →ₗ[C.R₁] π₂s C M := by
  letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
  exact TensorProduct.mk C.R₁ C.R₂ M 1

@[simp]
lemma CosimplicialRing.secondFaceUnit_apply (C : CosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] (m : M) :
    C.secondFaceUnit M m =
      (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
       (1 : C.R₂) ⊗ₜ[C.R₁] m) :=
  rfl

/-- The canonical second-face unit map lands in the equalizer of the `13` and
`23` face extensions. -/
lemma CosimplicialRing.secondFaceUnit_eq_faces (C : CosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] (m : M) :
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M (C.secondFaceUnit M m) =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M (C.secondFaceUnit M m) := by
  rw [C.secondFaceUnit_apply, natExt_tmul, natExt_tmul, map_one, map_one]

/-- The canonical second-face unit map is natural under base change along
`π₂`. -/
lemma CosimplicialRing.secondFaceUnit_baseChangeMap (C : CosimplicialRing)
    {M N : Type*} [AddCommGroup M] [Module C.R₁ M]
    [AddCommGroup N] [Module C.R₁ N] (f : M →ₗ[C.R₁] N) (m : M) :
    Novikov.LinearAlgebra.baseChangeMap C.π₂ f (C.secondFaceUnit M m) =
      C.secondFaceUnit N (f m) := by
  rw [C.secondFaceUnit_apply, Novikov.LinearAlgebra.baseChangeMap_tmul,
    C.secondFaceUnit_apply]

universe u

/-- Action-independent injectivity of the canonical second-face unit map.
The face-equalizer membership and linear-map naturality are generic theorems
(`secondFaceUnit_eq_faces` and `secondFaceUnit_baseChangeMap`), not chosen
data.  The flat-module equalizer statement remains separate in
`CosimplicialRing.EffectiveSecondFaceEqualizer` because its concrete
`Module.Flat` binder is the surviving measured kernel boundary. -/
structure CosimplicialRing.EffectiveSecondFace (C : CosimplicialRing) : Prop where
  /-- The canonical unit map `m ↦ 1 ⊗ m` is injective. -/
  oneTmul_injective : ∀ (M : Type u) [AddCommGroup M] [Module C.R₁ M],
    Function.Injective (C.secondFaceUnit M)

namespace CosimplicialRing.EffectiveSecondFace

variable {C : CosimplicialRing}

/-- Compatibility spelling for the canonical second-face unit map. -/
noncomputable abbrev oneTmul (_h : CosimplicialRing.EffectiveSecondFace C)
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] : M →ₗ[C.R₁] π₂s C M :=
  C.secondFaceUnit M

/-- Compatibility spelling for `CosimplicialRing.secondFaceUnit_eq_faces`. -/
lemma oneTmul_eq_faces (_h : CosimplicialRing.EffectiveSecondFace C)
    (M : Type*) [AddCommGroup M] [Module C.R₁ M] (m : M) :
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M (C.secondFaceUnit M m) =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M (C.secondFaceUnit M m) :=
  C.secondFaceUnit_eq_faces M m

/-- Compatibility spelling for
`CosimplicialRing.secondFaceUnit_baseChangeMap`. -/
lemma oneTmul_baseChangeMap (_h : CosimplicialRing.EffectiveSecondFace C)
    {M N : Type*} [AddCommGroup M] [Module C.R₁ M]
    [AddCommGroup N] [Module C.R₁ N] (f : M →ₗ[C.R₁] N) (m : M) :
    Novikov.LinearAlgebra.baseChangeMap C.π₂ f (C.secondFaceUnit M m) =
      C.secondFaceUnit N (f m) :=
  C.secondFaceUnit_baseChangeMap f m

end CosimplicialRing.EffectiveSecondFace

/-- The equalizer half of second-face descent effectiveness: for flat modules,
the equalizer of the `13` and `23` face extensions is exactly the range of the
canonical unit map.  It remains a separate structure parameterized by the
injectivity half to keep the concrete `realC A` kernel checks separated. -/
structure CosimplicialRing.EffectiveSecondFaceEqualizer (C : CosimplicialRing)
    (h : CosimplicialRing.EffectiveSecondFace.{u} C) : Prop where
  /-- The equalizer of the `13` and `23` extensions of a flat module is exactly
  the range of the canonical unit map. -/
  equalizer : ∀ (M : Type u) [AddCommGroup M] [Module C.R₁ M] [Module.Flat C.R₁ M]
      (x : π₂s C M),
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M x =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M x →
      ∃ m : M, x = h.oneTmul M m

namespace CosimplicialRing.RightAction

variable {C : CosimplicialRing} (a : RightAction C)

/-- `σ₃` fixes `ρ₁ = π₁₂ ∘ π₁`. -/
theorem σ₃_fixes_ρ₁ : RingEquivFixes a.σ₃ C.ρ₁ :=
  RingEquivFixes.comp a.σ₃_fixes_π₁₂ C.π₁

/-- `σ₃` fixes `ρ₂ = π₂₃ ∘ π₁`:

```text
σ₃ ∘ π₂₃ ∘ π₁ = π₂₃ ∘ σ₂ ∘ π₁ = π₂₃ ∘ π₁.
``` -/
theorem σ₃_fixes_ρ₂ : RingEquivFixes a.σ₃ C.ρ₂ := by
  constructor
  apply RingHom.ext
  intro r
  change a.σ₃ (C.π₂₃ (C.π₁ r)) = C.π₂₃ (C.π₁ r)
  rw [a.σ₃_intertwines_π₂₃.apply (C.π₁ r)]
  congr
  exact a.σ₂_fixes_π₁.apply r

/-- `σ₃` intertwines `ρ₃` with `σ₁`:

```text
σ₃ ∘ ρ₃ = σ₃ ∘ π₂₃ ∘ π₂ = π₂₃ ∘ σ₂ ∘ π₂ = π₂₃ ∘ π₂ ∘ σ₁ = ρ₃ ∘ σ₁.
``` -/
theorem σ₃_intertwines_ρ₃ : RingEquivIntertwines a.σ₁ a.σ₃ C.ρ₃ := by
  constructor
  apply RingHom.ext
  intro r
  change a.σ₃ (C.π₂₃ (C.π₂ r)) = C.π₂₃ (C.π₂ (a.σ₁ r))
  rw [a.σ₃_intertwines_π₂₃.apply (C.π₂ r)]
  congr
  exact a.σ₂_intertwines_π₂.apply r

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
  exact FM3_13_eq_FM3_23_genericEquiv a.σ₃ a.σ₃_fixes_π₁₂ a.σ₃_fixes_ρ₁ a.σ₃_fixes_ρ₂ M y

/-- The common level-three action; by convention the `13` construction. -/
noncomputable def action₃ (M : DescentDatum C) :
    ρ₃s C M.M ≃ₛₗ[a.σ₃.toRingHom] ρ₃s C M.M :=
  action₃₁₃ a M

/-- Face compatibility for the `13` face:

```text
π₁₃^* ∘ action₂ = action₃₁₃ ∘ π₁₃^*.
``` -/
theorem face13_action₂ (M : DescentDatum C) (x : π₂s C M.M) :
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M (a.action₂ M x) =
      a.action₃₁₃ M (natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M x) := by
  change natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M
      (((M.φ.symm.trans
          (baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M)).trans M.φ) x) =
    pullbackMap₁₃ C M.M M.φ
      (baseChangeSemilinearSelfEquiv C.ρ₁ a.σ₃ a.σ₃_fixes_ρ₁ M.M
        ((pullbackMap₁₃ C M.M M.φ).symm
          (natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M x)))
  exact natExt_FM13Equiv M a.σ₂ a.σ₃ a.σ₂_fixes_π₁ a.σ₃_fixes_ρ₁ a.σ₃_intertwines_π₁₃ x

/-- Face compatibility for the `23` face:

```text
π₂₃^* ∘ action₂ = action₃₂₃ ∘ π₂₃^*.
``` -/
theorem face23_action₂ (M : DescentDatum C) (x : π₂s C M.M) :
    natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M (a.action₂ M x) =
      a.action₃₂₃ M (natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M x) := by
  change natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M
      (((M.φ.symm.trans
          (baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M)).trans M.φ) x) =
    pullbackMap₂₃ C M.M M.φ
      (baseChangeSemilinearSelfEquiv C.ρ₂ a.σ₃ a.σ₃_fixes_ρ₂ M.M
        ((pullbackMap₂₃ C M.M M.φ).symm
          (natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M x)))
  exact natExt_FM23Equiv M a.σ₂ a.σ₃ a.σ₂_fixes_π₁ a.σ₃_fixes_ρ₂ a.σ₃_intertwines_π₂₃ x

/-- The `13` face compatibility written with the common level-three action. -/
theorem face13_action₂_common (M : DescentDatum C) (x : π₂s C M.M) :
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M (a.action₂ M x) =
      a.action₃ M (natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M x) := by
  exact a.face13_action₂ M x

/-- The `23` face compatibility written with the common level-three action. -/
theorem face23_action₂_common (M : DescentDatum C) (x : π₂s C M.M) :
    natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M (a.action₂ M x) =
      a.action₃ M (natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M x) := by
  change natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M (a.action₂ M x) =
    a.action₃₁₃ M (natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M x)
  rw [a.action₃₁₃_eq_action₃₂₃ M]
  exact a.face23_action₂ M x

/-- Naturality of the level-two action in the descent datum. -/
theorem action₂_naturality {M N : DescentDatum C} (f : M ⟶ N) (x : π₂s C M.M) :
    Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap (a.action₂ M x) =
      a.action₂ N (Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap x) := by
  let B₁ : π₁s C M.M →ₗ[C.R₂] π₁s C N.M :=
    Novikov.LinearAlgebra.baseChangeMap C.π₁ f.toLinearMap
  let B₂ : π₂s C M.M →ₗ[C.R₂] π₂s C N.M :=
    Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap
  let T_M := baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ M.M
  let T_N := baseChangeSemilinearSelfEquiv C.π₁ a.σ₂ a.σ₂_fixes_π₁ N.M
  have hφ_apply (y : π₁s C M.M) : N.φ (B₁ y) = B₂ (M.φ y) := by
    have h := congrFun (congrArg DFunLike.coe f.commute_φ) y
    change N.φ (B₁ y) = B₂ (M.φ y) at h
    exact h
  have hφ_symm (y : π₂s C M.M) : B₁ (M.φ.symm y) = N.φ.symm (B₂ y) := by
    apply N.φ.injective
    rw [LinearEquiv.apply_symm_apply]
    simpa using hφ_apply (M.φ.symm y)
  have hT (y : π₁s C M.M) : B₁ (T_M y) = T_N (B₁ y) := by
    simpa [B₁, T_M, T_N] using
      (baseChangeSemilinearSelfEquiv_baseChangeMap C.π₁ a.σ₂ a.σ₂_fixes_π₁
        f.toLinearMap y).symm
  change B₂ (a.action₂ M x) = a.action₂ N (B₂ x)
  change B₂ (M.φ (T_M (M.φ.symm x))) = N.φ (T_N (N.φ.symm (B₂ x)))
  rw [← hφ_apply, hT, hφ_symm]

/-- Naturality of the `13` level-three action in the descent datum. -/
theorem action₃₁₃_naturality {M N : DescentDatum C} (f : M ⟶ N)
    (y : ρ₃s C M.M) :
    Novikov.LinearAlgebra.baseChangeMap C.ρ₃ f.toLinearMap (a.action₃₁₃ M y) =
      a.action₃₁₃ N (Novikov.LinearAlgebra.baseChangeMap C.ρ₃ f.toLinearMap y) := by
  let B₁ : ρ₁s C M.M →ₗ[C.R₃] ρ₁s C N.M :=
    Novikov.LinearAlgebra.baseChangeMap C.ρ₁ f.toLinearMap
  let B₃ : ρ₃s C M.M →ₗ[C.R₃] ρ₃s C N.M :=
    Novikov.LinearAlgebra.baseChangeMap C.ρ₃ f.toLinearMap
  let P_M := pullbackMap₁₃ C M.M M.φ
  let P_N := pullbackMap₁₃ C N.M N.φ
  let T_M := baseChangeSemilinearSelfEquiv C.ρ₁ a.σ₃ a.σ₃_fixes_ρ₁ M.M
  let T_N := baseChangeSemilinearSelfEquiv C.ρ₁ a.σ₃ a.σ₃_fixes_ρ₁ N.M
  have hP : P_N.toLinearMap ∘ₗ B₁ = B₃ ∘ₗ P_M.toLinearMap := by
    exact pullbackMap_naturality C.π₁ C.π₂ C.π₁₃
      C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
      M.M M.M N.M N.M M.φ N.φ f.toLinearMap f.toLinearMap f.commute_φ
  have hP_apply (z : ρ₁s C M.M) : P_N (B₁ z) = B₃ (P_M z) := by
    have h := LinearMap.congr_fun hP z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h
  have hP_symm (y : ρ₃s C M.M) : P_N.symm (B₃ y) = B₁ (P_M.symm y) := by
    apply P_N.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := hP_apply (P_M.symm y)
    simpa [LinearEquiv.coe_toLinearMap] using h.symm
  have hT (z : ρ₁s C M.M) : B₁ (T_M z) = T_N (B₁ z) := by
    simpa [B₁, T_M, T_N] using
      (baseChangeSemilinearSelfEquiv_baseChangeMap C.ρ₁ a.σ₃ a.σ₃_fixes_ρ₁
        f.toLinearMap z).symm
  change B₃ (a.action₃₁₃ M y) = a.action₃₁₃ N (B₃ y)
  change B₃ (P_M (T_M (P_M.symm y))) = P_N (T_N (P_N.symm (B₃ y)))
  rw [← hP_apply, hT, hP_symm]

/-- Naturality of the `23` level-three action in the descent datum, derived
from the `13` naturality and the equality of the two level-three actions. -/
theorem action₃₂₃_naturality {M N : DescentDatum C} (f : M ⟶ N)
    (y : ρ₃s C M.M) :
    Novikov.LinearAlgebra.baseChangeMap C.ρ₃ f.toLinearMap (a.action₃₂₃ M y) =
      a.action₃₂₃ N (Novikov.LinearAlgebra.baseChangeMap C.ρ₃ f.toLinearMap y) := by
  rw [← action₃₁₃_eq_action₃₂₃ a M, ← action₃₁₃_eq_action₃₂₃ a N]
  exact action₃₁₃_naturality a f y

/-- Naturality of the common level-three action in the descent datum. -/
theorem action₃_naturality {M N : DescentDatum C} (f : M ⟶ N)
    (y : ρ₃s C M.M) :
    Novikov.LinearAlgebra.baseChangeMap C.ρ₃ f.toLinearMap (a.action₃ M y) =
      a.action₃ N (Novikov.LinearAlgebra.baseChangeMap C.ρ₃ f.toLinearMap y) := by
  exact a.action₃₁₃_naturality f y

/-- The `13`/`23` equalizer membership of the conjugated action applied to the
unit map: `π₁₃^* (action₂ (1 ⊗ m)) = π₂₃^* (action₂ (1 ⊗ m))`. -/
theorem action₂_mem_equalizer (h : CosimplicialRing.EffectiveSecondFace C)
    (M : DescentDatum C) (m : M.M) :
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M (a.action₂ M (h.oneTmul M.M m)) =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M (a.action₂ M (h.oneTmul M.M m)) := by
  rw [a.face13_action₂ M]
  rw [h.oneTmul_eq_faces M.M m]
  rw [a.action₃₁₃_eq_action₃₂₃ M]
  rw [a.face23_action₂ M]

/-- The `13`/`23` equalizer membership of the inverse conjugated action applied
to the unit map. -/
theorem action₂_symm_mem_equalizer (h : CosimplicialRing.EffectiveSecondFace C)
    (M : DescentDatum C) (m : M.M) :
    natExt C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M.M ((a.action₂ M).symm (h.oneTmul M.M m)) =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M ((a.action₂ M).symm (h.oneTmul M.M m)) := by
  apply (a.action₃₁₃ M).injective
  rw [← a.face13_action₂ M]
  rw [a.action₃₁₃_eq_action₃₂₃ M]
  rw [← a.face23_action₂ M]
  simp only [LinearEquiv.apply_symm_apply]
  exact h.oneTmul_eq_faces M.M m

/-- The descended level-two action on the carrier, as a function. -/
noncomputable def descendedActionToFun (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : DescentDatum C) (m : M.M) : M.M :=
  Classical.choose <| hEq.equalizer M.M (a.action₂ M (h.oneTmul M.M m))
    (action₂_mem_equalizer a h M m)

/-- Characterizing unit-tensor equation for the descended action. -/
theorem descendedActionToFun_spec (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : DescentDatum C) (m : M.M) :
    a.action₂ M (h.oneTmul M.M m) = h.oneTmul M.M (descendedActionToFun a h hEq M m) :=
  Classical.choose_spec <| hEq.equalizer M.M (a.action₂ M (h.oneTmul M.M m))
    (action₂_mem_equalizer a h M m)

/-- The descended inverse, as a function. -/
noncomputable def descendedActionInvFun (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : DescentDatum C) (m : M.M) : M.M :=
  Classical.choose <| hEq.equalizer M.M ((a.action₂ M).symm (h.oneTmul M.M m))
    (action₂_symm_mem_equalizer a h M m)

/-- Characterizing unit-tensor equation for the descended inverse. -/
theorem descendedActionInvFun_spec (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : DescentDatum C) (m : M.M) :
    (a.action₂ M).symm (h.oneTmul M.M m) =
      h.oneTmul M.M (descendedActionInvFun a h hEq M m) :=
  Classical.choose_spec <| hEq.equalizer M.M ((a.action₂ M).symm (h.oneTmul M.M m))
    (action₂_symm_mem_equalizer a h M m)

/-- The level-two action descended to a `σ₁`-semilinear equivalence on the
carrier. -/
noncomputable def descendedAction (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : DescentDatum C) : M.M ≃ₛₗ[a.σ₁.toRingHom] M.M :=
  { toFun := descendedActionToFun a h hEq M
    map_add' := by
      intro m n
      apply h.oneTmul_injective M.M
      calc
        h.oneTmul M.M (descendedActionToFun a h hEq M (m + n)) =
            a.action₂ M (h.oneTmul M.M (m + n)) :=
              (descendedActionToFun_spec a h hEq M (m + n)).symm
        _ = a.action₂ M (h.oneTmul M.M m + h.oneTmul M.M n) := by rw [map_add]
        _ = a.action₂ M (h.oneTmul M.M m) + a.action₂ M (h.oneTmul M.M n) := by rw [map_add]
        _ = h.oneTmul M.M (descendedActionToFun a h hEq M m) +
            h.oneTmul M.M (descendedActionToFun a h hEq M n) := by
              rw [descendedActionToFun_spec, descendedActionToFun_spec]
        _ = h.oneTmul M.M (descendedActionToFun a h hEq M m +
            descendedActionToFun a h hEq M n) := by
              rw [map_add]
    map_smul' := by
      intro r m
      change descendedActionToFun a h hEq M (r • m) = a.σ₁ r • descendedActionToFun a h hEq M m
      apply h.oneTmul_injective M.M
      calc
        h.oneTmul M.M (descendedActionToFun a h hEq M (r • m)) =
            a.action₂ M (h.oneTmul M.M (r • m)) :=
              (descendedActionToFun_spec a h hEq M (r • m)).symm
        _ = a.action₂ M (C.π₂ r • h.oneTmul M.M m) := by
              exact congrArg (a.action₂ M) (map_smul (h.oneTmul M.M) r m)
        _ = a.σ₂ (C.π₂ r) • a.action₂ M (h.oneTmul M.M m) := by
              exact map_smulₛₗ (a.action₂ M) (C.π₂ r) (h.oneTmul M.M m)
        _ = C.π₂ (a.σ₁ r) • a.action₂ M (h.oneTmul M.M m) := by rw [a.σ₂_intertwines_π₂.apply r]
        _ = C.π₂ (a.σ₁ r) • h.oneTmul M.M (descendedActionToFun a h hEq M m) := by
              rw [descendedActionToFun_spec a h hEq M m]
        _ = h.oneTmul M.M (a.σ₁ r • descendedActionToFun a h hEq M m) := by
              exact (map_smul (h.oneTmul M.M) (a.σ₁ r) (descendedActionToFun a h hEq M m)).symm
    invFun := descendedActionInvFun a h hEq M
    left_inv := by
      intro m
      apply h.oneTmul_injective M.M
      calc
        h.oneTmul M.M (descendedActionInvFun a h hEq M (descendedActionToFun a h hEq M m)) =
            (a.action₂ M).symm (h.oneTmul M.M (descendedActionToFun a h hEq M m)) :=
              (descendedActionInvFun_spec a h hEq M (descendedActionToFun a h hEq M m)).symm
        _ = (a.action₂ M).symm (a.action₂ M (h.oneTmul M.M m)) := by
              rw [descendedActionToFun_spec a h hEq M m]
        _ = h.oneTmul M.M m := by simp only [LinearEquiv.symm_apply_apply]
    right_inv := by
      intro m
      apply h.oneTmul_injective M.M
      calc
        h.oneTmul M.M (descendedActionToFun a h hEq M (descendedActionInvFun a h hEq M m)) =
            a.action₂ M (h.oneTmul M.M (descendedActionInvFun a h hEq M m)) :=
              (descendedActionToFun_spec a h hEq M (descendedActionInvFun a h hEq M m)).symm
        _ = a.action₂ M ((a.action₂ M).symm (h.oneTmul M.M m)) := by
              rw [descendedActionInvFun_spec a h hEq M m]
        _ = h.oneTmul M.M m := by simp only [LinearEquiv.apply_symm_apply] }

/-- The descended action's unit-tensor characterization, stated directly for
its semilinear equivalence rather than its underlying chosen function. -/
theorem descendedAction_spec (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : DescentDatum C) (m : M.M) :
    a.action₂ M (h.oneTmul M.M m) =
      h.oneTmul M.M ((a.descendedAction h hEq M) m) := by
  exact a.descendedActionToFun_spec h hEq M m

/-- The inverse descended action's unit-tensor characterization, stated
 directly for the inverse semilinear equivalence. -/
theorem descendedAction_symm_spec (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : DescentDatum C) (m : M.M) :
    (a.action₂ M).symm (h.oneTmul M.M m) =
      h.oneTmul M.M ((a.descendedAction h hEq M).symm m) := by
  exact a.descendedActionInvFun_spec h hEq M m

/-- Naturality of the descended action in the descent datum. -/
theorem descendedAction_naturality (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    {M N : DescentDatum C} (f : M ⟶ N) (m : M.M) :
    f.toLinearMap (descendedAction a h hEq M m) = descendedAction a h hEq N (f.toLinearMap m) := by
  apply h.oneTmul_injective N.M
  calc
    h.oneTmul N.M (f.toLinearMap (descendedAction a h hEq M m)) =
        Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap
          (h.oneTmul M.M (descendedAction a h hEq M m)) :=
          (h.oneTmul_baseChangeMap f.toLinearMap (descendedAction a h hEq M m)).symm
    _ = Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap
          (a.action₂ M (h.oneTmul M.M m)) := by
          change Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap
            (h.oneTmul M.M (descendedActionToFun a h hEq M m)) =
            Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap
              (a.action₂ M (h.oneTmul M.M m))
          exact congrArg (Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap)
            (descendedActionToFun_spec a h hEq M m).symm
    _ = a.action₂ N (Novikov.LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap
          (h.oneTmul M.M m)) := a.action₂_naturality f (h.oneTmul M.M m)
    _ = a.action₂ N (h.oneTmul N.M (f.toLinearMap m)) := by
          rw [h.oneTmul_baseChangeMap f.toLinearMap m]
    _ = h.oneTmul N.M (descendedAction a h hEq N (f.toLinearMap m)) :=
          descendedActionToFun_spec a h hEq N (f.toLinearMap m)

/-- The level-one `RingWithAut` attached to a right action. -/
abbrev toRingWithAut : Novikov.Isocrystal.Abstract.RingWithAut where
  R := C.R₁
  σ := a.σ₁

/-- The descended-action functor from descent data to the generic SM1 category
of finite-projective semilinear modules. -/
noncomputable def descendedActionFunctor (h : CosimplicialRing.EffectiveSecondFace C)
    (hEq : CosimplicialRing.EffectiveSecondFaceEqualizer C h) :
    DescentDatum C ⥤ Novikov.Isocrystal.Abstract.SemilinearModule a.toRingWithAut where
  obj M := { M := M.M, semilinearAut := descendedAction a h hEq M }
  map {M N} f :=
    { toLinearMap := f.toLinearMap
      commute := fun x => (descendedAction_naturality a h hEq f x).symm }
  map_id := by
    intro M
    apply Novikov.Isocrystal.Abstract.SemilinearModule.hom_ext
    rfl
  map_comp := by
    intro M N P f g
    apply Novikov.Isocrystal.Abstract.SemilinearModule.hom_ext
    rfl

end CosimplicialRing.RightAction

end Novikov.Descent.Abstract
