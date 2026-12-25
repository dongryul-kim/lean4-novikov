module

public import Novikov.Descent.Recovery.Diagram
public import Novikov.Descent.Recovery.ModuleEqualizer -- shake: keep (injectivity)
public import Novikov.Descent.Abstract.Descent.Basic -- shake: keep (generators)
public import Novikov.Descent.Abstract.Semilinear -- shake: keep (face extensions)
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (second face)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (generators)
import Novikov.LinearAlgebra.Semilinear -- shake: keep (naturality)
import Mathlib.RingTheory.IsTensorProduct

/-!
# Semilinear inclusions of the recovery diagram

The inclusions are semilinear along `π₁` and `π₁₂`. On generators the bottom
inclusion is the `π₂₃`-extension of the top one.
-/

@[expose] public section

open TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

/-- Generic extensionality for `S`-linear maps out of a base change `S ⊗[R] M`:
two such maps agree as soon as they agree on the generators `1 ⊗ m`. -/
lemma baseChange_linearMap_ext
    {R S P M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module S P]
    {L₁ L₂ : S ⊗[R] M →ₗ[S] P}
    (h : ∀ m : M, L₁ ((1 : S) ⊗ₜ[R] m) = L₂ ((1 : S) ⊗ₜ[R] m)) :
    L₁ = L₂ :=
  (TensorProduct.isBaseChange R M S).algHom_ext L₁ L₂ h

section RecoverMapLemmas

variable (A : Type*) [CommRing A]

/-- `recoverTopMap` is additive. -/
lemma recoverTopMap_add (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) (m n : M.M) :
    recoverTopMap A M (m + n) = recoverTopMap A M m + recoverTopMap A M n :=
  map_add M.delta m n

/-- `oneTmulπ₁` carries the `R₁`-action to the `R₂`-action through `π₁`. -/
lemma oneTmulπ₁_smul (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    (r : (realC A).R₁) (m : M) :
    oneTmulπ₁ A M (r • m) = (realC A).π₁ r • oneTmulπ₁ A M m :=
  map_smulₛₗ (baseChangeUnit (realC A).π₁) r m

/-- `recoverTopMap` carries the `R₁`-action on `M` to the `R₂`-action through
`π₁`. -/
lemma recoverTopMap_smul_π₁ (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (r : (realC A).R₁) (m : M.M) :
    recoverTopMap A M (r • m) = (realC A).π₁ r • recoverTopMap A M m :=
  map_smulₛₗ M.delta r m

/-- `recoverTopMap` is injective. -/
lemma recoverTopMap_injective (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    Function.Injective (recoverTopMap A M) := by
  intro m n h
  rw [recoverTopMap_apply, recoverTopMap_apply] at h
  exact oneTmulπ₁_injective A M.M (M.φ.injective h)

/-- Two `R₂`-linear maps out of `π₂^* M` agree as soon as they agree on the
generating family `recoverTopMap A M m`. -/
lemma linearMap_ext_of_eq_on_recoverTopMap
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    {P : Type*} [AddCommGroup P] [Module (realC A).R₂ P]
    {L₁ L₂ : π₂s (realC A) M.M →ₗ[(realC A).R₂] P}
    (h : ∀ m : M.M, L₁ (recoverTopMap A M m) = L₂ (recoverTopMap A M m)) :
    L₁ = L₂ :=
  M.ext_of_delta h

end RecoverMapLemmas

section Naturality

variable (A : Type*) [CommRing A]

/-- Naturality of `π₁₃star` with respect to a base-changed linear map. -/
lemma baseChangeMap_ρ₃_π₁₃star {M N : Type*} [AddCommGroup M]
    [Module (realC A).R₁ M] [AddCommGroup N] [Module (realC A).R₁ N]
    (f : M →ₗ[(realC A).R₁] N) (x : π₂s (realC A) M) :
    baseChangeMap (realC A).ρ₃ f (π₁₃star A M x) =
      π₁₃star A N (baseChangeMap (realC A).π₂ f x) :=
  (baseChangeAlongHom_baseChangeMap (realC A).π₂ (realC A).π₁₃
    (realC A).ρ₃_eq_π₁₃_π₂.symm f x).symm

/-- `π₁₃star` sends the generator `oneTmulπ₂ m` to the pure tensor `1 ⊗ m` in
`ρ₃^* M`. -/
lemma π₁₃star_oneTmulπ₂ {M : Type*} [AddCommGroup M] [Module (realC A).R₁ M] (m : M) :
    letI : Algebra (realC A).R₁ (realC A).R₃ := (realC A).ρ₃.toAlgebra
    π₁₃star A M (oneTmulπ₂ (A := A) M m) = (1 : (realC A).R₃) ⊗ₜ[(realC A).R₁] m := by
  rw [π₁₃star_eq_natExt, oneTmulπ₂_apply, natExt_tmul, map_one]

end Naturality

section RecoverBottomMapGeneric

variable {C : CosimplicialRing}

/-- The natural extension along `π₁₂` carries the `R₂`-action to the `R₃`-action
through `π₁₂`. -/
lemma natExt_smul_π₁₂_generic (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (r : C.R₂) (x : π₂s C M) :
    natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M (r • x) =
      C.π₁₂ r • natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M x := by
  let : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
  let : Algebra C.R₁ C.R₃ := C.ρ₂.toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
      have hl : r • (s ⊗ₜ[C.R₁] m) = (r * s) ⊗ₜ[C.R₁] m := by
        rw [TensorProduct.smul_tmul', smul_eq_mul]
      have hr : C.π₁₂ r • (C.π₁₂ s ⊗ₜ[C.R₁] m) = (C.π₁₂ r * C.π₁₂ s) ⊗ₜ[C.R₁] m := by
        rw [TensorProduct.smul_tmul', smul_eq_mul]
      rw [hl, natExt_tmul, natExt_tmul, hr, map_mul]
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]

/-- Naturality of the scalar extension `natExt π₂ π₂₃` under base change. -/
lemma baseChangeMap_ρ₃_natExt_π₂₃_generic
    {M N : Type*} [AddCommGroup M] [Module C.R₁ M] [AddCommGroup N] [Module C.R₁ N]
    (f : M →ₗ[C.R₁] N) (y : π₂s C M) :
    baseChangeMap C.ρ₃ f (natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M y) =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm N (baseChangeMap C.π₂ f y) :=
  (baseChangeAlongHom_baseChangeMap C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm f y).symm

/-- `pullbackMap₂₃` intertwines the `π₂₃`-extensions of a `π₁`-generator and the
corresponding `π₂`-element through `φ`.  Stated over an abstract `C` so that a
concrete `realC` instantiation is a pure substitution (no kernel reduction of the
heavy `pullbackMap` body). -/
lemma recoverBottomMapGeneric_natExt_oneTmul (M : DescentDatum C) (w : π₁s C M.M) :
    pullbackMap₂₃ C M.M M.φ (natExt C.π₁ C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm M.M w) =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M (M.φ w) :=
  pullbackMap_natExt C.π₁ C.π₂ C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm M.M M.φ w

/-- The two `π₁₂`/`π₂₃`-extensions of `1 ⊗ m` agree (both equal `1 ⊗ m` in
`ρ₂^* M`). -/
lemma natExt_π₁₂_oneTmul_eq (M : Type*) [AddCommGroup M] [Module C.R₁ M] (m : M) :
    natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M
        (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; TensorProduct.mk C.R₁ C.R₂ M 1 m) =
      natExt C.π₁ C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm M
        (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; TensorProduct.mk C.R₁ C.R₂ M 1 m) := by
  simp only [TensorProduct.mk_apply]
  rw [natExt_tmul, natExt_tmul, map_one, map_one]

/-- Generic bottom-row generator formula: the bottom-row inclusion of `1 ⊗ m` is
the `π₂₃`-extension of the top-row inclusion `φ (1 ⊗ m)`. -/
lemma recoverBottomMapGeneric_oneTmul (M : DescentDatum C) (m : M.M) :
    recoverBottomMapGeneric C M
        (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; TensorProduct.mk C.R₁ C.R₂ M.M 1 m) =
      natExt C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M.M
        (M.φ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; TensorProduct.mk C.R₁ C.R₂ M.M 1 m)) := by
  unfold recoverBottomMapGeneric
  rw [natExt_π₁₂_oneTmul_eq, recoverBottomMapGeneric_natExt_oneTmul]

/-- `recoverBottomMapGeneric` sends `0` to `0`. -/
lemma recoverBottomMapGeneric_zero (M : DescentDatum C) :
    recoverBottomMapGeneric C M 0 = 0 := by
  unfold recoverBottomMapGeneric
  rw [map_zero, map_zero]

/-- `recoverBottomMapGeneric` is additive. -/
lemma recoverBottomMapGeneric_add (M : DescentDatum C) (x y : π₂s C M.M) :
    recoverBottomMapGeneric C M (x + y) =
      recoverBottomMapGeneric C M x + recoverBottomMapGeneric C M y := by
  unfold recoverBottomMapGeneric
  rw [map_add, map_add]

/-- `recoverBottomMapGeneric` is injective, given injectivity of the underlying
natural extension along `π₁₂`. -/
lemma recoverBottomMapGeneric_injective (M : DescentDatum C)
    (hinj : Function.Injective (natExt C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M.M)) :
    Function.Injective (recoverBottomMapGeneric C M) := by
  intro x y h
  unfold recoverBottomMapGeneric at h
  exact hinj ((pullbackMap₂₃ C M.M M.φ).injective h)

/-- `recoverBottomMapGeneric` carries the `R₂`-action through `π₁₂`. -/
lemma recoverBottomMapGeneric_smul (M : DescentDatum C) (r : C.R₂) (x : π₂s C M.M) :
    recoverBottomMapGeneric C M (r • x) = C.π₁₂ r • recoverBottomMapGeneric C M x := by
  unfold recoverBottomMapGeneric
  rw [natExt_smul_π₁₂_generic, map_smul]

end RecoverBottomMapGeneric

section RecoverBottomMapLemmas

variable (A : Type*) [CommRing A]

/-- `recoverBottomMap` sends `0` to `0`. -/
lemma recoverBottomMap_zero (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    recoverBottomMap A M 0 = 0 :=
  recoverBottomMapGeneric_zero M

/-- `recoverBottomMap` is additive. -/
lemma recoverBottomMap_add (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (x y : π₂s (realC A) M.M) :
    recoverBottomMap A M (x + y) = recoverBottomMap A M x + recoverBottomMap A M y :=
  recoverBottomMapGeneric_add M x y

/-- `recoverBottomMap` is injective. -/
lemma recoverBottomMap_injective (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    Function.Injective (recoverBottomMap A M) := by
  change DescentDatum (realC A) at M
  exact recoverBottomMapGeneric_injective (C := realC A) M (natExt_π₁₂_injective A M.M)

/-- `recoverBottomMap` carries the `R₂`-action through `π₁₂`. -/
lemma recoverBottomMap_smul_π₁₂ (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (r : (realC A).R₂) (x : π₂s (realC A) M.M) :
    recoverBottomMap A M (r • x) = (realC A).π₁₂ r • recoverBottomMap A M x :=
  recoverBottomMapGeneric_smul M r x

/-- The bottom-row inclusion of a `1 ⊗ m` generator is the `π₂₃`-extension of the
top-row inclusion `recoverTopMap A M m`. -/
lemma recoverBottomMap_oneTmulπ₂ (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (m : M.M) :
    recoverBottomMap A M (oneTmulπ₂ (A := A) M.M m) =
      natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M.M
        (recoverTopMap A M m) := by
  rw [recoverBottomMap_apply, recoverTopMap_apply]
  exact recoverBottomMapGeneric_oneTmul M m

end RecoverBottomMapLemmas

/-- The bottom inclusion, semilinear along `π₁₂` before specializing the diagram. -/
noncomputable def recoverBottomSemilinearMapGeneric (C : CosimplicialRing) (M : DescentDatum C) :
    π₂s C M.M →ₛₗ[C.π₁₂] ρ₃s C M.M where
  toFun := recoverBottomMapGeneric C M
  map_add' := recoverBottomMapGeneric_add M
  map_smul' := recoverBottomMapGeneric_smul M

lemma recoverBottomSemilinearMapGeneric_apply (C : CosimplicialRing) (M : DescentDatum C)
    (x : π₂s C M.M) :
    recoverBottomSemilinearMapGeneric C M x = recoverBottomMapGeneric C M x := rfl

variable (A : Type*) [CommRing A] (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)

/-- The top inclusion `m ↦ φ (1 ⊗ m)`, semilinear along the first face. -/
noncomputable def recoverTopSemilinearMap : M.M →ₛₗ[(realC A).π₁] π₂s (realC A) M.M :=
  M.delta

lemma recoverTopSemilinearMap_apply (m : M.M) :
    recoverTopSemilinearMap A M m = recoverTopMap A M m := rfl

/-- The bottom inclusion for real Novikov descent data. -/
noncomputable def recoverBottomSemilinearMap :
    π₂s (realC A) M.M →ₛₗ[(realC A).π₁₂] ρ₃s (realC A) M.M :=
  recoverBottomSemilinearMapGeneric (realC A) M

lemma recoverBottomSemilinearMap_apply (x : π₂s (realC A) M.M) :
    recoverBottomSemilinearMap A M x = recoverBottomMap A M x := rfl

lemma recoverTopSemilinearMap_injective : Function.Injective (recoverTopSemilinearMap A M) :=
  recoverTopMap_injective A M

lemma recoverBottomSemilinearMap_injective : Function.Injective (recoverBottomSemilinearMap A M) :=
  recoverBottomMap_injective A M

end Novikov.Descent
