module

import Novikov.Descent.Abstract.Constant -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.Descent -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.Transport
public import Novikov.Descent.Basic
public import Novikov.Descent.Normalization.EndBaseChange
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (cancellation in towers)
public import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
public import Novikov.Series.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.OneVar.Basic
public import Novikov.Series.Ring -- shake: keep (direct API dependency)
public import Novikov.Series.Substitute -- shake: keep (direct API dependency)
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.IsTensorProduct

/-!
# Normalized descent endomorphisms

The constant datum uses scalar extension along `algebraMapNovikov`, whereas the normalized
coordinates use the coefficientwise algebra structure. These actions agree but are not
definitionally equal. We compare the two presentations by cancellation, and use compatibility
of cancellation with further base change to transport the Čech cocycle.
-/

@[expose] public section

namespace Novikov.Descent

open Novikov Novikov.LinearAlgebra TensorProduct Abstract

/-- Cancel an intermediate Novikov scalar extension along a map preserving constants. -/
noncomputable def constantCancelHom {A ι κ : Type*} [CommRing A] [Fintype ι] [Fintype κ]
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A →+* NovikovSeries (⊤ : AddSubgroup ℝ) κ A)
    (hf : f.comp algebraMapNovikov = algebraMapNovikov) (P : FiniteProjectiveModule A) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι A
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
    letI : Algebra A R := algebraMapNovikov.toAlgebra
    letI : Algebra R S := f.toAlgebra
    (S ⊗[R] baseChangeAlong (algebraMapNovikov : A →+* R) P.M) ≃ₗ[S] S ⊗[A] P.M :=
  baseChangeAssocToAlgebra (A := A) (B := NovikovSeries (⊤ : AddSubgroup ℝ) ι A)
    (C := NovikovSeries (⊤ : AddSubgroup ℝ) κ A) algebraMapNovikov f hf P.M

variable {A : Type*} [CommRing A]

lemma realC_π₁_preserves_constants :
    (realC A).π₁.comp algebraMapNovikov = algebraMapNovikov :=
  substituteRingHom_comp_algebraMapNovikov (fun _ : Unit => (0 : Fin 2))

lemma realC_π₂_preserves_constants :
    (realC A).π₂.comp algebraMapNovikov = algebraMapNovikov :=
  substituteRingHom_comp_algebraMapNovikov (fun _ : Unit => (1 : Fin 2))

/-- Identify the first pullback of a constant real Novikov module with its
canonical level-two tensor presentation. -/
noncomputable def realConstantPullbackπ₁Equiv (P : FiniteProjectiveModule A) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) Unit A
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A
    letI : Algebra A R := algebraMapNovikov.toAlgebra
    letI : Algebra R S := (substituteRingHom (fun _ : Unit => (0 : Fin 2))).toAlgebra
    (S ⊗[R] baseChangeAlong (algebraMapNovikov : A →+* R) P.M) ≃ₗ[S] S ⊗[A] P.M :=
  constantCancelHom (realC A).π₁ realC_π₁_preserves_constants P

/-- Identify the second pullback of a constant real Novikov module with its
canonical level-two tensor presentation. -/
noncomputable def realConstantPullbackπ₂Equiv (P : FiniteProjectiveModule A) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) Unit A
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A
    letI : Algebra A R := algebraMapNovikov.toAlgebra
    letI : Algebra R S := (substituteRingHom (fun _ : Unit => (1 : Fin 2))).toAlgebra
    (S ⊗[R] baseChangeAlong (algebraMapNovikov : A →+* R) P.M) ≃ₗ[S] S ⊗[A] P.M :=
  constantCancelHom (realC A).π₂ realC_π₂_preserves_constants P

/-- Normalize a descent isomorphism on the constant underlying module as an
endomorphism of the canonical level-two tensor presentation. -/
noncomputable def normalizedPhi (P : FiniteProjectiveModule A)
    (φ : π₁s (realC A) ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M ≃ₗ[(realC A).R₂]
      π₂s (realC A) ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A ⊗[A] P.M) :=
  (realConstantPullbackπ₂Equiv P).toLinearMap ∘ₗ
    φ.toLinearMap ∘ₗ (realConstantPullbackπ₁Equiv P).symm.toLinearMap

/-- Identify the underlying module of constant real Novikov descent with its
canonical coefficient-normalized tensor presentation. -/
noncomputable def realConstantModuleEquiv (P : FiniteProjectiveModule A) :
    let R := RealNovikovSeries A
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    letI : Module R K.M := K.instModule
    K.M ≃ₗ[R] R ⊗[A] P.M :=
  baseChangeAlongAlgebraMapEquiv A (RealNovikovSeries A) P.M

section Coordinates

variable {κ : Type*} [Fintype κ]
  (f : RealNovikovSeries A →+* NovikovSeries (⊤ : AddSubgroup ℝ) κ A)
  (hf : f.comp algebraMapNovikov = algebraMapNovikov) (P : FiniteProjectiveModule A)

/-- Changing to coefficientwise coordinates before pulling back gives the same cancellation
as pulling back the constant datum directly. Compare the inverses on the generators. -/
private theorem realConstantModuleEquiv_pullback :
    let R := RealNovikovSeries A
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
    letI := f.toAlgebra
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    letI : Module R K.M := K.instModule
    let B := LinearEquiv.baseChange R S _ _ (realConstantModuleEquiv P)
    B.symm.trans (constantCancelHom f hf P) = normalizedCancelHom f hf P := by
  let R := RealNovikovSeries A
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
  let := f.toAlgebra
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.toLinearMap_injective
  apply (TensorProduct.isBaseChange A P.M S).algHom_ext
  intro p
  exact congrArg (TensorProduct.mk R S (R ⊗[A] P.M) 1)
    (baseChangeAlongAlgebraMapEquiv_tmul A R P.M 1 p)

/-- On the first face, changing coordinates identifies the two cancellation maps. -/
theorem realConstantModuleEquiv_pullbackπ₁ :
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    let Y := RealNovikovSeries A ⊗[A] P.M
    letI : Module (realC A).R₁ Y := (inferInstance : Module (RealNovikovSeries A) Y)
    letI := (realC A).π₁.toAlgebra
    (realConstantPullbackπ₁Equiv P).toLinearMap ∘ₗ
        (K.transportπ₁Equiv (realConstantModuleEquiv P)).symm.toLinearMap =
      (normalizedCancelHom (realC A).π₁ realC_π₁_preserves_constants P).toLinearMap :=
  congrArg LinearEquiv.toLinearMap
    (realConstantModuleEquiv_pullback (realC A).π₁ realC_π₁_preserves_constants P)

/-- On the second face, changing coordinates identifies the two cancellation maps. -/
theorem realConstantModuleEquiv_pullbackπ₂ :
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    let Y := RealNovikovSeries A ⊗[A] P.M
    letI : Module (realC A).R₁ Y := (inferInstance : Module (RealNovikovSeries A) Y)
    letI := (realC A).π₂.toAlgebra
    (realConstantPullbackπ₂Equiv P).toLinearMap ∘ₗ
        (K.transportπ₂Equiv (realConstantModuleEquiv P)).symm.toLinearMap =
      (normalizedCancelHom (realC A).π₂ realC_π₂_preserves_constants P).toLinearMap :=
  congrArg LinearEquiv.toLinearMap
    (realConstantModuleEquiv_pullback (realC A).π₂ realC_π₂_preserves_constants P)

private theorem constantCancelHom_tmul_right (s : NovikovSeries (⊤ : AddSubgroup ℝ) κ A)
    (x : ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    let R := RealNovikovSeries A
    letI := f.toAlgebra
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    letI : Module R K.M := K.instModule
    letI : Module R (baseChangeAlong (algebraMapNovikov : A →+* R) P.M) := K.instModule
    constantCancelHom f hf P (s ⊗ₜ[R] x) =
      s • TensorProduct.map (constantPreservingAlgHom f hf).toLinearMap LinearMap.id
        (realConstantModuleEquiv P x) := by
  let R := RealNovikovSeries A
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
  let := f.toAlgebra
  let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
  let : Module R K.M := K.instModule
  let b := realConstantModuleEquiv P
  let B := LinearEquiv.baseChange R S _ _ b
  have h := normalizedCancelHom_tmul_right f hf P s (b x)
  rw [← realConstantModuleEquiv_pullback f hf P] at h
  change constantCancelHom f hf P (B.symm (B (s ⊗ₜ[R] x))) = _ at h
  rw [B.symm_apply_apply] at h
  exact h

/-- Pulling back along the first face extends the ring factor by first-variable substitution. -/
theorem realConstantPullbackπ₁Equiv_tmul_right
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A)
    (x : ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    let D := realC A
    letI : Algebra D.R₁ (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) := D.π₁.toAlgebra
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    letI : Module D.R₁ (baseChangeAlong (algebraMapNovikov : A →+* D.R₁) P.M) := K.instModule
    realConstantPullbackπ₁Equiv P ((show D.R₂ from s) ⊗ₜ[D.R₁] x) =
      s • TensorProduct.map (substituteAlgHom (fun _ : Unit => (0 : Fin 2))).toLinearMap
        LinearMap.id ((realConstantModuleEquiv P).toFun x) :=
  constantCancelHom_tmul_right (realC A).π₁ realC_π₁_preserves_constants P s x

/-- Pulling back along the second face extends the ring factor by second-variable substitution. -/
theorem realConstantPullbackπ₂Equiv_tmul_right
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A)
    (x : ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    let D := realC A
    letI : Algebra D.R₁ (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) := D.π₂.toAlgebra
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    letI : Module D.R₁ (baseChangeAlong (algebraMapNovikov : A →+* D.R₁) P.M) := K.instModule
    realConstantPullbackπ₂Equiv P ((show D.R₂ from s) ⊗ₜ[D.R₁] x) =
      s • TensorProduct.map (substituteAlgHom (fun _ : Unit => (1 : Fin 2))).toLinearMap
        LinearMap.id ((realConstantModuleEquiv P).toFun x) :=
  constantCancelHom_tmul_right (realC A).π₂ realC_π₂_preserves_constants P s x

/-- Base change respects conjugation by a compatible change of coordinates. -/
private theorem baseChange_conj {R S X Y V : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup V] [Module S V]
    {b : X ≃ₗ[R] Y} {a : S ⊗[R] X ≃ₗ[S] V} {e : S ⊗[R] Y ≃ₗ[S] V}
    (h : (LinearEquiv.baseChange R S X Y b).symm.trans a = e) (ξ : Y ≃ₗ[R] Y) :
    e.toLinearMap ∘ₗ ξ.toLinearMap.baseChange S ∘ₗ e.symm.toLinearMap =
      a.toLinearMap ∘ₗ (LinearEquiv.baseChange R S X X (b.trans (ξ.trans b.symm))).toLinearMap ∘ₗ
        a.symm.toLinearMap := by
  rw [← h, LinearEquiv.baseChange_trans, LinearEquiv.baseChange_trans, LinearEquiv.baseChange_symm]
  rfl

variable (ξ : (RealNovikovSeries A ⊗[A] P.M) ≃ₗ[RealNovikovSeries A]
  (RealNovikovSeries A ⊗[A] P.M))

/-- Normalized pullback along the first face is conjugate to pullback on the
constant descent module through `realConstantModuleEquiv`. -/
theorem π₁End_eq_conj :
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    let b := realConstantModuleEquiv P
    let ξK := b.trans (ξ.trans b.symm)
    π₁End P ξ.toLinearMap =
      (realConstantPullbackπ₁Equiv P).toLinearMap ∘ₗ
        (K.transportπ₁Equiv ξK).toLinearMap ∘ₗ
          (realConstantPullbackπ₁Equiv P).symm.toLinearMap :=
  letI : Algebra (RealNovikovSeries A) (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) :=
    (realC A).π₁.toAlgebra
  let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
  letI : Module (RealNovikovSeries A) K.M := K.instModule
  baseChange_conj (realConstantModuleEquiv_pullback (realC A).π₁ realC_π₁_preserves_constants P) ξ

/-- Normalized pullback along the second face is conjugate to pullback on the
constant descent module through `realConstantModuleEquiv`. -/
theorem π₂End_eq_conj :
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    let b := realConstantModuleEquiv P
    let ξK := b.trans (ξ.trans b.symm)
    π₂End P ξ.toLinearMap =
      (realConstantPullbackπ₂Equiv P).toLinearMap ∘ₗ
        (K.transportπ₂Equiv ξK).toLinearMap ∘ₗ
          (realConstantPullbackπ₂Equiv P).symm.toLinearMap :=
  letI : Algebra (RealNovikovSeries A) (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A) :=
    (realC A).π₂.toAlgebra
  let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
  letI : Module (RealNovikovSeries A) K.M := K.instModule
  baseChange_conj (realConstantModuleEquiv_pullback (realC A).π₂ realC_π₂_preserves_constants P) ξ

end Coordinates

/-- Normalization commutes with pullback: the two outer changes of coordinates are
precisely the two sides of the base-change tetrahedron. -/
private theorem normalized_pullback {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (i : A →+* R) (f₁ f₂ : R →+* S) (g : S →ₐ[A] T)
    {k₁ k₂ : R →+* T} (h₁ : g.toRingHom.comp f₁ = k₁) (h₂ : g.toRingHom.comp f₂ = k₂)
    (hf₁ : f₁.comp i = algebraMap A S) (hf₂ : f₂.comp i = algebraMap A S)
    (hk₁ : k₁.comp i = algebraMap A T) (hk₂ : k₂.comp i = algebraMap A T)
    (P : FiniteProjectiveModule A)
    (φ : baseChangeAlong f₁ (baseChangeAlong i P.M) ≃ₗ[S]
      baseChangeAlong f₂ (baseChangeAlong i P.M)) :
    let a₁ := baseChangeAssocToAlgebra i f₁ hf₁ P.M
    let a₂ := baseChangeAssocToAlgebra i f₂ hf₂ P.M
    let b₁ := baseChangeAssocToAlgebra i k₁ hk₁ P.M
    let b₂ := baseChangeAssocToAlgebra i k₂ hk₂ P.M
    normalizedEndBaseChange g P (a₂.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ a₁.symm.toLinearMap) =
      b₂.toLinearMap ∘ₗ (pullbackMap f₁ f₂ g.toRingHom h₁ h₂ _ _ φ).toLinearMap ∘ₗ
        b₁.symm.toLinearMap := by
  intro a₁ a₂ b₁ b₂
  let := g.toRingHom.toAlgebra
  let : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  let c := AlgebraTensorModule.cancelBaseChange A S T T P.M
  let d₁ := baseChangeAssocOfEq f₁ g.toRingHom h₁ (baseChangeAlong i P.M)
  let d₂ := baseChangeAssocOfEq f₂ g.toRingHom h₂ (baseChangeAlong i P.M)
  change (c.symm.trans ((LinearEquiv.baseChange S T _ _
      (a₁.symm.trans (φ.trans a₂))).trans c)).toLinearMap =
    ((d₁.trans b₁).symm.trans ((LinearEquiv.baseChange S T _ _ φ).trans (d₂.trans b₂))).toLinearMap
  rw [LinearEquiv.baseChange_trans, LinearEquiv.baseChange_trans, LinearEquiv.baseChange_symm,
    ← baseChangeAssocToAlgebra_trans i f₁ g h₁ hf₁ hk₁ P.M,
    ← baseChangeAssocToAlgebra_trans i f₂ g h₂ hf₂ hk₂ P.M]
  rfl

private theorem conjugated_cocycle
    {R X₁ X₂ X₃ V : Type*} [CommRing R]
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup X₃] [Module R X₃] [AddCommGroup V] [Module R V]
    (b₁ : X₁ ≃ₗ[R] V) (b₂ : X₂ ≃ₗ[R] V) (b₃ : X₃ ≃ₗ[R] V)
    (f₁₂ : X₁ ≃ₗ[R] X₂) (f₂₃ : X₂ ≃ₗ[R] X₃) (f₁₃ : X₁ ≃ₗ[R] X₃)
    (h : f₁₂.trans f₂₃ = f₁₃) :
    (b₃.toLinearMap ∘ₗ f₂₃.toLinearMap ∘ₗ b₂.symm.toLinearMap) ∘ₗ
        (b₂.toLinearMap ∘ₗ f₁₂.toLinearMap ∘ₗ b₁.symm.toLinearMap) =
      b₃.toLinearMap ∘ₗ f₁₃.toLinearMap ∘ₗ b₁.symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact congrArg b₃ (LinearEquiv.congr_fun h (b₁.symm x))

/-- The normalized endomorphism attached to a descent isomorphism satisfies
the multiplicative Čech cocycle identity. -/
theorem normalizedPhi_cocycle (P : FiniteProjectiveModule A)
    (φ : π₁s (realC A) ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M ≃ₗ[(realC A).R₂]
      π₂s (realC A) ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M)
    (hφ : (pullbackMap₁₂ (realC A) _ φ).trans (pullbackMap₂₃ (realC A) _ φ) =
      pullbackMap₁₃ (realC A) _ φ) :
    π₂₃End P (normalizedPhi P φ) ∘ₗ π₁₂End P (normalizedPhi P φ) =
      π₁₃End P (normalizedPhi P φ) := by
  let C := realC A
  let i : A →+* RealNovikovSeries A := algebraMapNovikov
  let : Algebra A C.R₂ := (inferInstance : Algebra A (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A))
  let : Algebra A C.R₃ := (inferInstance : Algebra A (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) A))
  have h₁ : C.ρ₁.comp i = algebraMapNovikov :=
    RingHom.ext fun a => (novikovCosimplicialRing_ρ₁_eq_substitute (⊤ : AddSubgroup ℝ)
      (algebraMapNovikov a)).trans (substitute_algebraMap _ a)
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
  have h₂ : C.ρ₂.comp i = algebraMapNovikov := E.ρ₂_comp_π₀_eq.trans h₁
  have h₃ : C.ρ₃.comp i = algebraMapNovikov := E.ρ₃_comp_π₀_eq.trans h₁
  let b₁ := constantCancelHom C.ρ₁ h₁ P
  let b₂ := constantCancelHom C.ρ₂ h₂ P
  let b₃ := constantCancelHom C.ρ₃ h₃ P
  have h₁₂ : π₁₂End P (normalizedPhi P φ) =
      b₂.toLinearMap ∘ₗ (pullbackMap₁₂ C _ φ).toLinearMap ∘ₗ b₁.symm.toLinearMap :=
    normalized_pullback i C.π₁ C.π₂ (substituteAlgHom Fin.castSucc)
      C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm realC_π₁_preserves_constants
      realC_π₂_preserves_constants h₁ h₂ P φ
  have h₁₃ : π₁₃End P (normalizedPhi P φ) =
      b₃.toLinearMap ∘ₗ (pullbackMap₁₃ C _ φ).toLinearMap ∘ₗ b₁.symm.toLinearMap :=
    normalized_pullback i C.π₁ C.π₂ (substituteAlgHom (Fin.succAbove 1))
      C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm realC_π₁_preserves_constants
      realC_π₂_preserves_constants h₁ h₃ P φ
  have h₂₃ : π₂₃End P (normalizedPhi P φ) =
      b₃.toLinearMap ∘ₗ (pullbackMap₂₃ C _ φ).toLinearMap ∘ₗ b₂.symm.toLinearMap :=
    normalized_pullback i C.π₁ C.π₂ (substituteAlgHom Fin.succ) rfl rfl
      realC_π₁_preserves_constants realC_π₂_preserves_constants h₂ h₃ P φ
  rw [h₂₃, h₁₂, h₁₃]
  exact conjugated_cocycle b₁ b₂ b₃ _ _ _ hφ

end Novikov.Descent
