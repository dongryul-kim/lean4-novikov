module

public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (coefficient maps)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (endomorphism comparison)
public import Novikov.Series.Module.Compatibility
public import Novikov.Series.Module.BaseChange -- shake: keep (series coordinates)
public import Novikov.Series.Map -- shake: keep (coefficient maps)
public import Novikov.Series.Substitute -- shake: keep (face substitutions)
public import Mathlib.Algebra.Module.FinitePresentation -- shake: keep (finite presentation)

/-!
# Normalized endomorphism base change

This file defines normalized base change of endomorphisms, its coefficient
naturality, and its specializations to the five Čech face maps.
-/

@[expose] public section

namespace Novikov.Descent

open Novikov Novikov.LinearAlgebra TensorProduct

/-- Base change an endomorphism and conjugate by the canonical cancellation
isomorphism to retain the normalized tensor presentation. -/
noncomputable def normalizedEndBaseChange
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (P : FiniteProjectiveModule A) :
    Module.End R (R ⊗[A] P.M) →+* Module.End S (S ⊗[A] P.M) := by
  letI : Algebra R S := f.toRingHom.toAlgebra
  letI : IsScalarTower A R S :=
    IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  let e : S ⊗[R] (R ⊗[A] P.M) ≃ₗ[S] S ⊗[A] P.M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A R S S P.M
  exact e.conjRingEquiv.toRingHom.comp
    (Module.End.baseChangeHom R S (R ⊗[A] P.M)).toRingHom

/-- The tensor-Hom base-change equivalence intertwines extension of the ring
factor with normalized endomorphism base change. -/
theorem homBaseChangeEquiv_normalizedEndBaseChange
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (P : FiniteProjectiveModule A)
    (x : R ⊗[A] Module.End A P.M) :
    homBaseChangeEquiv (R := A) (M := P.M) (N := P.M) S
        (Novikov.LinearAlgebra.algebraTensorMap f (Module.End A P.M) x) =
      normalizedEndBaseChange f P
        (homBaseChangeEquiv (R := A) (M := P.M) (N := P.M) R x) := by
  let : Algebra R S := f.toRingHom.toAlgebra
  let : IsScalarTower A R S :=
    IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r u =>
      simp only [Novikov.LinearAlgebra.algebraTensorMap_tmul, homBaseChangeEquiv_tmul]
      rw [normalizedEndBaseChange]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
      apply LinearMap.ext
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
      | tmul s z =>
          change (f r • LinearMap.baseChange S u) (s ⊗ₜ[A] z) =
            ((TensorProduct.AlgebraTensorModule.cancelBaseChange A R S S P.M).conjRingEquiv
              (LinearMap.baseChange S (r • LinearMap.baseChange R u))) (s ⊗ₜ[A] z)
          rw [LinearEquiv.conjRingEquiv_apply_apply]
          rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
          change f r • (s ⊗ₜ[A] u z) =
            (TensorProduct.AlgebraTensorModule.cancelBaseChange A R S S P.M)
              (LinearMap.baseChange S (r • LinearMap.baseChange R u)
                (s ⊗ₜ[R] (1 ⊗ₜ[A] z)))
          rw [LinearMap.baseChange_tmul, LinearMap.smul_apply,
            LinearMap.baseChange_tmul]
          simp only [TensorProduct.smul_tmul']
          rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
          simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
            RingHom.id_apply, AlgHom.toRingHom_eq_coe, mul_one]
          rfl

local notation "Γ" => (⊤ : AddSubgroup ℝ)

/-- Endomorphisms of the scalar extension of `P` to the variables indexed by `ι`. -/
abbrev NormalizedEnd {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)
    (ι : Type*) [Fintype ι] :=
  Module.End (NovikovSeries Γ ι A) (NovikovSeries Γ ι A ⊗[A] P.M)

section Series

variable {A B ι κ : Type*} [CommRing A] [CommRing B] [Fintype ι] [Fintype κ]
  (P : FiniteProjectiveModule A)

/-- Read normalized endomorphisms as series of coefficient endomorphisms. -/
noncomputable def normalizedEndSeriesEquiv (ι : Type*) [Fintype ι] :
    NormalizedEnd P ι ≃ₗ[NovikovSeries Γ ι A] NovikovSeries Γ ι (Module.End A P.M) :=
  letI := Module.finitePresentation_of_projective A (Module.End A P.M)
  (homBaseChangeEquiv (R := A) (M := P.M) (N := P.M) (NovikovSeries Γ ι A)).symm.trans
    (novikovModuleBaseChangeEquiv Γ)

/-- Substitution on the series presentation is normalized pullback. -/
lemma normalizedEndSeriesEquiv_substitute (f : ι → κ) (δ : NormalizedEnd P ι) :
    normalizedEndSeriesEquiv P κ (normalizedEndBaseChange (substituteAlgHom f) P δ) =
      substitute f (normalizedEndSeriesEquiv P ι δ) := by
  obtain ⟨t, rfl⟩ :=
    (homBaseChangeEquiv (R := A) (M := P.M) (N := P.M) (NovikovSeries Γ ι A)).surjective δ
  rw [← homBaseChangeEquiv_normalizedEndBaseChange]
  simp only [normalizedEndSeriesEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  let := Module.finitePresentation_of_projective A (Module.End A P.M)
  exact novikovModuleBaseChangeEquiv_substitute (M := Module.End A P.M) f t

/-- Reduction of normalized endomorphisms acts coefficientwise on their series. -/
lemma normalizedEndSeriesEquiv_coefficientEndBaseChange (q : A →+* B) (δ : NormalizedEnd P ι) :
    normalizedEndSeriesEquiv (P.baseChange q) ι (coefficientEndBaseChange q P δ) =
      Novikov.map (endBaseChangeSemilinear q P).toAddMonoidHom
        (normalizedEndSeriesEquiv P ι δ) := by
  obtain ⟨t, rfl⟩ :=
    (homBaseChangeEquiv (R := A) (M := P.M) (N := P.M) (NovikovSeries Γ ι A)).surjective δ
  rw [← homBaseChangeEquiv_coefficient_naturality]
  simp only [normalizedEndSeriesEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact novikovModuleBaseChangeEquiv_coefficient_naturality q P t

end Series

/-- Normalized endomorphism pullback along a substitution commutes with
coefficient base change. -/
theorem normalizedEndBaseChange_coefficient_naturality
    {C D ι κ : Type*} [CommRing C] [CommRing D] [Fintype ι] [Fintype κ]
    (q : C →+* D) (P : FiniteProjectiveModule C) (f : ι → κ)
    (δ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) ι C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] P.M)) :
    Novikov.coefficientEndBaseChange (ι := κ) q P
        (normalizedEndBaseChange (substituteAlgHom f) P δ) =
      normalizedEndBaseChange (substituteAlgHom f) (P.baseChange q)
        (Novikov.coefficientEndBaseChange (ι := ι) q P δ) := by
  apply (normalizedEndSeriesEquiv (P.baseChange q) κ).injective
  rw [normalizedEndSeriesEquiv_coefficientEndBaseChange, normalizedEndSeriesEquiv_substitute,
    normalizedEndSeriesEquiv_substitute, normalizedEndSeriesEquiv_coefficientEndBaseChange]
  exact map_substitute _ _ _

/-- A normalized endomorphism that vanishes after coefficient base change
continues to vanish after substitution. -/
theorem normalizedEndBaseChange_coefficient_eq_zero
    {C D ι κ : Type*} [CommRing C] [CommRing D]
    [Fintype ι] [Fintype κ]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (f : ι → κ)
    (δ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) ι C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] P.M))
    (hδq : Novikov.coefficientEndBaseChange (ι := ι) q P δ = 0) :
    Novikov.coefficientEndBaseChange (ι := κ) q P
      (normalizedEndBaseChange (substituteAlgHom f) P δ) = 0 := by
  rw [normalizedEndBaseChange_coefficient_naturality]
  rw [hδq, map_zero]

section Faces

variable {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)

/-- Pullback to the first variable. -/
noncomputable def π₁End : NormalizedEnd P Unit →+* NormalizedEnd P (Fin 2) :=
  normalizedEndBaseChange (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) P

/-- Pullback to the second variable. -/
noncomputable def π₂End : NormalizedEnd P Unit →+* NormalizedEnd P (Fin 2) :=
  normalizedEndBaseChange (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) P

/-- Pullback to variables one and two. -/
noncomputable def π₁₂End : NormalizedEnd P (Fin 2) →+* NormalizedEnd P (Fin 3) :=
  normalizedEndBaseChange (substituteAlgHom Fin.castSucc) P

/-- Pullback to variables one and three. -/
noncomputable def π₁₃End : NormalizedEnd P (Fin 2) →+* NormalizedEnd P (Fin 3) :=
  normalizedEndBaseChange (substituteAlgHom (Fin.succAbove 1)) P

/-- Pullback to variables two and three. -/
noncomputable def π₂₃End : NormalizedEnd P (Fin 2) →+* NormalizedEnd P (Fin 3) :=
  normalizedEndBaseChange (substituteAlgHom Fin.succ) P

end Faces

end Novikov.Descent
