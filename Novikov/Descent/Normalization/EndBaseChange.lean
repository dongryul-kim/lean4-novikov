module

public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (coefficient maps)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (endomorphism comparison)
public import Novikov.Series.Module.Compatibility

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
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
  let x := (homBaseChangeEquiv (R := C) (M := P.M) (N := P.M) R).symm δ
  have hx : homBaseChangeEquiv (R := C) (M := P.M) (N := P.M) R x = δ :=
    LinearEquiv.apply_symm_apply _ δ
  rw [← hx]
  rw [← homBaseChangeEquiv_normalizedEndBaseChange]
  rw [← Novikov.homBaseChangeEquiv_coefficient_naturality]
  rw [Novikov.coefficientTensorMap_algebraTensorMap]
  rw [homBaseChangeEquiv_normalizedEndBaseChange]
  rw [Novikov.homBaseChangeEquiv_coefficient_naturality]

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

/-- Normalized endomorphism pullback along the first level-one face map. -/
noncomputable def π₁End {C : Type*} [CommRing C]
    (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M) :=
  normalizedEndBaseChange
    (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) P

/-- Normalized endomorphism pullback along the second level-one face map. -/
noncomputable def π₂End {C : Type*} [CommRing C]
    (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M) :=
  normalizedEndBaseChange
    (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) P

/-- Normalized endomorphism pullback along the `12` level-two face map. -/
noncomputable def π₁₂End {C : Type*} [CommRing C]
    (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C ⊗[C] P.M) :=
  normalizedEndBaseChange (substituteAlgHom Fin.castSucc) P

/-- Normalized endomorphism pullback along the `13` level-two face map. -/
noncomputable def π₁₃End {C : Type*} [CommRing C]
    (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C ⊗[C] P.M) :=
  normalizedEndBaseChange (substituteAlgHom (Fin.succAbove 1)) P

/-- Normalized endomorphism pullback along the `23` level-two face map. -/
noncomputable def π₂₃End {C : Type*} [CommRing C]
    (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C ⊗[C] P.M) :=
  normalizedEndBaseChange (substituteAlgHom Fin.succ) P

/-- For a map `f : R →+* S` of Novikov rings preserving constant series, identify the iterated
base change `S ⊗[R] (R ⊗[A] P.M)` with the direct base change `S ⊗[A] P.M`. -/
noncomputable def normalizedCancelHom
    {A ι κ : Type*} [CommRing A] [Fintype ι] [Fintype κ]
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A →+*
      NovikovSeries (⊤ : AddSubgroup ℝ) κ A)
    (hf : f.comp algebraMapNovikov = algebraMapNovikov)
    (P : FiniteProjectiveModule A) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι A
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
    letI : Algebra R S := f.toAlgebra
    (S ⊗[R] (R ⊗[A] P.M)) ≃ₗ[S] S ⊗[A] P.M := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι A
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
  letI : Algebra R S := f.toAlgebra
  letI : IsScalarTower A R S :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (RingHom.congr_fun hf a).symm)
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange A R S S P.M

/-- Regard a real Novikov ring homomorphism preserving constant coefficients as
an algebra homomorphism over the coefficient ring. -/
def constantPreservingAlgHom
    {A ι κ : Type*} [CommRing A] [Fintype ι] [Fintype κ]
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A →+*
      NovikovSeries (⊤ : AddSubgroup ℝ) κ A)
    (hf : f.comp algebraMapNovikov = algebraMapNovikov) :
    NovikovSeries (⊤ : AddSubgroup ℝ) ι A →ₐ[A]
      NovikovSeries (⊤ : AddSubgroup ℝ) κ A where
  toRingHom := f
  commutes' a := RingHom.congr_fun hf a

/-- Cancelling an iterated constant base change on an outer pure tensor amounts
 to extending the ring factor of the inner tensor. -/
theorem normalizedCancelHom_tmul_right
    {A ι κ : Type*} [CommRing A] [Fintype ι] [Fintype κ]
    (f : NovikovSeries (⊤ : AddSubgroup ℝ) ι A →+*
      NovikovSeries (⊤ : AddSubgroup ℝ) κ A)
    (hf : f.comp algebraMapNovikov = algebraMapNovikov)
    (P : FiniteProjectiveModule A)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) κ A)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι A ⊗[A] P.M) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι A
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
    letI : Algebra R S := f.toAlgebra
    normalizedCancelHom f hf P (s ⊗ₜ[R] x) =
      s • TensorProduct.map (constantPreservingAlgHom f hf).toLinearMap
        LinearMap.id x := by
  let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι A
  let S := NovikovSeries (⊤ : AddSubgroup ℝ) κ A
  let : Algebra R S := f.toAlgebra
  dsimp only
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, hx, hy, map_add, smul_add]
  | tmul r p =>
      rw [normalizedCancelHom,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      rw [TensorProduct.smul_tmul']
      change (f r * s) ⊗ₜ[A] p = (s * f r) ⊗ₜ[A] p
      rw [mul_comm]

end Novikov.Descent
