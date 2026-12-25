module

public import Novikov.Descent.Abstract.Transport
public import Novikov.Descent.Basic -- shake: keep (direct API dependency)
public import Novikov.Descent.CoefficientMap
public import Novikov.Descent.Normalization.EndBaseChange
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.RingTheory.SquareZero -- shake: keep (direct API dependency)
public import Novikov.Series.ModuleBaseChange -- shake: keep (direct API dependency)
public import Novikov.Series.Restrict
public import Novikov.Series.SquareZero -- shake: keep (direct API dependency)
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Square-zero deformations of Novikov descent data

This file develops the additive Čech calculation and the deformation
infrastructure used to lift constant Novikov descent data across square-zero
extensions.
-/

@[expose] public section

namespace Novikov.Descent

open Novikov Novikov.Miscellany TensorProduct

variable {H K : Type*} [AddCommGroup H] [AddCommGroup K]

/-- Compatibility specialization of the generic restriction map to the first
coordinate axis of a two-variable real-exponent series. -/
noncomputable def firstAxis
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) H) :
    NovikovSeries (⊤ : AddSubgroup ℝ) Unit H :=
  Novikov.restrictFirstAxis x

@[simp]
lemma firstAxis_apply
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) H)
    (d : Unit → ↥(⊤ : AddSubgroup ℝ)) :
    (firstAxis x).val d =
      x.val (fun i : Fin 2 => if i = 0 then d () else 0) :=
  Novikov.restrictFirstAxis_apply x d

/-- Restriction to the first axis commutes with additive maps on coefficients. -/
lemma firstAxis_map (f : H →+ K)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) H) :
    firstAxis (Novikov.map f x) = Novikov.map f (firstAxis x) := by
  simpa only [firstAxis] using Novikov.restrictFirstAxis_map f x

private lemma substitute_π₁_apply
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) Unit H)
    (d : Fin 2 → ↥(⊤ : AddSubgroup ℝ)) :
    (substitute (fun _ : Unit => (0 : Fin 2)) x).val d =
      if d 1 = 0 then x.val (fun _ : Unit => d 0) else 0 := by
  rw [substitute_const_apply]
  have hcond : (∀ j : Fin 2, j ≠ 0 → d j = 0) ↔ d 1 = 0 := by
    constructor
    · intro h
      exact h 1 (by decide)
    · intro h j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact h
  simp only [hcond]

private lemma substitute_π₂_apply
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) Unit H)
    (d : Fin 2 → ↥(⊤ : AddSubgroup ℝ)) :
    (substitute (fun _ : Unit => (1 : Fin 2)) x).val d =
      if d 0 = 0 then x.val (fun _ : Unit => d 1) else 0 := by
  rw [substitute_const_apply]
  have hcond : (∀ j : Fin 2, j ≠ 1 → d j = 0) ↔ d 0 = 0 := by
    constructor
    · intro h
      exact h 0 (by decide)
    · intro h j hj
      fin_cases j
      · exact h
      · exact (hj rfl).elim
  simp only [hcond]

private lemma substitute_π₁₂_apply
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) H)
    (d : Fin 3 → ↥(⊤ : AddSubgroup ℝ)) :
    (substitute Fin.castSucc x).val d =
      if d 2 = 0 then x.val (fun i : Fin 2 => d (Fin.castSucc i)) else 0 := by
  rw [substitute_apply_singleton_compl (Fin.castSucc_injective 2) 2 (by decide) x d]

private lemma substitute_π₁₃_apply
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) H)
    (d : Fin 3 → ↥(⊤ : AddSubgroup ℝ)) :
    (substitute (Fin.succAbove 1) x).val d =
      if d 1 = 0 then x.val (fun i : Fin 2 => if i = 0 then d 0 else d 2) else 0 := by
  rw [substitute_apply_singleton_compl Fin.succAbove_right_injective 1 (by decide) x d,
    show (fun i : Fin 2 => d (Fin.succAbove 1 i)) =
      (fun i : Fin 2 => if i = 0 then d 0 else d 2) by ext i; fin_cases i <;> rfl]

private lemma substitute_π₂₃_apply
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) H)
    (d : Fin 3 → ↥(⊤ : AddSubgroup ℝ)) :
    (substitute Fin.succ x).val d =
      if d 0 = 0 then x.val (fun i : Fin 2 => if i = 0 then d 1 else d 2) else 0 := by
  rw [substitute_apply_singleton_compl (fun _ _ h => Fin.succ_injective _ h) 0 (by decide) x d,
    show (fun i : Fin 2 => d (Fin.succ i)) =
      (fun i : Fin 2 => if i = 0 then d 1 else d 2) by ext i; fin_cases i <;> rfl]

/-- Every additive Čech one-cocycle for the real Novikov cover is a
coboundary. -/
theorem additive_cocycle_eq_coboundary
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) H)
    (hx : substitute (Fin.succAbove 1) x =
      substitute Fin.succ x + substitute Fin.castSucc x) :
    x =
      substitute (fun _ : Unit => (0 : Fin 2)) (firstAxis x) -
        substitute (fun _ : Unit => (1 : Fin 2)) (firstAxis x) := by
  have hcoeff (d₃ : Fin 3 → ↥(⊤ : AddSubgroup ℝ)) :
      (substitute (Fin.succAbove 1) x).val d₃ =
        (substitute Fin.succ x).val d₃ + (substitute Fin.castSucc x).val d₃ := by
    have h := congrArg (fun y => y.val d₃) hx
    exact h
  have h_off_axis (a b : ↥(⊤ : AddSubgroup ℝ)) (ha : a ≠ 0) (hb : b ≠ 0) :
      x.val (fun i : Fin 2 => if i = 0 then a else b) = 0 := by
    let d₃ : Fin 3 → ↥(⊤ : AddSubgroup ℝ) :=
      fun i => if i = 0 then a else if i = 1 then 0 else b
    have h := hcoeff d₃
    rw [substitute_π₁₃_apply, substitute_π₂₃_apply, substitute_π₁₂_apply] at h
    simpa [d₃, ha, hb] using h
  have h_origin : x.val (0 : Fin 2 → ↥(⊤ : AddSubgroup ℝ)) = 0 := by
    change x.val (fun _ : Fin 2 => 0) = 0
    let d₃ : Fin 3 → ↥(⊤ : AddSubgroup ℝ) := 0
    have h := hcoeff d₃
    rw [substitute_π₁₃_apply, substitute_π₂₃_apply, substitute_π₁₂_apply] at h
    have h' : x.val (fun _ : Fin 2 => 0) =
        x.val (fun _ : Fin 2 => 0) + x.val (fun _ : Fin 2 => 0) := by
      simpa [d₃] using h
    apply add_left_cancel (a := x.val (fun _ : Fin 2 => 0))
    simpa using h'.symm
  have h_axes (d : ↥(⊤ : AddSubgroup ℝ)) (hd : d ≠ 0) :
      x.val (fun i : Fin 2 => if i = 0 then 0 else d) =
        -x.val (fun i : Fin 2 => if i = 0 then d else 0) := by
    let d₃ : Fin 3 → ↥(⊤ : AddSubgroup ℝ) :=
      fun i => if i = 0 then 0 else if i = 1 then d else 0
    have h := hcoeff d₃
    rw [substitute_π₁₃_apply, substitute_π₂₃_apply, substitute_π₁₂_apply] at h
    have hcast :
        (fun i : Fin 2 =>
          if i = 0 then 0 else if (Fin.castSucc i : Fin 3) = 1 then d else 0) =
          (fun i : Fin 2 => if i = 0 then 0 else d) := by
      ext i
      fin_cases i <;> simp
    have h' : 0 =
        x.val (fun i : Fin 2 => if i = 0 then d else 0) +
          x.val (fun i : Fin 2 => if i = 0 then 0 else d) := by
      simpa [d₃, hd, hcast] using h
    exact eq_neg_of_add_eq_zero_right h'.symm
  ext e
  change x.val e =
    (substitute (fun _ : Unit => (0 : Fin 2)) (firstAxis x)).val e -
      (substitute (fun _ : Unit => (1 : Fin 2)) (firstAxis x)).val e
  rw [substitute_π₁_apply, substitute_π₂_apply]
  simp only [firstAxis_apply]
  by_cases he0 : e 0 = 0
  · by_cases he1 : e 1 = 0
    · rw [ite_eq_left he1, ite_eq_left he0]
      have he : e = 0 := by
        funext i
        fin_cases i
        · exact he0
        · exact he1
      rw [he, h_origin]
      simp
    · rw [ite_eq_right he1, ite_eq_left he0, zero_sub]
      have he : e = (fun i : Fin 2 => if i = 0 then 0 else e 1) := by
        funext i
        fin_cases i
        · exact he0
        · simp
      rw [he]
      exact h_axes (e 1) he1
  · by_cases he1 : e 1 = 0
    · rw [ite_eq_left he1, ite_eq_right he0, sub_zero]
      have he : e = (fun i : Fin 2 => if i = 0 then e 0 else 0) := by
        funext i
        fin_cases i
        · simp
        · exact he1
      rw [he]
      simp
    · rw [ite_eq_right he1, ite_eq_right he0, sub_zero]
      have he : e = (fun i : Fin 2 => if i = 0 then e 0 else e 1) := by
        funext i
        fin_cases i <;> simp
      rw [he]
      exact h_off_axis (e 0) (e 1) he0 he1

/-- Compatibility wrapper for the generic tensor-factor extension map. -/
def algebraTensorMap
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (M : Type*) [AddCommGroup M] [Module A M] :
    (R ⊗[A] M) →ₗ[A] (S ⊗[A] M) :=
  Novikov.Miscellany.algebraTensorMap f M

@[simp]
lemma algebraTensorMap_tmul
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (M : Type*) [AddCommGroup M] [Module A M]
    (r : R) (m : M) :
    algebraTensorMap f M (r ⊗ₜ[A] m) = f r ⊗ₜ[A] m := by
  exact Novikov.Miscellany.algebraTensorMap_tmul f M r m

/-- Compatibility wrapper for the series-level substitution naturality theorem. -/
theorem novikovModule_base_change_equiv_substitute
    {T : Type*} [SetLike T ℝ] [AddSubmonoidClass T ℝ] {Γ : T}
    {ι ι' C M : Type*} [Fintype ι] [Fintype ι'] [CommRing C]
    [AddCommGroup M] [Module C M] [Module.FinitePresentation C M]
    (φ : ι → ι') (x : NovikovSeries Γ ι C ⊗[C] M) :
    novikovModuleBaseChangeEquiv (Γ := Γ) (ι := ι')
        (algebraTensorMap (substituteAlgHom φ) M x) =
      substitute φ (novikovModuleBaseChangeEquiv (Γ := Γ) (ι := ι) x) := by
  exact Novikov.novikovModule_base_change_equiv_substitute φ x

/-- Compatibility wrapper for the series-level coefficient comparison. -/
noncomputable def coefficientModuleBaseChangeEquiv
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
    letI : Algebra R S :=
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q).toAlgebra
    S ⊗[R] (R ⊗[C] P.M) ≃ₗ[S] S ⊗[D] (P.baseChange q).M :=
  Novikov.coefficientModuleBaseChangeEquiv q P

/-- Compatibility wrapper for coefficient-linear endomorphism base change. -/
noncomputable def endBaseChangeSemilinear
    {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    Module.End C P.M →ₛₗ[q] Module.End D (P.baseChange q).M :=
  Novikov.endBaseChangeSemilinear q P

/-- Compatibility wrapper for simultaneous coefficient base change. -/
noncomputable def coefficientTensorMap
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    (NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) →ₛₗ[q]
      (NovikovSeries (⊤ : AddSubgroup ℝ) ι D ⊗[D]
        Module.End D (P.baseChange q).M) :=
  Novikov.coefficientTensorMap q P

@[simp]
lemma coefficientTensorMap_tmul
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (r : NovikovSeries (⊤ : AddSubgroup ℝ) ι C) (u : Module.End C P.M) :
    coefficientTensorMap q P (r ⊗ₜ[C] u) =
      mapRingHom q r ⊗ₜ[D] endBaseChangeSemilinear q P u := by
  exact Novikov.coefficientTensorMap_tmul q P r u

/-- Compatibility wrapper for coefficient base change on normalized endomorphisms. -/
noncomputable def coefficientEndBaseChange
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    let R := NovikovSeries (⊤ : AddSubgroup ℝ) ι C
    let S := NovikovSeries (⊤ : AddSubgroup ℝ) ι D
    letI : Algebra R S :=
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) q).toAlgebra
    Module.End R (R ⊗[C] P.M) →+*
      Module.End S (S ⊗[D] (P.baseChange q).M) :=
  Novikov.coefficientEndBaseChange q P

/-- Compatibility wrapper for tensor-Hom coefficient naturality. -/
theorem homBaseChangeEquiv_coefficient_naturality
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) :
    homBaseChangeEquiv (R := D) (M := (P.baseChange q).M)
        (N := (P.baseChange q).M)
        (NovikovSeries (⊤ : AddSubgroup ℝ) ι D)
        (coefficientTensorMap q P x) =
      coefficientEndBaseChange (ι := ι) q P
        (homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
          (NovikovSeries (⊤ : AddSubgroup ℝ) ι C) x) := by
  exact Novikov.homBaseChangeEquiv_coefficient_naturality q P x

/-- Compatibility wrapper for Novikov module coefficient naturality. -/
theorem novikovModule_base_change_equiv_coefficient_naturality
    {C D ι : Type*} [CommRing C] [CommRing D] [Fintype ι]
    (q : C →+* D) (P : FiniteProjectiveModule C)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) :
    letI : Module.FinitePresentation C (Module.End C P.M) :=
      Module.finitePresentation_of_projective C (Module.End C P.M)
    letI : Module.FinitePresentation D (Module.End D (P.baseChange q).M) :=
      Module.finitePresentation_of_projective D (Module.End D (P.baseChange q).M)
    novikovModuleBaseChangeEquiv
        (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) (A := D)
        (M := Module.End D (P.baseChange q).M)
        (coefficientTensorMap q P x) =
      Novikov.map (endBaseChangeSemilinear q P).toAddMonoidHom
        (novikovModuleBaseChangeEquiv
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := ι) (A := C)
          (M := Module.End C P.M) x) := by
  exact Novikov.novikovModule_base_change_equiv_coefficient_naturality q P x

/-- Compatibility wrapper for substitution/coefficient naturality. -/
theorem coefficientTensorMap_algebraTensorMap
    {C D ι κ : Type*} [CommRing C] [CommRing D] [Fintype ι] [Fintype κ]
    (q : C →+* D) (P : FiniteProjectiveModule C) (f : ι → κ)
    (x : NovikovSeries (⊤ : AddSubgroup ℝ) ι C ⊗[C] Module.End C P.M) :
    coefficientTensorMap q P
        (algebraTensorMap (substituteAlgHom f) (Module.End C P.M) x) =
      algebraTensorMap (substituteAlgHom f)
        (Module.End D (P.baseChange q).M) (coefficientTensorMap q P x) := by
  exact Novikov.coefficientTensorMap_algebraTensorMap q P f x


/-- Coefficient base change on normalized level-one endomorphisms. -/
noncomputable def q₁End {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit D)
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit D ⊗[D] (P.baseChange q).M) :=
  Novikov.coefficientEndBaseChange (ι := Unit) q P

/-- Coefficient base change on normalized level-two endomorphisms. -/
noncomputable def q₂End {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) D)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) D ⊗[D] (P.baseChange q).M) :=
  Novikov.coefficientEndBaseChange (ι := Fin 2) q P

/-- Coefficient base change on normalized level-three endomorphisms. -/
noncomputable def q₃End {C D : Type*} [CommRing C] [CommRing D]
    (q : C →+* D) (P : FiniteProjectiveModule C) :
    Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C ⊗[C] P.M) →+*
      Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) D)
        (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) D ⊗[D] (P.baseChange q).M) :=
  Novikov.coefficientEndBaseChange (ι := Fin 3) q P

private lemma end_cocycle_to_series {C : Type*} [CommRing C]
    (P : FiniteProjectiveModule C)
    (δ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M))
    (hδ : π₁₃End P δ = π₂₃End P δ + π₁₂End P δ) :
    let E := Module.End C P.M
    letI : Module.FinitePresentation C E :=
      Module.finitePresentation_of_projective C E
    let H₂ := homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
    let N₂ := novikovModuleBaseChangeEquiv
      (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) (A := C) (M := E)
    let x := N₂ (H₂.symm δ)
    substitute (Fin.succAbove 1) x =
      substitute Fin.succ x + substitute Fin.castSucc x := by
  let E := Module.End C P.M
  let : Module.FinitePresentation C E :=
    Module.finitePresentation_of_projective C E
  let H₂ := homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
    (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
  let H₃ := homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
    (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 3) C)
  let N₂ := novikovModuleBaseChangeEquiv
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) (A := C) (M := E)
  let N₃ := novikovModuleBaseChangeEquiv
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 3) (A := C) (M := E)
  let t := H₂.symm δ
  let x := N₂ t
  have ht :
      Novikov.Miscellany.algebraTensorMap (substituteAlgHom (Fin.succAbove 1)) E t =
        Novikov.Miscellany.algebraTensorMap (substituteAlgHom Fin.succ) E t +
          Novikov.Miscellany.algebraTensorMap (substituteAlgHom Fin.castSucc) E t := by
    apply H₃.injective
    rw [map_add]
    rw [homBaseChangeEquiv_normalizedEndBaseChange,
      homBaseChangeEquiv_normalizedEndBaseChange,
      homBaseChangeEquiv_normalizedEndBaseChange]
    change π₁₃End P (H₂ t) = π₂₃End P (H₂ t) + π₁₂End P (H₂ t)
    rw [show H₂ t = δ from H₂.apply_symm_apply δ]
    exact hδ
  have hs := congrArg N₃ ht
  rw [map_add, Novikov.novikovModule_base_change_equiv_substitute,
    Novikov.novikovModule_base_change_equiv_substitute,
    Novikov.novikovModule_base_change_equiv_substitute] at hs
  exact hs

/-- Every normalized additive endomorphism cocycle is a normalized
endomorphism coboundary. -/
theorem exists_end_eq_sub_of_is_add_cocycle {C : Type*} [CommRing C]
    (P : FiniteProjectiveModule C)
    (δ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M))
    (hδ : π₁₃End P δ = π₂₃End P δ + π₁₂End P δ) :
    ∃ η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C ⊗[C] P.M),
      δ = π₁End P η - π₂End P η := by
  let E := Module.End C P.M
  let : Module.FinitePresentation C E :=
    Module.finitePresentation_of_projective C E
  let H₁ := homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
    (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C)
  let H₂ := homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
    (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
  let N₁ := novikovModuleBaseChangeEquiv
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := C) (M := E)
  let N₂ := novikovModuleBaseChangeEquiv
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) (A := C) (M := E)
  let t := H₂.symm δ
  let x := N₂ t
  have hx : substitute (Fin.succAbove 1) x =
      substitute Fin.succ x + substitute Fin.castSucc x :=
    end_cocycle_to_series P δ hδ
  have hcob := additive_cocycle_eq_coboundary x hx
  let s := N₁.symm (firstAxis x)
  let η := H₁ s
  refine ⟨η, ?_⟩
  have ht : t =
      Novikov.Miscellany.algebraTensorMap (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) E s -
        Novikov.Miscellany.algebraTensorMap
          (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) E s := by
    apply N₂.injective
    rw [map_sub, Novikov.novikovModule_base_change_equiv_substitute,
      Novikov.novikovModule_base_change_equiv_substitute]
    change x =
      substitute (fun _ : Unit => (0 : Fin 2)) (N₁ s) -
        substitute (fun _ : Unit => (1 : Fin 2)) (N₁ s)
    rw [show N₁ s = firstAxis x from N₁.apply_symm_apply (firstAxis x)]
    exact hcob
  calc
    δ = H₂ t := (H₂.apply_symm_apply δ).symm
    _ = H₂
        (Novikov.Miscellany.algebraTensorMap (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) E s -
          Novikov.Miscellany.algebraTensorMap
            (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) E s) :=
      congrArg H₂ ht
    _ = H₂ (Novikov.Miscellany.algebraTensorMap
          (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) E s) -
        H₂ (Novikov.Miscellany.algebraTensorMap
          (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) E s) := map_sub H₂ _ _
    _ = π₁End P η - π₂End P η := by
      rw [homBaseChangeEquiv_normalizedEndBaseChange,
        homBaseChangeEquiv_normalizedEndBaseChange]
      rfl

/-- An additive endomorphism cocycle that vanishes after coefficient base
change admits a coboundary primitive that also vanishes after base change. -/
theorem exists_end_eq_sub_of_is_add_cocycle_of_map_eq_zero
    {C D : Type*} [CommRing C] [CommRing D] (q : C →+* D)
    (P : FiniteProjectiveModule C)
    (δ : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
      (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C ⊗[C] P.M))
    (hδ : π₁₃End P δ = π₂₃End P δ + π₁₂End P δ)
    (hδq : q₂End q P δ = 0) :
    ∃ η : Module.End (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C)
        (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C ⊗[C] P.M),
      δ = π₁End P η - π₂End P η ∧ q₁End q P η = 0 := by
  let E := Module.End C P.M
  let F := Module.End D (P.baseChange q).M
  let : Module.FinitePresentation C E :=
    Module.finitePresentation_of_projective C E
  let : Module.FinitePresentation D F :=
    Module.finitePresentation_of_projective D F
  let H₁ := homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
    (NovikovSeries (⊤ : AddSubgroup ℝ) Unit C)
  let H₂ := homBaseChangeEquiv (R := C) (M := P.M) (N := P.M)
    (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) C)
  let H₂D := homBaseChangeEquiv (R := D) (M := (P.baseChange q).M)
    (N := (P.baseChange q).M)
    (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) D)
  let N₁ := novikovModuleBaseChangeEquiv
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := C) (M := E)
  let N₂ := novikovModuleBaseChangeEquiv
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) (A := C) (M := E)
  let N₁D := novikovModuleBaseChangeEquiv
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := D) (M := F)
  let t := H₂.symm δ
  let x := N₂ t
  have hx : substitute (Fin.succAbove 1) x =
      substitute Fin.succ x + substitute Fin.castSucc x :=
    end_cocycle_to_series P δ hδ
  have hcob := additive_cocycle_eq_coboundary x hx
  let s := N₁.symm (firstAxis x)
  let η := H₁ s
  have ht : t =
      Novikov.Miscellany.algebraTensorMap (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) E s -
        Novikov.Miscellany.algebraTensorMap
          (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) E s := by
    apply N₂.injective
    rw [map_sub, Novikov.novikovModule_base_change_equiv_substitute,
      Novikov.novikovModule_base_change_equiv_substitute]
    change x =
      substitute (fun _ : Unit => (0 : Fin 2)) (N₁ s) -
        substitute (fun _ : Unit => (1 : Fin 2)) (N₁ s)
    rw [show N₁ s = firstAxis x from N₁.apply_symm_apply (firstAxis x)]
    exact hcob
  have hη : δ = π₁End P η - π₂End P η := by
    calc
      δ = H₂ t := (H₂.apply_symm_apply δ).symm
      _ = H₂
          (Novikov.Miscellany.algebraTensorMap
              (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) E s -
            Novikov.Miscellany.algebraTensorMap
              (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) E s) :=
        congrArg H₂ ht
      _ = H₂ (Novikov.Miscellany.algebraTensorMap
            (substituteAlgHom (fun _ : Unit => (0 : Fin 2))) E s) -
          H₂ (Novikov.Miscellany.algebraTensorMap
            (substituteAlgHom (fun _ : Unit => (1 : Fin 2))) E s) :=
        map_sub H₂ _ _
      _ = π₁End P η - π₂End P η := by
        rw [homBaseChangeEquiv_normalizedEndBaseChange,
          homBaseChangeEquiv_normalizedEndBaseChange]
        rfl
  refine ⟨η, hη, ?_⟩
  have htq : Novikov.coefficientTensorMap q P t = 0 := by
    apply H₂D.injective
    rw [Novikov.homBaseChangeEquiv_coefficient_naturality]
    rw [show H₂ t = δ from H₂.apply_symm_apply δ]
    simpa only [q₂End, map_zero] using hδq
  have hxq : Novikov.map (Novikov.endBaseChangeSemilinear q P).toAddMonoidHom x = 0 := by
    change Novikov.map (Novikov.endBaseChangeSemilinear q P).toAddMonoidHom (N₂ t) = 0
    rw [← Novikov.novikovModule_base_change_equiv_coefficient_naturality]
    rw [htq, map_zero]
  have hsq : Novikov.coefficientTensorMap q P s = 0 := by
    apply N₁D.injective
    rw [Novikov.novikovModule_base_change_equiv_coefficient_naturality]
    rw [show N₁ s = firstAxis x from N₁.apply_symm_apply (firstAxis x)]
    rw [← firstAxis_map, hxq]
    simp only [firstAxis, map_zero]
  change Novikov.coefficientEndBaseChange (ι := Unit) q P (H₁ s) = 0
  rw [← Novikov.homBaseChangeEquiv_coefficient_naturality]
  rw [hsq, map_zero]

end Novikov.Descent
