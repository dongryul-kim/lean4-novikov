import Novikov.Descent.Basic
import Novikov.Descent.Abstract.Semilinear
import Novikov.Miscellany.BaseChange -- shake: keep (direct API dependency)
import Novikov.Miscellany.ModuleEqualizer -- shake: keep (direct API dependency)
import Novikov.Series.Restrict

/-!
# The second-face equalizer for the real Novikov cosimplicial ring

This file identifies the ring and flat-module equalizers of the two level-three
face maps out of the second level-two face. It also provides the split
`m ↦ 1 ⊗ m` inclusion used to descend Frobenius.
-/

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract

namespace Novikov.Descent

section FaceEqualizer

variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

/-- Ring-level equalizer for `π₂ : R₁ → R₂` and the two maps
`π₁₃, π₂₃ : R₂ → R₃`. -/
lemma novikovCosimplicialRing_equalizer_π₂ (x : (realC A).R₂)
    (h : (realC A).π₁₃ x = (realC A).π₂₃ x) :
    ∃ y : (realC A).R₁, x = (realC A).π₂ y := by
  refine ⟨Novikov.restrictSecondAxis x, ?_⟩
  apply NovikovSeries.ext
  intro d
  have coeff_eq : x.val d =
      if d 0 = 0 then
        x.val (fun i : Fin 2 => if i = 0 then 0 else d 1)
      else 0 := by
    let e : Fin 3 → ↥(⊤ : AddSubgroup ℝ) :=
      fun k => if k = 0 then d 0 else if k = 1 then 0 else d 1
    have heq := congr_fun (congr_arg Subtype.val h) e
    rw [novikovCosimplicialRing_π₁₃_apply,
      novikovCosimplicialRing_π₂₃_apply] at heq
    have hleft : (fun i : Fin 2 => if i = 0 then d 0 else d 1) = d := by
      ext i
      fin_cases i <;> simp
    simpa [e, hleft] using heq
  erw [novikovCosimplicialRing_π₂_apply (⊤ : AddSubgroup ℝ) (Novikov.restrictSecondAxis x) d,
    Novikov.restrictSecondAxis_apply]
  exact coeff_eq

/-- The second face map `π₂ : R₁ → R₂` as an `R₁`-linear map, where `R₂`
is an `R₁`-module via `π₂`. -/
noncomputable def π₂Linear :=
  letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
  Algebra.linearMap (realC A).R₁ (realC A).R₂

/-- The face map `π₁₃ : R₂ → R₃` as an `R₁`-linear map, using `π₂` on `R₂`
and `ρ₃` on `R₃`. -/
noncomputable def π₁₃Linear :=
  letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
  letI : Algebra (realC A).R₁ (realC A).R₃ := (realC A).ρ₃.toAlgebra
  -- `π₁₃` is an `R₁`-algebra hom via `ρ₃ = π₁₃ ∘ π₂` (here non-definitional).
  AlgHom.toLinearMap
    ({ (realC A).π₁₃ with
        commutes' := fun r =>
          (congr_fun (congr_arg DFunLike.coe (realC A).ρ₃_eq_π₁₃_π₂) r).symm } :
      (realC A).R₂ →ₐ[(realC A).R₁] (realC A).R₃)

/-- The face map `π₂₃ : R₂ → R₃` as an `R₁`-linear map, using `π₂` on `R₂`
and `ρ₃` on `R₃`. -/
noncomputable def π₂₃Linear :=
  letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
  letI : Algebra (realC A).R₁ (realC A).R₃ := (realC A).ρ₃.toAlgebra
  -- `π₂₃` is an `R₁`-algebra hom: `ρ₃ = π₂₃ ∘ π₂` definitionally, so `commutes'` is `rfl`.
  AlgHom.toLinearMap
    ({ (realC A).π₂₃ with commutes' := fun _ => rfl } :
      (realC A).R₂ →ₐ[(realC A).R₁] (realC A).R₃)

/-- Difference of the two maps `π₁₃` and `π₂₃`. -/
noncomputable def π₁₃Subπ₂₃Linear :=
  π₁₃Linear (A := A) - π₂₃Linear (A := A)

lemma π₂Linear_exact_π₁₃Subπ₂₃Linear :
    Function.Exact (π₂Linear (A := A)) (π₁₃Subπ₂₃Linear (A := A)) := by
  intro x
  constructor
  · intro hx
    have hfaces : (realC A).π₁₃ x = (realC A).π₂₃ x := by
      have hx' := congr_arg Subtype.val hx
      change ((realC A).π₁₃ x).val - ((realC A).π₂₃ x).val = 0 at hx'
      apply NovikovSeries.ext
      intro d
      have hd := congr_fun hx' d
      simpa [Pi.sub_apply, sub_eq_zero] using hd
    rcases novikovCosimplicialRing_equalizer_π₂ (A := A) x hfaces with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    ext d
    have hρπ13 : (realC A).ρ₃ y = (realC A).π₁₃ ((realC A).π₂ y) :=
      congr_fun (congr_arg DFunLike.coe (realC A).ρ₃_eq_π₁₃_π₂) y
    have hfaces : (realC A).π₁₃ ((realC A).π₂ y) = (realC A).π₂₃ ((realC A).π₂ y) := by
      rw [← hρπ13]
      rfl
    have hd := congr_fun (congr_arg Subtype.val hfaces) d
    change ((realC A).π₁₃ ((realC A).π₂ y)).val d -
        ((realC A).π₂₃ ((realC A).π₂ y)).val d = 0
    rw [hd]
    simp

/-- The map `m ↦ 1 ⊗ m` into the pullback along `π₂`; this is Mathlib's
`TensorProduct.mk` at the unit `1`. -/
noncomputable def oneTmulπ₂ (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    M →ₗ[(realC A).R₁] ((realC A).R₂ ⊗[(realC A).R₁] M) :=
  TensorProduct.mk (realC A).R₁ (realC A).R₂ M 1

@[simp]
lemma oneTmulπ₂_apply (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] (m : M) :
    oneTmulπ₂ (A := A) M m =
      (letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
       (1 : (realC A).R₂) ⊗ₜ[(realC A).R₁] m) := rfl

/-- The substitution `A((t,u)) → A((t))` merging both variables retracts `π₂`. -/
noncomputable def π₂Retract : (realC A).R₂ →+* (realC A).R₁ :=
  substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A) (fun _ : Fin 2 => ())

@[simp]
lemma π₂Retract_comp_π₂ :
    (π₂Retract (A := A)).comp (realC A).π₂ = RingHom.id (realC A).R₁ := by
  apply RingHom.ext
  intro f
  change NovikovSeries (⊤ : AddSubgroup ℝ) Unit A at f
  change substitute (fun _ : Fin 2 => ())
      (substitute (fun _ : Unit => (1 : Fin 2)) f) = f
  rw [← substitute_comp]
  have hcomp : (fun _ : Fin 2 => ()) ∘ (fun _ : Unit => (1 : Fin 2)) = id := by
    funext i
    cases i
    rfl
  rw [hcomp, substitute_id]

/-- The above retraction as an `R₁`-linear map, where `R₂` is an `R₁`-module via `π₂`. -/
noncomputable def π₂RetractLinear : (realC A).R₂ →ₗ[(realC A).R₁] (realC A).R₁ :=
  letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
  -- `π₂Retract` is an `R₁`-algebra hom via `π₂Retract ∘ π₂ = id`.
  AlgHom.toLinearMap
    ({ π₂Retract (A := A) with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (π₂Retract_comp_π₂ (A := A))) r } :
      (realC A).R₂ →ₐ[(realC A).R₁] (realC A).R₁)

@[simp]
lemma π₂RetractLinear_apply (x : (realC A).R₂) :
    π₂RetractLinear (A := A) x = π₂Retract (A := A) x := rfl

@[simp]
lemma π₂RetractLinear_rTensor_oneTmulπ₂ (M : Type*) [AddCommGroup M]
    [Module (realC A).R₁ M] (m : M) :
    (TensorProduct.lid (realC A).R₁ M)
      (((π₂RetractLinear (A := A)).rTensor M) ((oneTmulπ₂ (A := A) M) m)) = m := by
  rw [oneTmulπ₂_apply, LinearMap.rTensor_tmul, π₂RetractLinear_apply]
  have hπ : (π₂Retract (A := A)) (1 : (realC A).R₂) = 1 := (π₂Retract (A := A)).map_one
  rw [hπ, TensorProduct.lid_tmul]
  simp

lemma oneTmulπ₂_injective (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    Function.Injective (oneTmulπ₂ (A := A) M) := by
  intro m n h
  have h' := congrArg
    (fun z => (TensorProduct.lid (realC A).R₁ M) (((π₂RetractLinear (A := A)).rTensor M) z)) h
  simpa using h'

/-- Module-level equalizer for `π₂` against `π₁₃` and `π₂₃`, after tensoring
with a flat (in particular projective) module: the equalizer is exactly the range
of `oneTmulπ₂`. This is the API used by the Frobenius descent construction. -/
theorem pi2_module_equalizer_oneTmul
    (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    [Module.Flat (realC A).R₁ M]
    (x : (realC A).R₂ ⊗[(realC A).R₁] M)
    (h : ((π₁₃Linear (A := A)).rTensor M) x = ((π₂₃Linear (A := A)).rTensor M) x) :
    ∃ m : M, x = oneTmulπ₂ (A := A) M m := by
  have hdelta : ((π₁₃Subπ₂₃Linear (A := A)).rTensor M) x = 0 := by
    have hmap : (π₁₃Subπ₂₃Linear (A := A)).rTensor M =
        (π₁₃Linear (A := A)).rTensor M - (π₂₃Linear (A := A)).rTensor M := by
      ext r m
      simp [π₁₃Subπ₂₃Linear]
    rw [hmap]
    exact sub_eq_zero.mpr h
  obtain ⟨m, hm⟩ := Novikov.Miscellany.module_equalizer_oneTmul_of_exact
    (π₁₃Subπ₂₃Linear (A := A))
    (π₂Linear_exact_π₁₃Subπ₂₃Linear (A := A)) M x hdelta
  exact ⟨m, hm⟩

/-- Exact-normal-form corollary of `pi2_module_equalizer_oneTmul` with the
face extensions in natural-extension form, matching the generic
`EffectiveSecondFace` interface. -/
theorem pi2_module_equalizer_oneTmul_natExt
    (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    [Module.Flat (realC A).R₁ M]
    (x : π₂s (realC A) M)
    (h : natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M x =
      natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M x) :
    ∃ m : M, x = oneTmulπ₂ (A := A) M m := by
  refine pi2_module_equalizer_oneTmul (A := A) M x ?_
  have h1 : ((π₁₃Linear (A := A)).rTensor M) x =
      natExt (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm M x := by
    exact (natExt_eq_rTensor (realC A).π₂ (realC A).π₁₃ (realC A).ρ₃_eq_π₁₃_π₂.symm
      M (π₁₃Linear (A := A)) (fun _ => rfl) x).symm
  have h2 : ((π₂₃Linear (A := A)).rTensor M) x =
      natExt (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm M x := by
    exact (natExt_eq_rTensor (realC A).π₂ (realC A).π₂₃ (realC A).ρ₃_eq_π₂₃_π₂.symm
      M (π₂₃Linear (A := A)) (fun _ => rfl) x).symm
  rw [h1, h2, h]

/-- The unit map `m ↦ 1 ⊗ m` is natural under base change along `π₂`, for
plain linear maps. -/
lemma baseChangeMap_π₂_oneTmulπ₂_linear {M N : Type*} [AddCommGroup M]
    [Module (realC A).R₁ M] [AddCommGroup N] [Module (realC A).R₁ N]
    (f : M →ₗ[(realC A).R₁] N) (m : M) :
    Novikov.Miscellany.baseChangeMap (realC A).π₂ f (oneTmulπ₂ (A := A) M m) =
      oneTmulπ₂ (A := A) N (f m) := by
  rw [oneTmulπ₂_apply, Novikov.Miscellany.baseChangeMap_tmul, oneTmulπ₂_apply]

end FaceEqualizer

section OneTmulSmul

variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂

lemma oneTmulπ₂_smul (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]
    (r : (realC A).R₁) (m : M) :
    oneTmulπ₂ (A := A) M (r • m) =
      (realC A).π₂ r • oneTmulπ₂ (A := A) M m := by
  rw [oneTmulπ₂_apply, oneTmulπ₂_apply]
  change (1 : (realC A).R₂) ⊗ₜ[(realC A).R₁] (r • m) =
    (realC A).π₂ r • ((1 : (realC A).R₂) ⊗ₜ[(realC A).R₁] m)
  rw [TensorProduct.tmul_smul]
  symm
  rw [TensorProduct.smul_tmul']
  congr 1

end OneTmulSmul

end Novikov.Descent
