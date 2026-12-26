module

public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face identities)
public import Novikov.Descent.Abstract.Pullback
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (unit and scalar extension)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (split injections)
public import Novikov.LinearAlgebra.BaseChange.Flat
public import Mathlib.RingTheory.Flat.Basic

/-!
# Effectiveness of the second face

A retraction of `π₂` gives injectivity on every module. Independently, the ring equalizer
condition for `π₁₃` and `π₂₃` gives the image description on flat modules. Neither argument
uses a right action or requires a degeneracy map in the cosimplicial ring structure.
-/

@[expose] public section

open TensorProduct Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract.CosimplicialRing

universe u

variable (C : CosimplicialRing)

/-- The unit of the second pullback, viewed as a linear map over the source ring. -/
noncomputable def secondFaceUnit (M : Type*) [AddCommGroup M] [Module C.R₁ M] :
    M →ₗ[C.R₁] π₂s C M :=
  letI := C.π₂.toAlgebra
  TensorProduct.mk C.R₁ C.R₂ M 1

@[simp]
lemma secondFaceUnit_apply (M : Type*) [AddCommGroup M] [Module C.R₁ M] (m : M) :
    C.secondFaceUnit M m =
      (letI := C.π₂.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] m) := rfl

lemma secondFaceUnit_eq_faces (M : Type*) [AddCommGroup M] [Module C.R₁ M] (m : M) :
    C.π₁₃Star M (C.secondFaceUnit M m) = C.π₂₃Star M (C.secondFaceUnit M m) :=
  (C.π₁₃Star_unit M m).trans (C.π₂₃Star_unit M m).symm

lemma secondFaceUnit_baseChangeMap {M N : Type*} [AddCommGroup M] [Module C.R₁ M]
    [AddCommGroup N] [Module C.R₁ N] (f : M →ₗ[C.R₁] N) (m : M) :
    baseChangeMap C.π₂ f (C.secondFaceUnit M m) = C.secondFaceUnit N (f m) :=
  baseChangeMap_unit C.π₂ f m

/-- Injectivity of the second-face unit on arbitrary modules. -/
structure EffectiveSecondFace : Prop where
  /-- The unit `m ↦ 1 ⊗ m` is injective. -/
  oneTmul_injective : ∀ (M : Type u) [AddCommGroup M] [Module C.R₁ M],
    Function.Injective (C.secondFaceUnit M)

/-- On flat modules the second-face unit identifies the module with the face equalizer. -/
structure EffectiveSecondFaceEqualizer (h : EffectiveSecondFace.{u} C) : Prop where
  /-- Every element with equal face extensions comes from a section. -/
  equalizer : ∀ (M : Type u) [AddCommGroup M] [Module C.R₁ M] [Module.Flat C.R₁ M]
      (x : π₂s C M),
    C.π₁₃Star M x = C.π₂₃Star M x → ∃ m : M, x = C.secondFaceUnit M m

variable {C}

/-- A ring retraction splits scalar extension along the second face. -/
theorem EffectiveSecondFace.of_retraction {r : C.R₂ →+* C.R₁}
    (hr : r.comp C.π₂ = RingHom.id _) : EffectiveSecondFace C where
  oneTmul_injective M _ _ := baseChangeUnit_injective_of_comp_eq_id hr M

/-- Tensor the ring equalizer with a flat module, using `ρ₃` on the third ring. -/
theorem EffectiveSecondFaceEqualizer.of_ringEqualizer (h : EffectiveSecondFace C)
    (heq : ∀ x : C.R₂, C.π₁₃ x = C.π₂₃ x → ∃ y, x = C.π₂ y) :
    EffectiveSecondFaceEqualizer C h where
  equalizer M _ _ _ x hx := by
    let := C.π₂.toAlgebra
    let := C.ρ₃.toAlgebra
    let f : C.R₂ →ₐ[C.R₁] C.R₃ :=
      { C.π₁₃ with commutes' := DFunLike.congr_fun C.π₁₃_π₂_eq_π₂₃_π₂ }
    let g : C.R₂ →ₐ[C.R₁] C.R₃ := { C.π₂₃ with commutes' := fun _ => rfl }
    refine module_equalizer_oneTmul_of_exact (f.toLinearMap - g.toLinearMap) ?_ M x ?_
    · intro z
      constructor
      · intro hz
        obtain ⟨y, hy⟩ := heq z (sub_eq_zero.mp hz)
        exact ⟨y, hy.symm⟩
      · rintro ⟨y, rfl⟩
        exact sub_eq_zero.mpr (DFunLike.congr_fun C.π₁₃_π₂_eq_π₂₃_π₂ y)
    · rw [LinearMap.rTensor_sub, LinearMap.sub_apply]
      exact sub_eq_zero.mpr hx

variable {h : EffectiveSecondFace.{u} C} (hEq : EffectiveSecondFaceEqualizer C h)
  (M : Type u) [AddCommGroup M] [Module C.R₁ M] [Module.Flat C.R₁ M]

/-- Identify a flat module with the equalizer of the two last-vertex extensions. -/
noncomputable def EffectiveSecondFaceEqualizer.equiv :
    M ≃ {x : π₂s C M // C.π₁₃Star M x = C.π₂₃Star M x} :=
  Equiv.ofBijective (fun m => ⟨C.secondFaceUnit M m, C.secondFaceUnit_eq_faces M m⟩)
    ⟨fun _ _ he => h.oneTmul_injective M (congrArg Subtype.val he), by
      rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := hEq.equalizer M x hx
      exact ⟨m, rfl⟩⟩

end Novikov.Descent.Abstract.CosimplicialRing
