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
When two compatible retractions are available, `SplitSecondFace` gives the equalizer
on *all* modules, even nonflat ones.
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

/-- A splitting of the diagram `R₁ ⇉ R₂ ⇉ R₃` at the second face. The two retractions
make the equalizer of `π₁₃` and `π₂₃` absolute, so in particular it survives tensoring. -/
structure SplitSecondFace (C : CosimplicialRing) where
  /-- Retraction of the second face. -/
  r : C.R₂ →+* C.R₁
  /-- Retraction of the face skipping the second vertex. -/
  s : C.R₃ →+* C.R₂
  r_comp_π₂ : r.comp C.π₂ = RingHom.id _
  s_comp_π₁₃ : s.comp C.π₁₃ = RingHom.id _
  s_comp_π₂₃ : s.comp C.π₂₃ = C.π₂.comp r

namespace SplitSecondFace

variable (D : C.SplitSecondFace)

include D

/-- The first retraction splits the unit of scalar extension. -/
theorem effectiveSecondFace : EffectiveSecondFace.{u} C :=
  .of_retraction D.r_comp_π₂

/-- Applying `s` to the two extensions gives the identity on one side and the projection
onto the image of the unit on the other. No flatness assumption is needed. -/
theorem equalizer (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (x : π₂s C M) (hx : C.π₁₃Star M x = C.π₂₃Star M x) :
    ∃ m : M, x = C.secondFaceUnit M m := by
  have hs : D.s.comp C.ρ₃ = C.π₂ := by
    rw [C.ρ₃_eq_π₁₃_π₂, ← RingHom.comp_assoc, D.s_comp_π₁₃, RingHom.id_comp]
  let p := baseChangeAlongHom C.ρ₃ D.s hs M
  let q := baseChangeIdLinearEquivOfEq rfl M ∘ baseChangeAlongHom C.π₂ D.r D.r_comp_π₂ M
  let := C.π₂.toAlgebra
  have he (y : π₂s C M) :
      p (C.π₁₃Star M y) = y ∧ p (C.π₂₃Star M y) = C.secondFaceUnit M (q y) := by
    induction y using TensorProduct.inductionOn with
    | add x y ix iy =>
      have hadd : q (x + y) = q x + q y := by simp only [q, Function.comp_apply, map_add]
      simp only [map_add, hadd, ix.1, iy.1, ix.2, iy.2, and_self]
    | tmul a m =>
      change D.s (C.π₁₃ a) ⊗ₜ[C.R₁] m = a ⊗ₜ[C.R₁] m ∧
        D.s (C.π₂₃ a) ⊗ₜ[C.R₁] m = (1 : C.R₂) ⊗ₜ[C.R₁] (D.r a • m)
      rw [show D.s (C.π₁₃ a) = a from RingHom.congr_fun D.s_comp_π₁₃ a,
        show D.s (C.π₂₃ a) = C.π₂ (D.r a) from RingHom.congr_fun D.s_comp_π₂₃ a,
        ← smul_tmul, Algebra.smul_def, mul_one]
      exact ⟨rfl, rfl⟩
  exact ⟨q x, (he x).1.symm.trans ((congrArg p hx).trans (he x).2)⟩

/-- Use a splitting with the flat-module API for descending actions. -/
theorem effectiveSecondFaceEqualizer : C.EffectiveSecondFaceEqualizer D.effectiveSecondFace where
  equalizer M _ _ _ := D.equalizer M

end SplitSecondFace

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
