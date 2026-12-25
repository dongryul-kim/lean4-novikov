module

public import Novikov.Descent.RecoverDDFromIsoc.RingEqualizer
public import Novikov.Miscellany.ModuleEqualizer -- shake: keep (direct API dependency)
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Frobenius equalizers after tensoring with a flat module
-/

@[expose] public section

open TensorProduct
open Novikov.Miscellany Novikov.Descent.Abstract

namespace Novikov.Descent

section RecoverDDFromIsoc

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- The map `m ↦ 1 ⊗ m` into pullback along `π₁`. -/
noncomputable def oneTmulπ₁ (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    M →ₗ[(realC A).R₁] π₁s (realC A) M := by
  change M →ₗ[(realC A).R₁]
    (letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
     (realC A).R₂ ⊗[(realC A).R₁] M)
  letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
  exact TensorProduct.mk (realC A).R₁ (realC A).R₂ M 1

@[simp]
lemma oneTmulπ₁_apply (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] (m : M) :
    oneTmulπ₁ A M m =
      (letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
       (1 : (realC A).R₂) ⊗ₜ[(realC A).R₁] m) :=
  rfl

end RecoverDDFromIsoc

section ModuleFrobeniusEqualizer

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraRealCπ₁

/-- Top-row module-level equalizer: an element of `π₁^* M` fixed by `F2 ⊗ id`
is `1 ⊗ m`.  Specialises the generic equalizer at `π₁`/`F2`, using flatness of
`M`. -/
theorem pi1_module_frobenius_equalizer_oneTmul
    (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] [Module.Flat (realC A).R₁ M]
    (x : π₁s (realC A) M)
    (h : (F2Linear (Λ := Λ) (A := A)).rTensor M x = x) :
    ∃ m : M, x = oneTmulπ₁ A M m :=
  Novikov.Miscellany.module_frobenius_equalizer_oneTmul
    (F2Linear (Λ := Λ) A) (π₁Linear_exact_idSubF2Linear (Λ := Λ) A) M x h

/-- The substitution `A((t,u)) → A((t))` merging both variables also retracts
`π₁`. -/
lemma π₂Retract_comp_π₁ :
    (π₂Retract (A := A)).comp (realC A).π₁ = RingHom.id (realC A).R₁ := by
  apply RingHom.ext
  intro f
  change RealNovikovSeries A at f
  change substitute (fun _ : Fin 2 => ()) (substitute (fun _ : Unit => (0 : Fin 2)) f) = f
  rw [← substitute_comp]
  have hcomp : (fun _ : Fin 2 => ()) ∘ (fun _ : Unit => (0 : Fin 2)) = id := by
    funext i
    cases i
    rfl
  rw [hcomp, substitute_id]

/-- The retraction of `π₁` as an `R₁`-linear map (with `R₂` an `R₁`-module via
`π₁`). -/
noncomputable def π₁RetractLinear : (realC A).R₂ →ₗ[(realC A).R₁] (realC A).R₁ :=
  AlgHom.toLinearMap
    ({ π₂Retract (A := A) with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (π₂Retract_comp_π₁ (A := A))) r } :
      (realC A).R₂ →ₐ[(realC A).R₁] (realC A).R₁)

@[simp]
lemma π₁RetractLinear_apply (x : (realC A).R₂) :
    π₁RetractLinear A x = π₂Retract (A := A) x := rfl

lemma π₁RetractLinear_rTensor_oneTmulπ₁ (M : Type*) [AddCommGroup M]
    [Module (realC A).R₁ M] (m : M) :
    (TensorProduct.lid (realC A).R₁ M)
      ((π₁RetractLinear A).rTensor M (oneTmulπ₁ A M m)) = m := by
  simp

lemma oneTmulπ₁_injective (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    Function.Injective (oneTmulπ₁ A M) :=
  Function.LeftInverse.injective
    (g := fun x => TensorProduct.lid (realC A).R₁ M ((π₁RetractLinear A).rTensor M x))
    (π₁RetractLinear_rTensor_oneTmulπ₁ A M)

end ModuleFrobeniusEqualizer

section ModuleFrobeniusEqualizerBottom

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂

/-- The `R₁`-algebra structure via `ρ₂ = π₁₂ ∘ π₂` on the target of `π₁₂LinearR₁`. -/
noncomputable local instance instAlgebraRealCρ₂ : Algebra (realC A).R₁ (realC A).R₃ :=
  (realC A).ρ₂.toAlgebra

/-- `π₁₂ : R₂ → R₃` as an `R₁`-linear map, with `R₂` an `R₁`-module via `π₂`
and `R₃` via `ρ₂`.  The underlying function is `π₁₂`, so it shares the
ring-level equalizer of `π₁₂Linear`. -/
noncomputable def π₁₂LinearR₁ : (realC A).R₂ →ₗ[(realC A).R₁] (realC A).R₃ :=
  AlgHom.toLinearMap
    ({ (realC A).π₁₂ with
        commutes' := fun r =>
          (congr_fun (congr_arg DFunLike.coe (realC A).ρ₂_eq_π₁₂_π₂) r).symm } :
      (realC A).R₂ →ₐ[(realC A).R₁] (realC A).R₃)

/-- `F3` as an `R₁`-linear endomorphism of `R₃` (with `R₃` an `R₁`-module via
`ρ₂`), since `F3` fixes the image of `ρ₂`. -/
noncomputable def F3LinearR₁ : (realC A).R₃ →ₗ[(realC A).R₁] (realC A).R₃ :=
  AlgHom.toLinearMap
    ({ F3 (Λ := Λ) A with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (F3_comp_ρ₂_eq (Λ := Λ) (A := A))) r } :
      (realC A).R₃ →ₐ[(realC A).R₁] (realC A).R₃)

/-- The difference `id - F3` over `R₁`. -/
noncomputable def idSubF3LinearR₁ :=
  (LinearMap.id : (realC A).R₃ →ₗ[(realC A).R₁] (realC A).R₃) - F3LinearR₁ (Λ := Λ) A

/-- Bottom-row module-level equalizer: an element of `ρ₂^* M` fixed by the
`F3`-semilinear self-map is in the image of `natExt π₂ π₁₂` (i.e. of
`π₁₂^* : π₂^* M → ρ₂^* M`).  Proved by transporting the ring-level equalizer
`π₁₂Linear_exact_idSubF3Linear` along flat base change by `M`. -/
theorem rho2_module_frobenius_equalizer_natExt
    (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] [Module.Flat (realC A).R₁ M]
    (y : ρ₂s (realC A) M)
    (h : baseChangeSemilinearSelfEquiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
        (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M y = y) :
    ∃ z : π₂s (realC A) M,
      y = natExt (realC A).π₂ (realC A).π₁₂ (realC A).ρ₂_eq_π₁₂_π₂.symm M z := by
  have hexact : Function.Exact (π₁₂LinearR₁ A) (idSubF3LinearR₁ (Λ := Λ) A) :=
    fun b => π₁₂Linear_exact_idSubF3Linear (Λ := Λ) A b
  rw [baseChangeSemilinearSelfEquiv_eq_rTensor _ _ _ M (F3LinearR₁ (Λ := Λ) A)
    (fun _ => rfl)] at h
  obtain ⟨p, hp⟩ := (rTensor_fixed_iff _ (F3LinearR₁ (Λ := Λ) A) hexact M y).mp h
  refine ⟨p, hp.symm.trans ?_⟩
  exact (natExt_eq_rTensor (realC A).π₂ (realC A).π₁₂ (realC A).ρ₂_eq_π₁₂_π₂.symm M
    (π₁₂LinearR₁ A) (fun _ => rfl) p).symm

end ModuleFrobeniusEqualizerBottom

section BottomRetract

variable (A : Type*) [CommRing A]

/-- The substitution `A((t,u,v)) → A((t,u))` merging the third variable into the
second retracts `π₁₂`.  The variable map `Fin 3 → Fin 2` keeps the first two
coordinates and sends the last one into the second. -/
noncomputable def π₁₂Retract : (realC A).R₃ →+* (realC A).R₂ :=
  substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A)
    (Fin.lastCases (0 : Fin 2) (fun i : Fin 2 => i))

@[simp]
lemma π₁₂Retract_comp_π₁₂ :
    (π₁₂Retract (A := A)).comp (realC A).π₁₂ = RingHom.id (realC A).R₂ := by
  apply RingHom.ext
  intro f
  change NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A at f
  change substitute (Fin.lastCases (0 : Fin 2) (fun i : Fin 2 => i))
      (substitute Fin.castSucc f) = f
  rw [← substitute_comp]
  have hmerge : (Fin.lastCases (0 : Fin 2) (fun i : Fin 2 => i)) ∘ Fin.castSucc
      = (id : Fin 2 → Fin 2) := by
    funext i
    simp only [Function.comp_apply, Fin.lastCases_castSucc, id_eq]
  rw [hmerge]
  exact substitute_id (Γ := (⊤ : AddSubgroup ℝ)) f

/-- The retraction also intertwines `ρ₂` and `π₂`, i.e. `π₁₂Retract ∘ ρ₂ = π₂`,
since `ρ₂ = π₁₂ ∘ π₂` and `π₁₂Retract ∘ π₁₂ = id`.  This makes `π₁₂Retract`
`R₁`-linear when `R₃`/`R₂` carry the module structures from `ρ₂`/`π₂`. -/
lemma π₁₂Retract_comp_ρ₂ :
    (π₁₂Retract (A := A)).comp (realC A).ρ₂ = (realC A).π₂ := by
  rw [(realC A).ρ₂_eq_π₁₂_π₂, ← RingHom.comp_assoc, π₁₂Retract_comp_π₁₂,
    RingHom.id_comp]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraRealCρ₂

/-- The retraction `π₁₂Retract` as an `R₁`-linear map, where `R₂` is an
`R₁`-module via `π₂` and `R₃` via `ρ₂`. -/
noncomputable def π₁₂RetractLinearR₁ : (realC A).R₃ →ₗ[(realC A).R₁] (realC A).R₂ :=
  AlgHom.toLinearMap
    ({ π₁₂Retract (A := A) with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (π₁₂Retract_comp_ρ₂ (A := A))) r } :
      (realC A).R₃ →ₐ[(realC A).R₁] (realC A).R₂)

/-- After tensoring with a module, `π₁₂RetractLinearR₁` is a left inverse to the
natural extension map along `π₁₂`. -/
lemma π₁₂RetractLinearR₁_rTensor_natExt (M : Type*) [AddCommGroup M]
    [Module (realC A).R₁ M] (x : π₂s (realC A) M) :
    (π₁₂RetractLinearR₁ A).rTensor M
        (natExt (realC A).π₂ (realC A).π₁₂ (realC A).ρ₂_eq_π₁₂_π₂.symm M x) = x := by
  have hcomp : (π₁₂RetractLinearR₁ A).comp (π₁₂LinearR₁ A) = LinearMap.id := by
    ext s
    exact DFunLike.congr_fun (π₁₂Retract_comp_π₁₂ (A := A)) s
  have hnat : natExt (realC A).π₂ (realC A).π₁₂ (realC A).ρ₂_eq_π₁₂_π₂.symm M x =
      (π₁₂LinearR₁ A).rTensor M x :=
    natExt_eq_rTensor (realC A).π₂ (realC A).π₁₂ (realC A).ρ₂_eq_π₁₂_π₂.symm M
      (π₁₂LinearR₁ A) (fun _ => rfl) x
  rw [hnat, ← LinearMap.rTensor_comp_apply, hcomp, LinearMap.rTensor_id, LinearMap.id_apply]

/-- The natural extension map along `π₁₂` is injective after tensoring with any
`R₁`-module, because `π₁₂` admits the retraction `π₁₂Retract`. -/
lemma natExt_π₁₂_injective (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M] :
    Function.Injective
      (natExt (realC A).π₂ (realC A).π₁₂ (realC A).ρ₂_eq_π₁₂_π₂.symm M) :=
  Function.LeftInverse.injective (g := (π₁₂RetractLinearR₁ A).rTensor M)
    (π₁₂RetractLinearR₁_rTensor_natExt A M)

end BottomRetract

end Novikov.Descent
