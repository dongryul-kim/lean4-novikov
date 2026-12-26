module

public import Novikov.Descent.Recovery.RingEqualizer
public import Novikov.Descent.Abstract.Descent.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Isocrystal.FaceEqualizer
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (unit of scalar extension)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (split injections)
public import Novikov.LinearAlgebra.BaseChange.Flat -- shake: keep (flat base change)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (action on coefficients)
public import Novikov.Series.Substitute -- shake: keep (retractions)

/-!
# Frobenius equalizers after tensoring with a flat module

The face maps `π₁` and `π₁₂` split, so both inclusions are injective on arbitrary modules.
Flatness is needed only to identify their images with the fixed points.
-/

public section

open Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]

/-- Merging the two variables also retracts the first face. -/
@[simp]
lemma π₂Retract_comp_π₁ :
    (π₂Retract A).comp (realC A).π₁ = RingHom.id (realC A).R₁ := by
  apply RingHom.ext
  intro f
  change RealNovikovSeries A at f
  change substitute (fun _ : Fin 2 => ()) (substitute (fun _ : Unit => (0 : Fin 2)) f) = f
  rw [← substitute_comp]
  exact substitute_id f

/-- Merging the last variable into the first retracts `π₁₂`. -/
noncomputable def π₁₂Retract : (realC A).R₃ →+* (realC A).R₂ :=
  substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := A)
    (Fin.lastCases (0 : Fin 2) (fun i : Fin 2 => i))

@[simp]
lemma π₁₂Retract_comp_π₁₂ :
    (π₁₂Retract A).comp (realC A).π₁₂ = RingHom.id (realC A).R₂ := by
  apply RingHom.ext
  intro f
  change NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) A at f
  change substitute (Fin.lastCases (0 : Fin 2) (fun i : Fin 2 => i))
      (substitute Fin.castSucc f) = f
  rw [← substitute_comp]
  have hmerge : (Fin.lastCases (0 : Fin 2) (fun i : Fin 2 => i)) ∘ Fin.castSucc = id := by
    funext i
    simp only [Function.comp_apply, Fin.lastCases_castSucc, id_eq]
  rw [hmerge, substitute_id]

variable (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]

lemma π₁₂Star_injective : Function.Injective ((realC A).π₁₂Star M) :=
  baseChangeAlongHom_injective_of_comp_eq_id (realC A).π₂ (realC A).ρ₂_eq_π₁₂_π₂.symm
    (π₁₂Retract_comp_π₁₂ A) M

variable [Module.Flat (realC A).R₁ M]

/-- A section over the first face fixed by `F2` comes from the original module. -/
theorem exists_baseChangeUnit_eq_of_fixed (x : π₁s (realC A) M)
    (hx : baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) M x = x) :
    ∃ m : M, baseChangeUnit (realC A).π₁ m = x := by
  let := (realC A).π₁.toAlgebra
  rw [baseChangeSemilinearSelfEquiv_eq_rTensor _ _ _ M (F2Linear (Λ := Λ) A)
    (fun _ => rfl)] at hx
  obtain ⟨m, hm⟩ := module_frobenius_equalizer_oneTmul
    (F2Linear (Λ := Λ) A) (π₁Linear_exact_idSubF2Linear (Λ := Λ) A) M x hx
  exact ⟨m, hm.symm⟩

/-- A section over the second vertex fixed by `F3` comes from the double overlap. -/
theorem exists_π₁₂Star_eq_of_fixed (y : ρ₂s (realC A) M)
    (hy : baseChangeSemilinearSelfEquiv (realC A).ρ₂ (F3Equiv (Λ := Λ) A)
      (F3Equiv_fixes_ρ₂ (Λ := Λ) A) M y = y) :
    ∃ x : π₂s (realC A) M, (realC A).π₁₂Star M x = y := by
  let := (realC A).π₂.toAlgebra
  let := (realC A).ρ₂.toAlgebra
  let p : (realC A).R₂ →ₐ[(realC A).R₁] (realC A).R₃ :=
    { (realC A).π₁₂ with commutes' := RingHom.congr_fun (realC A).ρ₂_eq_π₁₂_π₂.symm }
  let F := (AlgEquiv.ofCommutes (F3Equiv (Λ := Λ) A)
    (F3Equiv_fixes_ρ₂ (Λ := Λ) A).apply).toLinearMap
  have hexact : Function.Exact p.toLinearMap
      (LinearMap.id - F : (realC A).R₃ →ₗ[(realC A).R₁] (realC A).R₃) :=
    fun b => π₁₂Linear_exact_idSubF3Linear (Λ := Λ) A b
  rw [baseChangeSemilinearSelfEquiv_eq_rTensor _ _ _ M F (fun _ => rfl)] at hy
  exact (rTensor_fixed_iff _ F hexact M y).mp hy

end Novikov.Descent
