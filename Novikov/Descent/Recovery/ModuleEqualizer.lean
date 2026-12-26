module

public import Novikov.Descent.Recovery.RingEqualizer
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Isocrystal.FaceEqualizer
public import Novikov.Descent.Isocrystal.FaceFrobenius -- shake: keep (coordinate automorphisms)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (unit of scalar extension)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (split injections)
public import Novikov.LinearAlgebra.BaseChange.Flat -- shake: keep (flat base change)
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (action on coefficients)

/-!
# Frobenius equalizers after tensoring with a flat module

The face maps `π₁` and `π₁₂` split, so both inclusions are injective on arbitrary modules.
Flatness is needed only to identify their images with the Frobenius fixed points.
-/

public section

open Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]
  (M : Type*) [AddCommGroup M] [Module (realC A).R₁ M]

lemma π₁₂Star_injective : Function.Injective ((realC A).π₁₂Star M) :=
  baseChangeAlongHom_injective_of_comp_eq_id (realC A).π₂ (realC A).ρ₂_eq_π₁₂_π₂.symm
    (novikovSplitSecondFace_s_comp_π₁₂ (⊤ : AddSubgroup ℝ) A) M

variable [Module.Flat (realC A).R₁ M]

/-- A section over the first face fixed by `F2` comes from the original module. -/
theorem exists_baseChangeUnit_eq_of_fixed (x : π₁s (realC A) M)
    (hx : baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) M x = x) :
    ∃ m : M, baseChangeUnit (realC A).π₁ m = x := by
  let := (realC A).π₁.toAlgebra
  let F := (AlgEquiv.ofCommutes (F2Equiv (Λ := Λ) A)
    (F2Equiv_fixes_π₁ (Λ := Λ) A).apply).toLinearMap
  have hexact : Function.Exact (Algebra.linearMap (realC A).R₁ (realC A).R₂)
      (LinearMap.id - F : (realC A).R₂ →ₗ[(realC A).R₁] (realC A).R₂) :=
    fun x => sub_eq_zero.trans (eq_comm.trans (F2_eq_self_iff_mem_range_π₁ (Λ := Λ) A x))
  rw [baseChangeSemilinearSelfEquiv_eq_rTensor _ _ _ M F (fun _ => rfl)] at hx
  obtain ⟨m, hm⟩ := module_frobenius_equalizer_oneTmul F hexact M x hx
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
    fun x => sub_eq_zero.trans (eq_comm.trans (F3_eq_self_iff_mem_range_π₁₂ (Λ := Λ) A x))
  rw [baseChangeSemilinearSelfEquiv_eq_rTensor _ _ _ M F (fun _ => rfl)] at hy
  exact (rTensor_fixed_iff _ F hexact M y).mp hy

end Novikov.Descent
