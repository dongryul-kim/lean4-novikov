module

public import Novikov.Descent.Abstract.Category -- shake: keep (underlying equivalence)
public import Novikov.Descent.Abstract.Transport -- shake: keep (transport of a descent datum)
public import Novikov.Descent.Basic -- shake: keep (constancy)
public import Novikov.Descent.CoefficientMap
public import Novikov.Descent.Normalization
public import Novikov.Descent.Normalization.EndBaseChange -- shake: keep (normalized pullbacks)
public import Novikov.Descent.SquareZero
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (baseChangeMap)
public import Novikov.RingTheory.ModuleLifting -- shake: keep (lifting projectives and isomorphisms)
public import Novikov.Series.Module.Compatibility -- shake: keep (square-zero products)
public import Novikov.Series.SquareZero -- shake: keep (square-zero coefficient map)
import Novikov.Series.OneVar.Basic -- shake: keep (real Novikov ring)
import Novikov.Series.Ring -- shake: keep (coefficientwise surjectivity)
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Square-zero deformation of Novikov descent data

Lift a trivialization of the underlying module, then correct the lifted map by `1 + η`.
In normalized coordinates the error is an additive cocycle and `η` is its first-axis
restriction. Products of two errors vanish, so the correction is exact.
-/

public section

namespace Novikov.Descent

open Abstract CategoryTheory Novikov.LinearAlgebra Novikov.RingTheory TensorProduct

universe u

local notation "Γ" => (⊤ : AddSubgroup ℝ)

variable {A B : Type u} [CommRing A] [CommRing B]

private lemma baseChangeMap_comp_congr {R S X Y Z : Type*} [CommRing R] [CommRing S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (q : R →+* S) (a : Z →ₗ[R] X) (b : Y →ₗ[R] Z) {f g : X →ₗ[R] Y}
    (h : baseChangeMap q f = baseChangeMap q g) :
    baseChangeMap q (b ∘ₗ f ∘ₗ a) = baseChangeMap q (b ∘ₗ g ∘ₗ a) := by
  simp only [baseChangeMap_comp, h]

/-- Normalization preserves equality after reduction: only the middle map varies. -/
private lemma normalizedPhi_coefficient_eq_of_baseChangeMap_eq (q : A →+* B)
    (P : FiniteProjectiveModule A)
    (φ ψ : π₁s (realC A) ((vectToNovikovDescent Γ A).obj P).M ≃ₗ[(realC A).R₂]
      π₂s (realC A) ((vectToNovikovDescent Γ A).obj P).M)
    (hφ : baseChangeMap (realCCoeffHom q).f₂ φ.toLinearMap =
      baseChangeMap (realCCoeffHom q).f₂ ψ.toLinearMap) :
    coefficientEndBaseChange q P (normalizedPhi P φ) =
      coefficientEndBaseChange q P (normalizedPhi P ψ) := by
  let R := NovikovSeries Γ (Fin 2) A
  let : Module (realC A).R₂ (R ⊗[A] P.M) := (inferInstance : Module R (R ⊗[A] P.M))
  have h : baseChangeMap (realCCoeffHom q).f₂ (normalizedPhi P φ) =
      baseChangeMap (realCCoeffHom q).f₂ (normalizedPhi P ψ) :=
    baseChangeMap_comp_congr (X := π₁s (realC A) ((vectToNovikovDescent Γ A).obj P).M)
      (Y := π₂s (realC A) ((vectToNovikovDescent Γ A).obj P).M) (realCCoeffHom q).f₂
      (realConstantPullbackπ₁Equiv P).symm.toLinearMap
      (realConstantPullbackπ₂Equiv P).toLinearMap hφ
  exact congrArg (coefficientModuleBaseChangeEquiv q P).conjRingEquiv h

/-- A multiplicative cocycle congruent to one is trivialized by an automorphism
congruent to one. All computations take place in the normalized endomorphism rings. -/
private lemma exists_normalized_correction (q : A →+* B) (hq : Function.Surjective q)
    (hsq : RingHom.ker q ^ 2 = ⊥) (P : FiniteProjectiveModule A)
    (ψ : NormalizedEnd P (Fin 2)) (hψ : π₂₃End P ψ * π₁₂End P ψ = π₁₃End P ψ)
    (hred : coefficientEndBaseChange q P ψ = 1) :
    ∃ ξ : (RealNovikovSeries A ⊗[A] P.M) ≃ₗ[RealNovikovSeries A] (RealNovikovSeries A ⊗[A] P.M),
      π₁End P ξ.toLinearMap = π₂End P ξ.toLinearMap * ψ := by
  let δ := ψ - 1
  have hδ : coefficientEndBaseChange q P δ = 0 := by
    simp only [δ, map_sub, hred, map_one, sub_self]
  have hψδ : ψ = 1 + δ := (add_sub_cancel 1 ψ).symm
  have hcoc : π₁₃End P δ = π₂₃End P δ + π₁₂End P δ := by
    have hprod : π₂₃End P δ * π₁₂End P δ = 0 :=
      comp_eq_zero_of_coefficientEndBaseChange_eq_zero q hq hsq P _ _
        (normalizedEndBaseChange_coefficient_eq_zero q P Fin.succ δ hδ)
        (normalizedEndBaseChange_coefficient_eq_zero q P Fin.castSucc δ hδ)
    rw [hψδ, map_add, map_add, map_add, map_one, map_one, map_one,
      mul_add, mul_one, one_add_mul, hprod, add_zero, add_assoc] at hψ
    exact add_left_cancel hψ.symm
  let η := firstAxisEnd P δ
  have hη : coefficientEndBaseChange q P η = 0 := by
    unfold η
    rw [coefficientEndBaseChange_firstAxisEnd, hδ, map_zero]
  have hnil : IsNilpotent η := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact comp_eq_zero_of_coefficientEndBaseChange_eq_zero q hq hsq P η η hη hη
  refine ⟨LinearEquiv.ofBijective (1 + η) ((Module.End.isUnit_iff _).mp hnil.isUnit_one_add), ?_⟩
  change π₁End P (1 + η) = π₂End P (1 + η) * ψ
  have hprod : π₂End P η * δ = 0 :=
    comp_eq_zero_of_coefficientEndBaseChange_eq_zero q hq hsq P _ δ
      (normalizedEndBaseChange_coefficient_eq_zero q P (fun _ : Unit => (1 : Fin 2)) η hη) hδ
  have hsplit : δ = π₁End P η - π₂End P η := eq_sub_firstAxisEnd_of_is_add_cocycle P δ hcoc
  rw [hψδ, map_add, map_add, map_one, map_one, mul_add, mul_one, one_add_mul,
    hprod, add_zero, add_assoc, ← eq_sub_iff_add_eq'.mp hsplit]

/-- A commuting square in normalized coordinates gives a commuting square before the
change of coordinates. -/
private lemma commute_of_normalized {R X₁ X₂ Y : Type*} [CommRing R]
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Y] [Module R Y] (a : X₁ ≃ₗ[R] Y) (b : X₂ ≃ₗ[R] Y)
    (φ₀ φ : X₁ ≃ₗ[R] X₂) (f : Module.End R X₁) (g : Module.End R X₂)
    (h₀ : b.toLinearMap ∘ₗ φ₀.toLinearMap ∘ₗ a.symm.toLinearMap = LinearMap.id)
    (h : a.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap =
      (b.toLinearMap ∘ₗ g ∘ₗ b.symm.toLinearMap) ∘ₗ
        (b.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ a.symm.toLinearMap)) :
    φ₀.toLinearMap ∘ₗ f = g ∘ₗ φ.toLinearMap := by
  ext x
  apply b.injective
  have hx := LinearMap.congr_fun h₀ (a (f x))
  have hy := LinearMap.congr_fun h (a x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.id_apply] at hx hy ⊢
  exact hx.trans hy

private noncomputable def correctingDescentIso (P : FiniteProjectiveModule.{u, u} A)
    (M : NovikovDescentDatum.{0, u, u} Γ A)
    (θ : M.M ≃ₗ[(realC A).R₁] ((vectToNovikovDescent Γ A).obj P).M)
    (ξ : (RealNovikovSeries A ⊗[A] P.M) ≃ₗ[RealNovikovSeries A] (RealNovikovSeries A ⊗[A] P.M))
    (h : π₁End P ξ.toLinearMap = π₂End P ξ.toLinearMap * normalizedPhi P (M.transport θ).φ) :
    M.transport θ ≅ (vectToNovikovDescent Γ A).obj P := by
  let K := (vectToNovikovDescent Γ A).obj P
  letI : Module (RealNovikovSeries A) K.M := K.instModule
  let b := realConstantModuleEquiv P
  let ξK := b.trans (ξ.trans b.symm)
  refine DescentDatum.isoOfLinearEquiv ξK ?_
  rw [π₁End_eq_conj, π₂End_eq_conj] at h
  exact commute_of_normalized (realConstantPullbackπ₁Equiv P) (realConstantPullbackπ₂Equiv P)
    K.φ (M.transport θ).φ (baseChangeLinearEquiv (realC A).π₁ ξK).toLinearMap
    (baseChangeLinearEquiv (realC A).π₂ ξK).toLinearMap (normalizedPhi_constant P) h

/-- Constancy lifts across surjective square-zero coefficient maps. -/
theorem novikovDescent_squareZero_of_surjective (A B : Type u) [CommRing A] [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q) (hsq : RingHom.ker q ^ 2 = ⊥)
    (M : NovikovDescentDatum.{0, u, u} Γ A)
    (hM : NovikovDescentDatum.IsConstant Γ B (M.baseChange (realCCoeffHom q))) :
    NovikovDescentDatum.IsConstant Γ A M := by
  obtain ⟨Q, ⟨e⟩⟩ := hM
  obtain ⟨P, ⟨i⟩⟩ := FiniteProjectiveModule.exists_lift_of_isNilpotent_ker q hq ⟨2, hsq⟩ Q
  let K := (vectToNovikovDescent Γ A).obj P
  let F := realCCoeffHom q
  let eRed : M.baseChange F ≅ K.baseChange F :=
    e.symm ≪≫ (vectToNovikovDescent Γ B).mapIso i.symm ≪≫
      (vectToNovikovDescentBaseChangeIso Γ q P).symm
  -- Lift the module isomorphism and transport the datum to the constant underlying module.
  have hf : Function.Surjective F.f₁ := mapRingHom_surjective q hq
  have hf₂ : RingHom.ker F.f₁ ^ 2 = ⊥ := mapRingHom_ker_sq q hsq
  obtain ⟨θ, hθ⟩ := exists_linearEquiv_lift_of_isNilpotent_ker F.f₁ hf ⟨2, hf₂⟩
    (DescentDatum.isoToLinearEquiv eRed)
  let ψ := normalizedPhi P (M.transport θ).φ
  have hred : coefficientEndBaseChange q P ψ = 1 := by
    have h := DescentDatum.baseChangeMap_transport_φ_eq F M K θ eRed hθ
    refine (normalizedPhi_coefficient_eq_of_baseChangeMap_eq q P _ K.φ h).trans ?_
    unfold K
    rw [normalizedPhi_constant]
    exact map_one _
  obtain ⟨ξ, hξ⟩ := exists_normalized_correction q hq hsq P ψ
    (normalizedPhi_cocycle P _ (M.transport θ).cocycle) hred
  exact ⟨P, ⟨(M.transportIso θ ≪≫ correctingDescentIso P M θ ξ hξ).symm⟩⟩

/-- Constancy lifts modulo a square-zero ideal. -/
theorem novikovDescent_squareZero (A : Type u) [CommRing A] (I : Ideal A) (hI : I ^ 2 = ⊥)
    (M : NovikovDescentDatum.{0, u, u} Γ A)
    (hM : NovikovDescentDatum.IsConstant Γ (A ⧸ I)
      (M.baseChange (realCCoeffHom (Ideal.Quotient.mk I)))) :
    NovikovDescentDatum.IsConstant Γ A M :=
  novikovDescent_squareZero_of_surjective A _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (by simpa only [Ideal.mk_ker] using hI) M hM

end Novikov.Descent
