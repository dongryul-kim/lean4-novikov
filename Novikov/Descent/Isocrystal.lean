module

public import Novikov.Descent.Isocrystal.DescendedFrobenius
public import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear action)
public import Novikov.Isocrystal.Basic

/-!
# From Novikov descent data to Novikov isocrystals

This file constructs the functor from real Novikov descent data to Novikov
isocrystals.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

section DescentFrobenius

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

lemma baseChangeMap_π₂_oneTmulπ₂ {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) (m : M.M) :
    baseChangeMap (realC A).π₂ f.toLinearMap (oneTmulπ₂ (A := A) M.M m) =
      oneTmulπ₂ (A := A) N.M (f.toLinearMap m) := by
  rw [oneTmulπ₂_apply, baseChangeMap_tmul, oneTmulπ₂_apply]

lemma descentHom_baseChangeMap_π₂_FM2 {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) (x : π₂s (realC A) M.M) :
    baseChangeMap (realC A).π₂ f.toLinearMap (FM2 (Λ := Λ) A M x) =
      FM2 (Λ := Λ) A N (baseChangeMap (realC A).π₂ f.toLinearMap x) := by
  let B₁ :
      letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
      ((realC A).R₂ ⊗[(realC A).R₁] M.M) →ₗ[(realC A).R₂]
        ((realC A).R₂ ⊗[(realC A).R₁] N.M) :=
    letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
    baseChangeMap (realC A).π₁ f.toLinearMap
  let B₂ :
      letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
      ((realC A).R₂ ⊗[(realC A).R₁] M.M) →ₗ[(realC A).R₂]
        ((realC A).R₂ ⊗[(realC A).R₁] N.M) :=
    letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₂.toAlgebra
    baseChangeMap (realC A).π₂ f.toLinearMap
  let T_M :
      letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
      ((realC A).R₂ ⊗[(realC A).R₁] M.M) ≃ₛₗ[F2 (Λ := Λ) (A := A)]
        ((realC A).R₂ ⊗[(realC A).R₁] M.M) :=
    baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) M.M
  let T_N :
      letI : Algebra (realC A).R₁ (realC A).R₂ := (realC A).π₁.toAlgebra
      ((realC A).R₂ ⊗[(realC A).R₁] N.M) ≃ₛₗ[F2 (Λ := Λ) (A := A)]
        ((realC A).R₂ ⊗[(realC A).R₁] N.M) :=
    baseChangeSemilinearSelfEquiv (realC A).π₁ (F2Equiv (Λ := Λ) A)
      (F2Equiv_fixes_π₁ (Λ := Λ) A) N.M
  have hφ_apply (y : π₁s (realC A) M.M) : N.φ (B₁ y) = B₂ (M.φ y) := by
    have h := congrFun (congrArg DFunLike.coe f.commute_φ) y
    change N.φ (B₁ y) = B₂ (M.φ y) at h
    exact h
  have hφ_symm (y : π₂s (realC A) M.M) :
      B₁ (M.φ.symm y) = N.φ.symm (B₂ y) := by
    apply N.φ.injective
    rw [LinearEquiv.apply_symm_apply]
    simpa using hφ_apply (M.φ.symm y)
  have hT (y : π₁s (realC A) M.M) : B₁ (T_M y) = T_N (B₁ y) := by
    simpa [B₁, T_M, T_N] using
      (baseChangeSemilinearSelfEquiv_baseChangeMap (realC A).π₁
        (F2Equiv (Λ := Λ) A) (F2Equiv_fixes_π₁ (Λ := Λ) A)
        f.toLinearMap y).symm
  change B₂ (FM2 (Λ := Λ) A M x) = FM2 (Λ := Λ) A N (B₂ x)
  rw [FM2_apply, FM2_apply]
  change B₂ (M.φ (T_M (M.φ.symm x))) = N.φ (T_N (N.φ.symm (B₂ x)))
  rw [← hφ_apply, hT, hφ_symm]

/-- Object part of the functor from descent data to isocrystals. -/
noncomputable def descentToIsocrystalObj (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) :
    NovikovIsocrystal (Λ := Λ) A :=
  letI : Module (RealNovikovSeries A) M.M := by
    dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
    exact M.instModule
  haveI : Module.Finite (RealNovikovSeries A) M.M := by
    dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
    exact M.instFinite
  haveI : Module.Projective (RealNovikovSeries A) M.M := by
    dsimp [RealNovikovSeries, OneVarNovikovSeries, realC]
    exact M.instProjective
  { M := M.M
    semilinearAut := descentFrobenius (Λ := Λ) A M }

/-- Morphism part of the functor.

The underlying map is just the underlying `R₁`-linear map of the descent-datum
morphism.  The remaining compatibility is the naturality of the descended
Frobenius with respect to descent morphisms. -/
noncomputable def descentToIsocrystalMap {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) : descentToIsocrystalObj (Λ := Λ) A M ⟶ descentToIsocrystalObj (Λ := Λ) A N :=
  { toLinearMap := by
      dsimp [descentToIsocrystalObj, RealNovikovSeries, OneVarNovikovSeries, realC]
      exact f.toLinearMap
    commute := by
      intro x
      change M.M at x
      change descentFrobeniusToFun (Λ := Λ) A N (f.toLinearMap x) =
        f.toLinearMap (descentFrobeniusToFun (Λ := Λ) A M x)
      apply oneTmulπ₂_injective (A := A) N.M
      calc
        oneTmulπ₂ (A := A) N.M
            (descentFrobeniusToFun (Λ := Λ) A N (f.toLinearMap x)) =
            FM2 (Λ := Λ) A N (oneTmulπ₂ (A := A) N.M (f.toLinearMap x)) := by
              rw [← descentFrobeniusToFun_spec]
        _ = FM2 (Λ := Λ) A N
              (baseChangeMap (realC A).π₂ f.toLinearMap (oneTmulπ₂ (A := A) M.M x)) := by
              rw [baseChangeMap_π₂_oneTmulπ₂]
        _ = baseChangeMap (realC A).π₂ f.toLinearMap
              (FM2 (Λ := Λ) A M (oneTmulπ₂ (A := A) M.M x)) := by
              rw [← descentHom_baseChangeMap_π₂_FM2]
        _ = baseChangeMap (realC A).π₂ f.toLinearMap
              (oneTmulπ₂ (A := A) M.M (descentFrobeniusToFun (Λ := Λ) A M x)) := by
              rw [descentFrobeniusToFun_spec]
        _ = oneTmulπ₂ (A := A) N.M
              (f.toLinearMap (descentFrobeniusToFun (Λ := Λ) A M x)) := by
              rw [baseChangeMap_π₂_oneTmulπ₂] }

/-- Functor from Novikov descent data to Novikov isocrystals. -/
noncomputable def descentToIsocrystal :
    NovikovDescentDatum (⊤ : AddSubgroup ℝ) A ⥤ NovikovIsocrystal (Λ := Λ) A where
  obj := descentToIsocrystalObj (Λ := Λ) A
  map {M N} f := descentToIsocrystalMap (Λ := Λ) A f
  map_id M := by
    apply NovikovIsocrystal.hom_ext
    rfl
  map_comp {M N P} f g := by
    apply NovikovIsocrystal.hom_ext
    rfl

end DescentFrobenius

end Novikov.Descent

