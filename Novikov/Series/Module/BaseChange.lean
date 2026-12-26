module

public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
import Novikov.Series.Exact -- shake: keep (exactness of coefficient maps)
public import Novikov.Series.Map -- shake: keep (coefficientwise linear maps)
public import Novikov.Series.Module
public import Novikov.Series.Ring -- shake: keep (series algebra)
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-!
# Extension of scalars to the Novikov series ring

For a finitely presented module, forming module-valued series is base change along the
constant-series embedding. This holds for finite free modules by taking coordinates and
then follows for finitely presented modules by right exactness.
-/

@[expose] public section

open TensorProduct

namespace Novikov

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)
variable {ι A M : Type*} [Fintype ι] [CommRing A] [AddCommGroup M] [Module A M]

/-- Extend the constant-series inclusion linearly over the Novikov series ring. -/
noncomputable def novikovBaseChangeMap :
    (NovikovSeries Γ ι A ⊗[A] M) →ₗ[NovikovSeries Γ ι A] NovikovSeries Γ ι M :=
  LinearMap.liftBaseChange (NovikovSeries Γ ι A) (toNovikovSeriesLinear Γ)

@[simp]
lemma novikovBaseChangeMap_tmul (x : NovikovSeries Γ ι A) (m : M) :
    novikovBaseChangeMap Γ (x ⊗ₜ[A] m) = x • NovikovSeries.monomial m 0 := rfl

lemma novikovBaseChangeMap_naturality {N : Type*} [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (z : NovikovSeries Γ ι A ⊗[A] M) :
    lmap f (novikovBaseChangeMap Γ z) =
      novikovBaseChangeMap Γ (LinearMap.lTensor (NovikovSeries Γ ι A) f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x m =>
    rw [LinearMap.lTensor_tmul, novikovBaseChangeMap_tmul, novikovBaseChangeMap_tmul,
      lmap_smul_novikovSeries]
    exact congrArg (x • ·) (toNovikovSeriesLinear_naturality Γ f m)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Finite products of the coefficient ring satisfy the base-change property. -/
lemma isBaseChange_toNovikovSeriesLinear_pi {κ : Type*} [Finite κ] :
    IsBaseChange (NovikovSeries Γ ι A)
      (toNovikovSeriesLinear Γ (A := A) (ι := ι) (M := κ → A)) := by
  classical
  let := Fintype.ofFinite κ
  refine IsBaseChange.of_equiv
    ((TensorProduct.piScalarRight A (NovikovSeries Γ ι A) (NovikovSeries Γ ι A) κ).trans
      (novikovPiEquiv (P := fun _ : κ => A) Γ).symm) ?_
  intro x
  ext d j
  change (x j • (1 : NovikovSeries Γ ι A)) d = NovikovSeries.monomial x 0 d j
  by_cases hd : d = 0 <;> simp [hd]

variable [Module.FinitePresentation A M]

/-- Module-valued Novikov series are the base change of a finitely presented module. -/
theorem isBaseChange_toNovikovSeriesLinear :
    IsBaseChange (NovikovSeries Γ ι A) (toNovikovSeriesLinear Γ (A := A) (ι := ι) (M := M)) := by
  obtain ⟨n, m, g, f, hg, hfg⟩ := Module.FinitePresentation.exists_fin' A M
  refine IsBaseChange.of_right_exact (NovikovSeries Γ ι A)
    (toNovikovSeriesLinear Γ) (toNovikovSeriesLinear Γ) _
    (f' := lmapNovikov Γ f) (g' := lmapNovikov Γ g) ?_ ?_ ?_ ?_ hfg hg
    (lmap_exact f g hfg) (lmap_surjective g hg)
  · exact LinearMap.ext fun x => (toNovikovSeriesLinear_naturality Γ f x).symm
  · exact LinearMap.ext fun x => (toNovikovSeriesLinear_naturality Γ g x).symm
  · exact isBaseChange_toNovikovSeriesLinear_pi Γ
  · exact isBaseChange_toNovikovSeriesLinear_pi Γ

/-- The base-change equivalence for finitely presented modules. -/
noncomputable def novikovModuleBaseChangeEquiv :
    (NovikovSeries Γ ι A ⊗[A] M) ≃ₗ[NovikovSeries Γ ι A] NovikovSeries Γ ι M :=
  (isBaseChange_toNovikovSeriesLinear Γ).equiv

@[simp]
lemma novikovModuleBaseChangeEquiv_tmul (x : NovikovSeries Γ ι A) (m : M) :
    novikovModuleBaseChangeEquiv Γ (x ⊗ₜ[A] m) = x • NovikovSeries.monomial m 0 := rfl

theorem novikovBaseChangeMap_bijective :
    Function.Bijective (novikovBaseChangeMap (A := A) (ι := ι) (M := M) Γ) :=
  (novikovModuleBaseChangeEquiv Γ (A := A) (ι := ι) (M := M)).bijective

end Novikov
