module

public import Novikov.Series.Convolution -- shake: keep (convolution)
public import Novikov.Series.Module
public import Novikov.Series.OneVar
public import Novikov.Series.OneVar.Basic -- shake: keep (one-variable series)
import Novikov.Series.OneVar.Filtration -- shake: keep (convolution adds filtration depths)
import Mathlib.Algebra.Module.End
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Constructions

/-!
# Topological modules of one-variable Novikov series

Convolution by a biadditive coefficient map is jointly continuous for the filtration
topologies. In particular, the convolution action makes module-valued series into a
topological module over the series ring. For a finite product of coefficient modules,
`novikovPiContinuousLinearEquiv` identifies the series module with the topological
product of the series modules.
-/

@[expose] public section

open Filter Topology

namespace Novikov

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]

namespace OneVarNovikovSeries

variable {Γ : S}

/-- Convolution is jointly continuous for any biadditive coefficient map.
No topology on the coefficients is required. -/
@[fun_prop]
lemma continuous_convolution {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (α : A →+ B →+ C) :
    Continuous (fun p : OneVarNovikovSeries Γ A × OneVarNovikovSeries Γ B =>
      p.1.convolution p.2 α) := by
  let β : OneVarNovikovSeries Γ A →+ OneVarNovikovSeries Γ B →+ OneVarNovikovSeries Γ C :=
    { toFun := fun f =>
        { toFun := fun g => f.convolution g α
          map_zero' := NovikovSeries.convolution_zero f α
          map_add' := fun g h => NovikovSeries.convolution_add f g h α }
      map_zero' := AddMonoidHom.ext fun g => NovikovSeries.zero_convolution g α
      map_add' := fun f g => AddMonoidHom.ext fun h => NovikovSeries.add_convolution f g h α }
  have hA := hasBasis_nhds_zero (Γ := Γ) (A := A)
  have hB := hasBasis_nhds_zero (Γ := Γ) (A := B)
  have hC := hasBasis_nhds_zero (Γ := Γ) (A := C)
  refine continuous_of_continuousAt_zero₂ β ?_ ?_ ?_ <;>
    simp only [ContinuousAt, map_zero, AddMonoidHom.zero_apply, nhds_prod_eq]
  · refine ((hA.prod hB).tendsto_iff hC).mpr fun D _ => ⟨(D, 0), ⟨trivial, trivial⟩, ?_⟩
    intro p hp
    simpa only [add_zero] using! filtration_convolution α hp.1 hp.2
  · intro f
    obtain ⟨E, hf⟩ := exists_filtration f
    refine (hB.tendsto_iff hC).mpr fun D _ => ⟨D - E, trivial, ?_⟩
    intro g hg
    simpa only [add_sub_cancel] using! filtration_convolution α hf hg
  · intro g
    obtain ⟨E, hg⟩ := exists_filtration g
    refine (hA.tendsto_iff hC).mpr fun D _ => ⟨D - E, trivial, ?_⟩
    intro f hf
    simpa only [sub_add_cancel] using! filtration_convolution α hf hg

/-- The convolution scalar action of series on module-valued series is jointly continuous. -/
lemma continuous_smul_series {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] :
    Continuous (fun p : OneVarNovikovSeries Γ A × OneVarNovikovSeries Γ M => p.1 • p.2) :=
  continuous_convolution (smulAddHom A M)

/-- Continuity of the convolution action, not of the coefficientwise action on iterated series. -/
instance (priority := low) instContinuousSMulSeries
    {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] :
    ContinuousSMul (OneVarNovikovSeries Γ A) (OneVarNovikovSeries Γ M) :=
  ⟨continuous_smul_series⟩

end OneVarNovikovSeries

/-! ## Finite products -/

variable (Γ : S)
variable {A : Type*} [Semiring A] {ι : Type*} [Finite ι] {P : ι → Type*}
variable [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]

/-- The series module of a finite product is the topological product of the series modules. -/
def novikovPiContinuousLinearEquiv : OneVarNovikovSeries Γ (∀ i, P i) ≃L[OneVarNovikovSeries Γ A]
    (∀ i, OneVarNovikovSeries Γ (P i)) where
  toLinearEquiv := novikovPiEquiv Γ
  continuous_toFun := continuous_pi fun i =>
    continuous_lmap (LinearMap.proj i : (∀ j, P j) →ₗ[A] P i)
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun f => OneVarNovikovSeries.tendsto_iff.mpr fun D => ?_
    have h := eventually_all.mpr fun i => OneVarNovikovSeries.tendsto_iff.mp
      (continuous_apply i |>.tendsto f) D
    exact h.mono fun _ hg d hd => funext fun i => hg i d hd

@[simp]
lemma novikovPiContinuousLinearEquiv_toLinearEquiv :
    (novikovPiContinuousLinearEquiv (A := A) (P := P) Γ).toLinearEquiv = novikovPiEquiv Γ := rfl

@[simp]
lemma novikovPiContinuousLinearEquiv_apply (s : OneVarNovikovSeries Γ (∀ i, P i))
    (i : ι) (d : Unit → Γ) : novikovPiContinuousLinearEquiv (A := A) Γ s i d = s d i := rfl

@[simp]
lemma novikovPiContinuousLinearEquiv_symm_apply (s : ∀ i, OneVarNovikovSeries Γ (P i))
    (d : Unit → Γ) (i : ι) : (novikovPiContinuousLinearEquiv (A := A) Γ).symm s d i = s i d := rfl

end Novikov
