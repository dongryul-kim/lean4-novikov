module

public import Novikov.LinearAlgebra.BaseChange.Split
import Novikov.Topology.ModuleTopology
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Novikov.Series.Convolution -- shake: keep (convolution)
public import Novikov.Series.Module -- shake: keep (series modules and novikovPiEquiv)
import Novikov.Series.Module.BaseChange -- shake: keep (novikovModuleBaseChangeEquiv)
import Novikov.Series.Map -- shake: keep (coefficientwise linear maps)
import Novikov.Series.Exact -- shake: keep (lmap_exact)
import Novikov.Series.Basic -- shake: keep (exponent vectors and monomials)
import Novikov.Series.Finite -- shake: keep (finite sublevel sets)
public import Novikov.Series.OneVar -- shake: keep (filtration topology)
import Novikov.Series.OneVar.Filtration -- shake: keep (filtration depths)
public import Novikov.Series.OneVar.Module
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Maps.Basic

/-! # Descent of finite projectivity along Novikov series

For finite projective coefficients the filtration topology is the module topology.
Conversely, if real Novikov series form a finite projective module with the module
topology, `projective_of_realNovikovSeries` descends finite projectivity to the coefficients.
-/

@[expose] public section

open scoped Topology

namespace Novikov

variable {A : Type*} [CommRing A]
variable {M : Type*} [AddCommGroup M] [Module A M]

/-- For finite projective coefficients the filtration topology is the module topology.
Lift a splitting into a finite free module coefficientwise, where the assertion follows
from the finite product description of the filtration topology. -/
instance OneVarNovikovSeries.instIsModuleTopology {Γ : AddSubgroup ℝ}
    [Module.Finite A M] [Module.Projective A M] :
    IsModuleTopology (OneVarNovikovSeries Γ A) (OneVarNovikovSeries Γ M) := by
  obtain ⟨n, p, i, _, _, hp⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let R := OneVarNovikovSeries Γ A
  let e : OneVarNovikovSeries Γ (Fin n → A) ≃L[R] (Fin n → R) :=
    novikovPiContinuousLinearEquiv (A := A) (P := fun _ : Fin n => A) Γ
  have : IsModuleTopology R (OneVarNovikovSeries Γ (Fin n → A)) := IsModuleTopology.iso e.symm
  exact Topology.isModuleTopology_of_split (lmapNovikov Γ i) (lmapNovikov Γ p)
    (fun x => NovikovSeries.ext fun d => LinearMap.congr_fun hp (x.coeff d)) (continuous_lmap i)

/-- Auxiliary: if `a` is a one-variable Novikov series in `A` supported on the
non-negative half-line (i.e. lies in `filtration Γ A 0`), then for any one-variable
Novikov series `x` in `M` and exponent `d`, the value `(a • x) d` lies in the
`A`-span of the values of `x` at exponents at most `d ()`. -/
private lemma novikovSMul_apply_mem_span_below
    {Γ : AddSubgroup ℝ} (a : OneVarNovikovSeries Γ A) (x : OneVarNovikovSeries Γ M)
    (ha : a ∈ filtration Γ A 0) (d : Unit → Γ) :
    (a • x : OneVarNovikovSeries Γ M) d ∈
      Submodule.span A ((fun q : Unit → Γ => (x : (Unit → Γ) → M) q) ''
        {q | (q () : ℝ) ≤ (d () : ℝ)}) := by
  rw [NovikovSeries.coeff_smul_series, NovikovSeries.convolutionCoeff]
  apply Submodule.sum_mem
  rintro p hp
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq] at hp
  obtain ⟨h_sum, ha_nz, _hx_nz⟩ := hp
  rw [smulAddHom_apply]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨p.2, ?_, rfl⟩
  have h₀ : (0 : ℝ) ≤ (p.1 () : ℝ) := le_of_not_gt fun h => ha_nz (ha p.1 h)
  exact (le_add_of_nonneg_left h₀).trans_eq (coe_add_apply h_sum ())

variable [Module.Finite (RealNovikovSeries A) (RealNovikovSeries M)]
  [Module.Projective (RealNovikovSeries A) (RealNovikovSeries M)]
  [IsModuleTopology (RealNovikovSeries A) (RealNovikovSeries M)]

/-- Under the hypothesis that `RealNovikovSeries M` is a finite projective
`RealNovikovSeries A`-module with the module topology, `M` is finitely generated. -/
lemma module_finite_of_realNovikovSeries : Module.Finite A M := by
  classical
  set R := RealNovikovSeries A with hR_def
  -- Step 1: Get a finite presentation `π` of `RealNovikovSeries M` and a
  -- splitting `σ` from the projective hypothesis.
  obtain ⟨n, π, σ, hπ_surj, hσ_inj, hπσ⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective R (RealNovikovSeries M)
  -- Step 2: Each component of `σ` is `R`-linear, hence continuous.
  let σi : Fin n → (RealNovikovSeries M →ₗ[R] R) := fun i => (LinearMap.proj i).comp σ
  have hσi_cont : ∀ i, Continuous (σi i) := fun i =>
    IsModuleTopology.continuous_of_linearMap (σi i)
  -- Steps 3–5: Find a uniform filtration depth `N` working for all components.
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ i x, x ∈ filtration (⊤ : AddSubgroup ℝ) M N →
      σi i x ∈ filtration (⊤ : AddSubgroup ℝ) A 0 := by
    have h_nhd_zero : ∀ i, ∃ Ni : ℝ, ∀ x ∈ filtration (⊤ : AddSubgroup ℝ) M Ni,
        σi i x ∈ filtration (⊤ : AddSubgroup ℝ) A 0 := by
      intro i
      have h := (hσi_cont i).tendsto 0
      rw [map_zero, OneVarNovikovSeries.hasBasis_nhds_zero.tendsto_iff
        OneVarNovikovSeries.hasBasis_nhds_zero] at h
      obtain ⟨D, -, hD⟩ := h 0 trivial
      exact ⟨D, hD⟩
    choose Ns hNs using h_nhd_zero
    obtain ⟨N, hN⟩ := Finite.exists_le Ns
    exact ⟨N, fun i x hx => hNs i x (filtration_antitone (hN i) hx)⟩
  -- Step 6: Generators `xi i := π (Pi.single i 1)` of `RealNovikovSeries M`.
  let xi : Fin n → RealNovikovSeries M := fun i => π (Pi.single i 1)
  have hπ_eq : ∀ v : Fin n → R, π v = ∑ i, v i • xi i := by
    intro v
    conv_lhs => rw [← (Pi.basisFun R (Fin n)).sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.basisFun_apply, Pi.basisFun_repr]
  -- Step 7: The exponent `dN` of degree `N`.
  let dN : Unit → ↥(⊤ : AddSubgroup ℝ) := fun _ => ⟨N, AddSubgroup.mem_top _⟩
  -- Step 8: `NovikovSeries.monomial m₀ dN` lies in `filtration ⊤ M N`.
  have h_monomial_filt : ∀ m₀ : M,
      NovikovSeries.monomial m₀ dN ∈ filtration (⊤ : AddSubgroup ℝ) M N :=
    fun m₀ => OneVarNovikovSeries.monomial_mem_filtration m₀ (dN ())
  -- Step 9: For each generator, the support below `N` is finite.
  have h_supp_finite : ∀ i : Fin n,
      {q : Unit → ↥(⊤ : AddSubgroup ℝ) |
        xi i q ≠ 0 ∧ (q () : ℝ) ≤ N}.Finite :=
    fun i => isNovikovFinite_unit_iff_finite_le.mp (xi i).isNovikovFinite_support N
  -- Step 10: Assemble the finite set of candidate generators of `M`.
  let qset : Fin n → Finset (Unit → ↥(⊤ : AddSubgroup ℝ)) :=
    fun i => (h_supp_finite i).toFinset
  let G : Finset M := (Finset.univ : Finset (Fin n)).biUnion fun i =>
    (qset i).image fun q => (xi i : (Unit → ↥(⊤ : AddSubgroup ℝ)) → M) q
  -- Step 11: Show that `G` generates `M` as an `A`-module.
  refine ⟨⟨G, ?_⟩⟩
  rw [eq_top_iff]
  intro m₀ _
  -- Construct the lift `a := σ (monomial m₀ dN)`.
  set y : RealNovikovSeries M := NovikovSeries.monomial m₀ dN with hy_def
  have hy_filt : y ∈ filtration (⊤ : AddSubgroup ℝ) M N := h_monomial_filt m₀
  have h_a_filt : ∀ i, σi i y ∈ filtration (⊤ : AddSubgroup ℝ) A 0 := fun i => hN i y hy_filt
  -- We have `y = π (σ y) = ∑ i, σi i y • xi i`.
  have h_y_eq : y = ∑ i, σi i y • xi i := by
    have hπσ_y : π (σ y) = y := by
      change (π ∘ₗ σ) y = y
      rw [hπσ]; rfl
    conv_lhs => rw [← hπσ_y, hπ_eq]
    rfl
  -- Take the value at `dN` to recover `m₀`.
  have h_m_eq : m₀ = ∑ i, (σi i y • xi i) dN := by
    have hy : y dN = m₀ := by simp [hy_def]
    rw [← hy, DFunLike.congr_fun h_y_eq dN, NovikovSeries.coeff_sum]
  -- Each term lies in the `A`-span of `G`.
  rw [h_m_eq]
  apply Submodule.sum_mem
  intro i _
  have h_term : (σi i y • xi i : RealNovikovSeries M).coeff dN ∈
      Submodule.span A ((fun q : Unit → ↥(⊤ : AddSubgroup ℝ) =>
        (xi i : (Unit → ↥(⊤ : AddSubgroup ℝ)) → M) q) ''
        {q | (q () : ℝ) ≤ (dN () : ℝ)}) :=
    novikovSMul_apply_mem_span_below (Γ := (⊤ : AddSubgroup ℝ)) (σi i y) (xi i)
      (h_a_filt i) dN
  -- Lift to span over `G`.
  apply (Submodule.span_le.mpr ?_) h_term
  rintro - ⟨q, hq, rfl⟩
  by_cases hxq : (xi i : (Unit → ↥(⊤ : AddSubgroup ℝ)) → M) q = 0
  · change (xi i : (Unit → ↥(⊤ : AddSubgroup ℝ)) → M) q ∈ Submodule.span A (G : Set M)
    rw [hxq]; exact Submodule.zero_mem _
  · apply Submodule.subset_span
    refine Finset.mem_coe.mpr ?_
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
    refine Set.Finite.mem_toFinset _ |>.mpr ?_
    exact ⟨hxq, hq⟩

/-- Under the same hypotheses as `module_finite_of_realNovikovSeries`, the
`A`-module `M` is finitely presented. After passing to series, the kernel of a
finite free surjection onto `M` becomes a direct summand, so the same finiteness
argument applies to the kernel. -/
lemma module_finitePresentation_of_realNovikovSeries : Module.FinitePresentation A M := by
  have : Module.Finite A M := module_finite_of_realNovikovSeries
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  refine Module.finitePresentation_of_free_of_surjective π hπ ?_
  let Γ := (⊤ : AddSubgroup ℝ)
  let R := RealNovikovSeries A
  let K := LinearMap.ker π
  let i := lmapNovikov (ι := Unit) Γ K.subtype
  let p := lmapNovikov (ι := Unit) Γ π
  have he : Function.Exact i p := lmap_exact _ _ (LinearMap.exact_subtype_ker_map π)
  have hi : Function.Injective i := lmap_injective K.subtype K.subtype_injective
  have hp : Function.Surjective p := lmap_surjective π hπ
  obtain ⟨s, hs⟩ := ((he.split_tfae hi hp).out 1 2).mp
    (Module.projective_lifting_property p LinearMap.id hp)
  let e : RealNovikovSeries (Fin n → A) ≃ₗ[R] (Fin n → R) := novikovPiEquiv Γ
  have : Module.Finite R (RealNovikovSeries (Fin n → A)) := Module.Finite.equiv e.symm
  have : Module.Projective R (RealNovikovSeries (Fin n → A)) := Module.Projective.of_equiv e.symm
  have : Module.Finite R (RealNovikovSeries K) :=
    Module.Finite.of_surjective s (LinearMap.surjective_of_comp_eq_id i s hs)
  have : Module.Projective R (RealNovikovSeries K) := Module.Projective.of_split i s hs
  have : IsModuleTopology R (RealNovikovSeries K) :=
    Topology.isModuleTopology_of_split i s (fun x => LinearMap.congr_fun hs x)
      (continuous_lmap K.subtype)
  have : Module.Finite A K := module_finite_of_realNovikovSeries
  exact (Submodule.fg_top K).mp this.fg_top

/-- The main theorem: if `RealNovikovSeries M` is a finite projective
`RealNovikovSeries A`-module with the module topology, then `M` is finite projective. -/
theorem projective_of_realNovikovSeries : Module.Finite A M ∧ Module.Projective A M := by
  have : Module.FinitePresentation A M := module_finitePresentation_of_realNovikovSeries
  let iso := novikovModuleBaseChangeEquiv (A := A) (M := M) (ι := Unit) (⊤ : AddSubgroup ℝ)
  have : Module.Finite (RealNovikovSeries A) (TensorProduct A (RealNovikovSeries A) M) :=
    Module.Finite.equiv iso.symm
  have : Module.Projective (RealNovikovSeries A) (TensorProduct A (RealNovikovSeries A) M) :=
    Module.Projective.of_equiv iso.symm
  exact Novikov.LinearAlgebra.finite_projective_of_split_baseChange
    (M := M) (B := RealNovikovSeries A) (OneVarNovikovSeries.constantCoeffLinearMap A)
    (by simp [OneVarNovikovSeries.constantCoeff, OneVarNovikovSeries.coefficient_one])

end Novikov
