module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Novikov.Isocrystal.Basic
import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Module -- shake: keep (novikovPiEquiv)
public import Novikov.Series.OneVar -- shake: keep (filtration topology)
public import Novikov.Series.OneVar.Filtration -- shake: keep (filtration depths)
public import Novikov.Series.PowerSeries
public import Novikov.Series.Projective

/-!
# Lattices in Novikov isocrystals

This file defines finite power-series lattices in Novikov isocrystals. A split
finite-free presentation identifies monomial shifts of a lattice with the
images of source filtrations. Consequently, the shifts form a neighborhood
basis for the module topology. The same presentation transports convergence
from a complete finite-free source.
-/

@[expose] public section

open Filter Topology
open Novikov.LinearAlgebra

namespace Novikov

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type*} [CommRing A]

namespace NovikovIsocrystal

/-- A finite power-series lattice spanning a Novikov isocrystal. -/
structure Lattice (M : NovikovIsocrystal (Λ := Λ) A) where
  /-- The lattice as a `RealNovikovPowerSeries A`-submodule of `M.M`. -/
  carrier : Submodule (RealNovikovPowerSeries A) M.M
  finite : Module.Finite (RealNovikovPowerSeries A) carrier
  span_eq_top : Submodule.span (RealNovikovSeries A) (carrier : Set M.M) = ⊤

namespace Lattice

variable {M : NovikovIsocrystal (Λ := Λ) A}

/-- The shift `t^d L` of a lattice. -/
noncomputable def shift (L : M.Lattice) (d : ℝ) :
    Submodule (RealNovikovPowerSeries A) M.M :=
  L.carrier.realNovikovShift d

@[simp]
lemma shift_zero (L : M.Lattice) : L.shift 0 = L.carrier :=
  Submodule.realNovikovShift_zero L.carrier

lemma shift_add (L : M.Lattice) (d e : ℝ) :
    (L.shift d).realNovikovShift e = L.shift (d + e) :=
  Submodule.realNovikovShift_add L.carrier d e

lemma shift_mono (L : M.Lattice) {d e : ℝ} (hde : d ≤ e) :
    L.shift e ≤ L.shift d :=
  Submodule.realNovikovShift_mono L.carrier hde

private noncomputable def presentationRank (L : M.Lattice) : ℕ :=
  letI := L.finite
  Classical.choose
    (Module.Finite.exists_fin (R := RealNovikovPowerSeries A) (M := L.carrier))

private noncomputable def presentationGenerators (L : M.Lattice) :
    Fin (presentationRank L) → L.carrier :=
  letI := L.finite
  Classical.choose (Classical.choose_spec
    (Module.Finite.exists_fin (R := RealNovikovPowerSeries A) (M := L.carrier)))

private lemma presentationGenerators_span (L : M.Lattice) :
    Submodule.span (RealNovikovPowerSeries A)
      (Set.range (presentationGenerators L)) = ⊤ := by
  let := L.finite
  exact Classical.choose_spec (Classical.choose_spec
    (Module.Finite.exists_fin (R := RealNovikovPowerSeries A) (M := L.carrier)))

private noncomputable def presentationMap (L : M.Lattice) :
    RealNovikovSeries (Fin (presentationRank L) → A) →ₗ[RealNovikovSeries A] M.M :=
  (Fintype.linearCombination (RealNovikovSeries A)
    (fun i => (presentationGenerators L i : M.M))).comp
      (novikovPiEquiv (A := A) (P := fun _ : Fin (presentationRank L) => A)
        (ι := Unit) (⊤ : AddSubgroup ℝ)).toLinearMap

private lemma presentationMap_image_filtration_zero (L : M.Lattice) :
    presentationMap L ''
        (filtration (⊤ : AddSubgroup ℝ) (Fin (presentationRank L) → A) 0 :
          Set (RealNovikovSeries (Fin (presentationRank L) → A))) =
      (L.carrier : Set M.M) := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [presentationMap]
    erw [LinearMap.comp_apply]
    rw [Fintype.linearCombination_apply]
    apply L.carrier.sum_mem
    intro i hi
    let p : RealNovikovPowerSeries A :=
      ⟨(novikovPiEquiv (A := A) (⊤ : AddSubgroup ℝ) x) i, by
          intro d hd
          exact congrFun (hx d hd) i⟩
    change (p : RealNovikovSeries A) • (presentationGenerators L i : M.M) ∈ L.carrier
    exact L.carrier.smul_mem p (presentationGenerators L i).property
  · intro hy
    have hsurj : Function.Surjective
        (Fintype.linearCombination (RealNovikovPowerSeries A)
          (presentationGenerators L)) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination,
        presentationGenerators_span]
    obtain ⟨p, hp⟩ := hsurj ⟨y, hy⟩
    let v : Fin (presentationRank L) → RealNovikovSeries A :=
      fun i => (p i : RealNovikovSeries A)
    let x : RealNovikovSeries (Fin (presentationRank L) → A) :=
      (novikovPiEquiv (A := A) (⊤ : AddSubgroup ℝ)).symm v
    refine ⟨x, ?_, ?_⟩
    · intro d hd
      funext i
      change (p i : RealNovikovSeries A).coeff d = 0
      exact (p i).property d hd
    · rw [presentationMap]
      erw [LinearMap.comp_apply]
      change Fintype.linearCombination (RealNovikovSeries A)
        (fun i => (presentationGenerators L i : M.M)) v = y
      have hp_coe := congrArg Subtype.val hp
      rw [Fintype.linearCombination_apply]
      calc
        (∑ i, v i • (presentationGenerators L i : M.M)) =
            ∑ i, p i • (presentationGenerators L i : M.M) := by
          apply Finset.sum_congr rfl
          intro i hi
          rfl
        _ = y := by
          simpa [Fintype.linearCombination_apply] using hp_coe

private lemma presentationMap_image_filtration (L : M.Lattice) (d : ℝ) :
    presentationMap L ''
        (filtration (⊤ : AddSubgroup ℝ) (Fin (presentationRank L) → A) d :
          Set (RealNovikovSeries (Fin (presentationRank L) → A))) =
      (L.shift d : Set M.M) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz⟩ :=
      (mem_filtration_iff_exists_realNovikovMonomial_smul
        (A := A) x d).mp hx
    rw [hxz, map_smul]
    refine Submodule.mem_realNovikovShift.mpr ⟨presentationMap L z, ?_, rfl⟩
    change presentationMap L z ∈ (L.carrier : Set M.M)
    rw [← presentationMap_image_filtration_zero L]
    exact ⟨z, hz, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_realNovikovShift.mp hy
    have hz_image : z ∈ presentationMap L ''
        (filtration (⊤ : AddSubgroup ℝ) (Fin (presentationRank L) → A) 0 :
          Set (RealNovikovSeries (Fin (presentationRank L) → A))) := by
      rw [presentationMap_image_filtration_zero L]
      exact hz
    obtain ⟨x, hx, hqx⟩ := hz_image
    refine ⟨realNovikovMonomial A d • x, ?_, ?_⟩
    · simpa using realNovikovMonomial_smul_mem_filtration
        (A := A) x d 0 hx
    · rw [map_smul, hqx, hzy]

private lemma presentationMap_surjective (L : M.Lattice) :
    Function.Surjective (presentationMap L) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rw [← L.span_eq_top]
  apply Submodule.span_le.2
  intro y hy
  have hy_image : y ∈ presentationMap L ''
      (filtration (⊤ : AddSubgroup ℝ) (Fin (presentationRank L) → A) 0 :
        Set (RealNovikovSeries (Fin (presentationRank L) → A))) := by
    rw [presentationMap_image_filtration_zero L]
    exact hy
  obtain ⟨x, hx, hxy⟩ := hy_image
  exact ⟨x, hxy⟩

variable [TopologicalSpace M.M] [IsModuleTopology (RealNovikovSeries A) M.M]

/-- The shifted lattices form a neighborhood basis of zero for the module topology. -/
lemma nhds_zero_hasBasis (L : M.Lattice) :
    (𝓝 (0 : M.M)).HasBasis (fun _ : ℝ => True) (fun d => (L.shift d : Set M.M)) := by
  have hq := IsModuleTopology.isOpenQuotientMap_of_surjective (presentationMap_surjective L)
  have hmap := OneVarNovikovSeries.hasBasis_nhds_zero.map (presentationMap L)
  rw [hq.isOpenMap.map_nhds_eq hq.continuous.continuousAt, map_zero] at hmap
  refine hmap.congr (fun _ => Iff.rfl) ?_
  intro d hd
  exact presentationMap_image_filtration L d

/-- Every shifted lattice is open in the module topology. -/
lemma shift_isOpen (L : M.Lattice) (d : ℝ) : IsOpen (L.shift d : Set M.M) := by
  have := IsModuleTopology.isTopologicalAddGroup (RealNovikovSeries A) M.M
  exact (L.shift d).toAddSubgroup.isOpen_of_mem_nhds
    (L.nhds_zero_hasBasis.mem_of_mem (i := d) trivial)

/-- Every shifted lattice is closed in the module topology. -/
lemma shift_isClosed (L : M.Lattice) (d : ℝ) : IsClosed (L.shift d : Set M.M) := by
  have := IsModuleTopology.isTopologicalAddGroup (RealNovikovSeries A) M.M
  exact (L.shift d).toAddSubgroup.isClosed_of_isOpen (L.shift_isOpen d)

/-- A sequence whose successive differences eventually lie in every lattice
shift converges for the module topology. -/
lemma exists_limit_of_succ_diff_shift (L : M.Lattice) (x : ℕ → M.M)
    (h : ∀ D : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      x (n + 1) - x n ∈ L.shift D) :
    ∃ y : M.M, Tendsto x atTop (𝓝 y) := by
  have := IsModuleTopology.isTopologicalAddGroup (RealNovikovSeries A) M.M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (presentationMap L) LinearMap.id
    (presentationMap_surjective L)
  have hdiff : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0) :=
    L.nhds_zero_hasBasis.tendsto_right_iff.mpr fun D _ => eventually_atTop.mpr (h D)
  have hc : CauchySeq (s ∘ x) := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    simpa only [Function.comp_def, map_zero, map_sub] using
      ((IsModuleTopology.continuous_of_linearMap s).tendsto 0).comp hdiff
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨presentationMap L z, ?_⟩
  have hleft : Function.LeftInverse (presentationMap L) s := fun y => LinearMap.congr_fun hs y
  simpa only [← Function.comp_assoc, hleft.id, Function.id_comp] using
    ((IsModuleTopology.continuous_of_linearMap (presentationMap L)).tendsto z).comp hz

end Lattice

end NovikovIsocrystal

end Novikov
