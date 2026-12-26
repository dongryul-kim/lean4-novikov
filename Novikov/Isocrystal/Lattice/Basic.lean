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

/-- A lattice has a finite family of power-series generators. -/
lemma exists_generators (L : M.Lattice) :
    ∃ n : ℕ, ∃ m : Fin n → L.carrier,
      Submodule.span (RealNovikovPowerSeries A) (Set.range fun i => (m i : M.M)) = L.carrier := by
  let := L.finite
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := RealNovikovPowerSeries A) (M := L.carrier)
  refine ⟨n, m, ?_⟩
  have h := congrArg (Submodule.map L.carrier.subtype) hm
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h

/-- The linear combination map for a finite family of vectors in an isocrystal,
with tuples of series written as series of tuples. -/
noncomputable def presentationMap {n : ℕ} (m : Fin n → M.M) :
    RealNovikovSeries (Fin n → A) →ₗ[RealNovikovSeries A] M.M :=
  (Fintype.linearCombination (RealNovikovSeries A) m).comp
    (novikovPiEquiv (A := A) (⊤ : AddSubgroup ℝ)).toLinearMap

section Presentation

variable (L : M.Lattice) {n : ℕ} (m : Fin n → L.carrier)
variable (hm : Submodule.span (RealNovikovPowerSeries A)
  (Set.range fun i => (m i : M.M)) = L.carrier)

include hm

private lemma presentationMap_image_filtration_zero :
    presentationMap (fun i => (m i : M.M)) ''
        (filtration (⊤ : AddSubgroup ℝ) (Fin n → A) 0 : Set (RealNovikovSeries (Fin n → A))) =
      (L.carrier : Set M.M) := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Fintype.linearCombination (RealNovikovSeries A) (fun i => (m i : M.M))
      (novikovPiEquiv (A := A) (⊤ : AddSubgroup ℝ) x) ∈ L.carrier
    rw [Fintype.linearCombination_apply]
    apply L.carrier.sum_mem
    intro i _
    let p : RealNovikovPowerSeries A :=
      ⟨novikovPiEquiv (A := A) (⊤ : AddSubgroup ℝ) x i, fun d hd => congrFun (hx d hd) i⟩
    exact L.carrier.smul_mem p (m i).property
  · intro hy
    have hy_range : y ∈ LinearMap.range
        (Fintype.linearCombination (RealNovikovPowerSeries A) (fun i => (m i : M.M))) := by
      rwa [Fintype.range_linearCombination, hm]
    obtain ⟨p, hp⟩ := hy_range
    let v : Fin n → RealNovikovSeries A := fun i => (p i : RealNovikovSeries A)
    let e : RealNovikovSeries (Fin n → A) ≃ₗ[RealNovikovSeries A] (Fin n → RealNovikovSeries A) :=
      novikovPiEquiv (⊤ : AddSubgroup ℝ)
    refine ⟨e.symm v, ?_, ?_⟩
    · intro d hd
      exact funext fun i => (p i).property d hd
    · change Fintype.linearCombination (RealNovikovSeries A) (fun i => (m i : M.M))
        (e (e.symm v)) = y
      rw [e.apply_symm_apply, Fintype.linearCombination_apply]
      rw [Fintype.linearCombination_apply] at hp
      exact hp

private lemma presentationMap_image_filtration (d : ℝ) :
    presentationMap (fun i => (m i : M.M)) ''
        (filtration (⊤ : AddSubgroup ℝ) (Fin n → A) d : Set (RealNovikovSeries (Fin n → A))) =
      (L.shift d : Set M.M) := by
  let q := presentationMap (fun i => (m i : M.M))
  have hzero := presentationMap_image_filtration_zero L m hm
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz⟩ := (mem_filtration_iff_exists_realNovikovMonomial_smul (A := A) x d).mp hx
    rw [hxz, map_smul]
    refine Submodule.mem_realNovikovShift.mpr ⟨q z, ?_, rfl⟩
    change q z ∈ (L.carrier : Set M.M)
    rw [← hzero]
    exact ⟨z, hz, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_realNovikovShift.mp hy
    have hz_image : z ∈ presentationMap (fun i => (m i : M.M)) ''
        (filtration (⊤ : AddSubgroup ℝ) (Fin n → A) 0 : Set (RealNovikovSeries (Fin n → A))) := by
      rwa [hzero]
    obtain ⟨x, hx, hqx⟩ := hz_image
    refine ⟨realNovikovMonomial A d • x, ?_, ?_⟩
    · simpa using realNovikovMonomial_smul_mem_filtration (A := A) x d 0 hx
    · change q (realNovikovMonomial A d • x) = y
      rw [map_smul, hqx, hzy]

/-- A family of power-series generators of a lattice gives a surjective presentation. -/
lemma presentationMap_surjective :
    Function.Surjective (presentationMap (fun i => (m i : M.M))) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← L.span_eq_top]
  apply Submodule.span_le.2
  intro y hy
  have hy_image : y ∈ presentationMap (fun i => (m i : M.M)) ''
      (filtration (⊤ : AddSubgroup ℝ) (Fin n → A) 0 : Set (RealNovikovSeries (Fin n → A))) := by
    rwa [presentationMap_image_filtration_zero L m hm]
  obtain ⟨x, _, hxy⟩ := hy_image
  exact ⟨x, hxy⟩

end Presentation

variable [TopologicalSpace M.M] [IsModuleTopology (RealNovikovSeries A) M.M]

/-- The shifted lattices form a neighborhood basis of zero for the module topology. -/
lemma nhds_zero_hasBasis (L : M.Lattice) :
    (𝓝 (0 : M.M)).HasBasis (fun _ : ℝ => True) (fun d => (L.shift d : Set M.M)) := by
  obtain ⟨n, m, hm⟩ := L.exists_generators
  have hq := IsModuleTopology.isOpenQuotientMap_of_surjective (L.presentationMap_surjective m hm)
  have hmap := OneVarNovikovSeries.hasBasis_nhds_zero.map (presentationMap (fun i => (m i : M.M)))
  rw [hq.isOpenMap.map_nhds_eq hq.continuous.continuousAt, map_zero] at hmap
  exact hmap.congr (fun _ => Iff.rfl) (fun d _ => L.presentationMap_image_filtration m hm d)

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
  obtain ⟨n, m, hm⟩ := L.exists_generators
  let q := presentationMap (fun i => (m i : M.M))
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (L.presentationMap_surjective m hm)
  have hdiff : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 0) :=
    L.nhds_zero_hasBasis.tendsto_right_iff.mpr fun D _ => eventually_atTop.mpr (h D)
  have hc : CauchySeq (s ∘ x) := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    simpa only [Function.comp_def, map_zero, map_sub] using
      ((IsModuleTopology.continuous_of_linearMap s).tendsto 0).comp hdiff
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨q z, ?_⟩
  have hleft : Function.LeftInverse q s := fun y => LinearMap.congr_fun hs y
  simpa only [← Function.comp_assoc, hleft.id, Function.id_comp] using
    ((IsModuleTopology.continuous_of_linearMap q).tendsto z).comp hz

end Lattice

end NovikovIsocrystal

end Novikov
