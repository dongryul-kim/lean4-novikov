module

import Novikov.Topology.ModuleTopology -- shake: keep (Hausdorffness)
import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Novikov.Isocrystal.Lattice.Contraction
import Novikov.Isocrystal.Basic -- shake: keep (Frobenius and equivariant isomorphisms)
public import Novikov.Isocrystal.Constant -- shake: keep (direct API dependency)
import Novikov.Series.Frobenius.Submodule -- shake: keep (Frobenius-stable kernels)
import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
import Novikov.Series.Frobenius -- shake: keep (Frobenius and coefficient maps)
import Novikov.Series.Map -- shake: keep (coefficientwise linear maps)
import Novikov.Series.Module -- shake: keep (lmapNovikov)
import Novikov.Series.PowerSeries -- shake: keep (positive ideal and shifts)
import Novikov.Series.Projective -- shake: keep (projectivity descent)

/-!
# Constant Novikov isocrystals from lattices

This file proves that a Novikov isocrystal admitting a finite power-series
lattice on which Frobenius is congruent to the identity in positive degree is
constant.

A finite Frobenius-fixed generating family gives a presentation whose kernel
is coefficientwise constant by `FrobeniusLimitHyp.eq_submoduleSeries`. The isocrystal is thus the
module of series in the corresponding coefficient quotient. Projectivity
descends to this quotient by taking constant coefficients of a series splitting.
-/

@[expose] public section

open Novikov.LinearAlgebra Novikov.Topology

namespace Novikov

universe u

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]

namespace NovikovIsocrystal.Lattice

variable {M : NovikovIsocrystal (Λ := Λ) A}

private lemma presentationMap_frobenius {n : ℕ} (m : Fin n → M.M)
    (hm : ∀ i, M.frobeniusEquiv (m i) = m i) (x : RealNovikovSeries (Fin n → A)) :
    presentationMap m (frobenius Λ x) = M.frobeniusEquiv (presentationMap m x) := by
  classical
  let e := novikovPiEquiv (A := A) (P := fun _ : Fin n => A) (ι := Unit) (⊤ : AddSubgroup ℝ)
  change Fintype.linearCombination (RealNovikovSeries A) m (e (frobenius Λ x)) =
    M.frobeniusEquiv (Fintype.linearCombination (RealNovikovSeries A) m (e x))
  simp only [Fintype.linearCombination_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.frobeniusEquiv.map_smulₛₗ, hm i]
  congr 1

private noncomputable def fixedGeneratorKernel {n : ℕ} (m : Fin n → M.M) :
    Submodule A (RealNovikovSeries (Fin n → A)) :=
  (LinearMap.ker (presentationMap m)).restrictScalars A

private noncomputable def fixedGeneratorKernelZero {n : ℕ} (m : Fin n → M.M) :
    Submodule A (Fin n → A) :=
  constantTermSubmodule (fixedGeneratorKernel m)

private lemma fixedGeneratorKernel_eq {n : ℕ}
    (m : Fin n → M.M) (hm : ∀ i, M.frobeniusEquiv (m i) = m i) :
    fixedGeneratorKernel m = submoduleSeries (fixedGeneratorKernelZero m) := by
  let := moduleTopology (RealNovikovSeries A) M.M
  have := t2Space_of_projective (RealNovikovSeries A) M.M
  have := IsModuleTopology.toContinuousAdd (RealNovikovSeries A) M.M
  let q := presentationMap m
  have hq_cont := IsModuleTopology.continuous_of_linearMap q
  have hK : FrobeniusLimitHyp (Λ := Λ) (fixedGeneratorKernel m) := by
    refine ⟨?_, ?_, ?_⟩
    · change IsClosed (q ⁻¹' {0})
      exact isClosed_singleton.preimage hq_cont
    · intro x hx
      change q (frobenius Λ x) = 0
      rw [presentationMap_frobenius m hm]
      have hxq : q x = 0 := hx
      rw [hxq, map_zero]
    · intro d x hx
      change q
        ((NovikovSeries.monomial (1 : A)
          (fun _ : Unit => ⟨d, AddSubgroup.mem_top _⟩) : RealNovikovSeries A) • x) = 0
      rw [map_smul]
      have hxq : q x = 0 := hx
      rw [hxq, smul_zero]
  exact hK.eq_submoduleSeries

private noncomputable abbrev coefficientQuotient {n : ℕ} (m : Fin n → M.M) :=
  (Fin n → A) ⧸ fixedGeneratorKernelZero m

private noncomputable def seriesQuotientMap {n : ℕ} (m : Fin n → M.M) :
    RealNovikovSeries (Fin n → A) →ₗ[RealNovikovSeries A]
      RealNovikovSeries (coefficientQuotient m) :=
  lmapNovikov (⊤ : AddSubgroup ℝ) (fixedGeneratorKernelZero m).mkQ

private lemma seriesQuotientMap_surjective {n : ℕ} (m : Fin n → M.M) :
    Function.Surjective (seriesQuotientMap m) :=
  lmap_surjective _ (Submodule.mkQ_surjective _)

private lemma seriesQuotientMap_ker_eq {n : ℕ}
    (m : Fin n → M.M) (hm : ∀ i, M.frobeniusEquiv (m i) = m i) :
    LinearMap.ker (seriesQuotientMap m) = LinearMap.ker (presentationMap m) := by
  ext x
  change seriesQuotientMap m x = 0 ↔ x ∈ fixedGeneratorKernel m
  rw [fixedGeneratorKernel_eq m hm, mem_submoduleSeries, DFunLike.ext_iff]
  exact forall_congr' fun d => Submodule.Quotient.mk_eq_zero _

private noncomputable def fixedGeneratorSeriesEquiv {n : ℕ}
    (m : Fin n → M.M) (hm : ∀ i, M.frobeniusEquiv (m i) = m i)
    (hsurj : Function.Surjective (presentationMap m)) :
    RealNovikovSeries (coefficientQuotient m) ≃ₗ[RealNovikovSeries A] M.M :=
  ((seriesQuotientMap m).quotKerEquivOfSurjective (seriesQuotientMap_surjective m)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (seriesQuotientMap_ker_eq m hm) ≪≫ₗ
    (presentationMap m).quotKerEquivOfSurjective hsurj

private lemma fixedGeneratorSeriesEquiv_apply {n : ℕ}
    (m : Fin n → M.M) (hm : ∀ i, M.frobeniusEquiv (m i) = m i)
    (hsurj : Function.Surjective (presentationMap m)) (x : RealNovikovSeries (Fin n → A)) :
    fixedGeneratorSeriesEquiv m hm hsurj (seriesQuotientMap m x) = presentationMap m x := by
  simp only [fixedGeneratorSeriesEquiv, LinearEquiv.trans_apply]
  erw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

private lemma seriesQuotientMap_frobenius {n : ℕ} (m : Fin n → M.M)
    (x : RealNovikovSeries (Fin n → A)) :
    seriesQuotientMap m (frobenius Λ x) = frobenius Λ (seriesQuotientMap m x) :=
  (frobenius_comp_map (Λ := Λ) (fixedGeneratorKernelZero m).mkQ.toAddMonoidHom x).symm

private lemma fixedGeneratorSeriesEquiv_frobenius {n : ℕ}
    (m : Fin n → M.M) (hm : ∀ i, M.frobeniusEquiv (m i) = m i)
    (hsurj : Function.Surjective (presentationMap m))
    (x : RealNovikovSeries (coefficientQuotient m)) :
    fixedGeneratorSeriesEquiv m hm hsurj (frobenius Λ x) =
      M.frobeniusEquiv (fixedGeneratorSeriesEquiv m hm hsurj x) := by
  obtain ⟨y, rfl⟩ := seriesQuotientMap_surjective m x
  simp only [← seriesQuotientMap_frobenius, fixedGeneratorSeriesEquiv_apply,
    presentationMap_frobenius m hm]

/-- An isocrystal is constant if Frobenius acts on a lattice pointwise as the identity
modulo a positive shift. -/
theorem isConstant {M : NovikovIsocrystal.{u, u} (Λ := Λ) A} (L : M.Lattice)
    (hF : ∀ m : L.carrier, ∃ ε : ℝ, 0 < ε ∧
      M.frobeniusEquiv (m : M.M) - (m : M.M) ∈ L.shift ε) :
    M.IsConstant := by
  obtain ⟨n, m, hm_fixed, hm_span⟩ := L.exists_fixed_generators (fun x hx => hF ⟨x, hx⟩)
  let N := coefficientQuotient (fun i => (m i : M.M))
  let e : RealNovikovSeries N ≃ₗ[RealNovikovSeries A] M.M :=
    fixedGeneratorSeriesEquiv _ hm_fixed (L.presentationMap_surjective m hm_span)
  have : Module.Projective (RealNovikovSeries A) (RealNovikovSeries N) :=
    Module.Projective.of_equiv e.symm
  have : Module.Projective A N := module_projective_of_novikovSeries (⊤ : AddSubgroup ℝ) Unit
  have : Module.Finite A N := inferInstance
  let P : FiniteProjectiveModule A := { M := N }
  let c := constantSeriesEquiv (Λ := Λ) P
  refine ⟨P, ⟨isoOfLinearEquiv (M := constant P) (c.trans e) ?_⟩⟩
  intro x
  change M.frobeniusEquiv (e (c x)) = e (c ((constant P).frobeniusEquiv x))
  rw [constantSeriesEquiv_frobeniusEquiv]
  exact (fixedGeneratorSeriesEquiv_frobenius _ hm_fixed (L.presentationMap_surjective m hm_span)
    (c x)).symm

/-- An isocrystal is constant if the Frobenius errors on a lattice lie in the positive
ideal times the lattice. -/
theorem isConstant_of_positiveIdeal {M : NovikovIsocrystal.{u, u} (Λ := Λ) A} (L : M.Lattice)
    (hF : ∀ m : L.carrier, M.frobeniusEquiv (m : M.M) - (m : M.M) ∈
      RealNovikovPowerSeries.positiveIdeal (A := A) • L.carrier) : M.IsConstant :=
  L.isConstant fun m => (Submodule.mem_positiveIdeal_smul_iff_exists_realNovikovShift _ _).mp (hF m)

end NovikovIsocrystal.Lattice

end Novikov
