module

public import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (datum reduction)
public import Novikov.Descent.Basic -- shake: keep (constant functor)
public import Novikov.Descent.CoefficientBaseChange -- shake: keep (isocrystal base change)
public import Novikov.Descent.CoefficientMap -- shake: keep (coefficient extension)
public import Novikov.Descent.Nilpotent
public import Novikov.Descent.Reduced
public import Novikov.Isocrystal.BaseChange -- shake: keep (reduction of isocrystals)
public import Novikov.Isocrystal.Constant -- shake: keep (constant isocrystals)
public import Novikov.Isocrystal.Lattice
public import Novikov.RingTheory.ModuleLifting -- shake: keep (module reduction)
public import Novikov.Series.Basic -- shake: keep (coefficients)
public import Novikov.Series.OneVar.Basic -- shake: keep (positive series)
public import Novikov.Series.PowerSeries -- shake: keep (positive ideal)
public import Novikov.Series.Ring -- shake: keep (coefficient ring maps)
public import Mathlib.RingTheory.Noetherian.Nilpotent
import Novikov.Descent.Constancy -- shake: keep (constancy of descent data)
import Novikov.LinearAlgebra.BaseChange -- shake: keep (semilinear scalar-extension unit)
import Novikov.Series.Frobenius -- shake: keep (Frobenius preserves the filtration)
import Novikov.Series.OneVar.Filtration -- shake: keep (positivity criterion)
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Operations

/-!
# Real Novikov descent over arbitrary commutative rings

Lift a finite generating family fixed by Frobenius modulo the nilradical and add
kernel residuals to generate the original isocrystal. The nonpositive coefficients
of the Frobenius errors generate a nilpotent ideal. Modulo that ideal the lattice
criterion gives constancy, which lifts through the nilpotent thickening.
-/

@[expose] public section

noncomputable section

open CategoryTheory TensorProduct
open Novikov Novikov.Descent.Abstract Novikov.LinearAlgebra Novikov.RingTheory
open Novikov.OneVarNovikovSeries (IsPositive)

namespace Novikov.Descent

universe u v

local notation "Γ" => (⊤ : AddSubgroup ℝ)

private lemma one_tmul_span_eq_top
    {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (g : ι → M)
    (hg : Submodule.span R (Set.range g) = ⊤) :
    Submodule.span S (Set.range fun i => (1 : S) ⊗ₜ[R] g i) = ⊤ := by
  change Submodule.span S (Set.range (TensorProduct.mk R S M 1 ∘ g)) = ⊤
  rw [Set.range_comp, ← Submodule.baseChange_span, hg, Submodule.baseChange_top]

section Isocrystal

variable {Λ : ℝ} [Fact (Λ > 1)] {A B : Type u} [CommRing A] [CommRing B]

private lemma baseChangeUnit_frobeniusEquiv (q : A →+* B)
    (I : NovikovIsocrystal (Λ := Λ) A) (x : I.M) :
    (I.baseChange q).frobeniusEquiv (baseChangeUnit (realNovikovSeriesMap q) x) =
      baseChangeUnit (realNovikovSeriesMap q) (I.frobeniusEquiv x) := by
  rw [baseChangeUnit_apply, NovikovIsocrystal.baseChange_frobeniusEquiv_tmul, map_one,
    baseChangeUnit_apply]

/-- Lift fixed generators of the constant reduction and adjoin kernel residuals of
an original generating family. -/
private lemma exists_generators_reduction_frobenius_error_zero
    (q : A →+* B) (hq : Function.Surjective q) (I : NovikovIsocrystal.{u, u} (Λ := Λ) A)
    (hI : (I.baseChange q).IsConstant) :
    ∃ n k : ℕ, ∃ g : Fin n ⊕ Fin k → I.M,
      Submodule.span (RealNovikovSeries A) (Set.range g) = ⊤ ∧
      ∀ i, baseChangeUnit (realNovikovSeriesMap q) (I.frobeniusEquiv (g i) - g i) = 0 := by
  classical
  obtain ⟨P, ⟨e⟩⟩ := (NovikovIsocrystal.isConstant_iff_exists _).mp hI
  let qR := realNovikovSeriesMap q
  have hqR : Function.Surjective qR := mapRingHom_surjective q hq
  let ρ := e.hom.toLinearMap.comp (baseChangeUnit (M := I.M) qR)
  have hρ : Function.Surjective ρ :=
    (NovikovIsocrystal.isoToLinearEquiv e).surjective.comp (reductionMap_surjective qR hqR)
  have hρF (x : I.M) :
      ρ (I.frobeniusEquiv x) = (NovikovIsocrystal.constant P).frobeniusEquiv (ρ x) := by
    change e.hom.toLinearMap (baseChangeUnit qR (I.frobeniusEquiv x)) = _
    rw [← baseChangeUnit_frobeniusEquiv q I]
    exact (e.hom.commute_frobenius (baseChangeUnit qR x)).symm
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := B) (M := P.M)
  let w : Fin n → (NovikovIsocrystal.constant (Λ := Λ) P).M :=
    fun i => (1 : RealNovikovSeries B) ⊗ₜ[B] v i
  have hw := (span_range_eq_top_iff_surjective_fintypeLinearCombination _ w).mp
    (one_tmul_span_eq_top v hv)
  choose m hm using fun i => hρ (w i)
  obtain ⟨k, z, hz⟩ := Module.Finite.exists_fin (R := RealNovikovSeries A) (M := I.M)
  choose b hb using fun j => hw (ρ (z j))
  choose a ha using fun j i => hqR (b j i)
  let r : Fin k → I.M := fun j => z j - ∑ i, a j i • m i
  have hr (j : Fin k) : ρ (r j) = 0 := by
    simp only [r, map_sub, map_sum, map_smulₛₗ, ha, hm, sub_eq_zero]
    exact (hb j).symm
  let g : Fin n ⊕ Fin k → I.M := Sum.elim m r
  refine ⟨n, k, g, ?_, ?_⟩
  · rw [← top_le_iff, ← hz, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← sub_add_cancel (z j) (∑ i, a j i • m i)]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
  · intro i
    apply (NovikovIsocrystal.isoToLinearEquiv e).injective
    change ρ (I.frobeniusEquiv (g i) - g i) = e.hom.toLinearMap 0
    rw [map_sub, map_zero, sub_eq_zero, hρF]
    rcases i with i | j
    · change (NovikovIsocrystal.constant P).frobeniusEquiv (ρ (m i)) = ρ (m i)
      rw [hm]
      exact (NovikovIsocrystal.constantFixedSectionsEquiv (Λ := Λ) P (v i)).property
    · change (NovikovIsocrystal.constant P).frobeniusEquiv (ρ (r j)) = ρ (r j)
      simp [hr]

private lemma exists_frobenius_error_coefficients {ι : Type v} [Fintype ι]
    (q : A →+* B) (hq : Function.Surjective q) (I : NovikovIsocrystal (Λ := Λ) A)
    (g : ι → I.M) (hg : Submodule.span (RealNovikovSeries A) (Set.range g) = ⊤)
    (hzero : ∀ i, baseChangeUnit (realNovikovSeriesMap q) (I.frobeniusEquiv (g i) - g i) = 0) :
    ∃ c : ι → ι → RealNovikovSeries A,
      (∀ i, I.frobeniusEquiv (g i) - g i = ∑ j, c i j • g j) ∧
      ∀ i j, c i j ∈ RingHom.ker (realNovikovSeriesMap q) := by
  classical
  let qR := realNovikovSeriesMap q
  have herr (i : ι) : I.frobeniusEquiv (g i) - g i ∈
      RingHom.ker qR • Submodule.span (RealNovikovSeries A) (Set.range g) := by
    rw [hg, ← reductionMap_ker qR (mapRingHom_surjective q hq)]
    exact hzero i
  choose c hc hsum using fun i =>
    (Submodule.mem_ideal_smul_span_iff_exists_sum (RingHom.ker qR) g _).mp (herr i)
  refine ⟨fun i j => c i j, fun i => ?_, hc⟩
  exact (hsum i).symm.trans (Finsupp.sum_fintype (c i) (fun j a => a • g j)
    (fun _ => zero_smul _ _))

end Isocrystal

/-- A finite family of real Novikov series vanishing modulo the nilradical
becomes strictly positive after quotienting by a nilpotent ideal. -/
lemma exists_nilpotent_ideal_coefficients_positive
    {A : Type u} {ι : Type v} [CommRing A] [Finite ι]
    (c : ι → ι → RealNovikovSeries A)
    (hc : ∀ i j, c i j ∈ RingHom.ker (realNovikovSeriesMap (Ideal.Quotient.mk (nilradical A)))) :
    ∃ J : Ideal A, IsNilpotent J ∧
      ∀ i j, IsPositive (realNovikovSeriesMap (Ideal.Quotient.mk J) (c i j)) := by
  let S : Set A := ⋃ i, ⋃ j, (fun d : Γ => (c i j).coefficient d) ''
    {d | d ∈ (c i j).support ∧ (d : ℝ) ≤ 0}
  have hS : S.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    ((c i j).finite_support_le 0).image _
  have hSnil : S ⊆ nilradical A := by
    intro a ha
    simp only [S, Set.mem_iUnion] at ha
    obtain ⟨i, j, d, _, rfl⟩ := ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (DFunLike.congr_fun (RingHom.mem_ker.mp (hc i j)) (oneVarExponent d))
  let J := Ideal.span S
  have hJ : J.FG := Submodule.fg_span hS
  refine ⟨J, hJ.isNilpotent_iff_le_nilradical.mpr (Ideal.span_le.mpr hSnil), ?_⟩
  intro i j d hd
  change Ideal.Quotient.mk J ((c i j).coefficient d) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  by_cases h : (c i j).coefficient d = 0
  · rw [h]
    exact J.zero_mem
  · exact Ideal.subset_span <| Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, d, ⟨h, hd⟩, rfl⟩⟩

/-- Positive Frobenius-error coefficients on a finite generating family
produce a lattice on which every Frobenius error lies in the positive ideal. -/
lemma exists_lattice_frobenius_error_positive
    {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} {ι : Type v} [CommRing A] [Fintype ι]
    (I : NovikovIsocrystal.{u, u} (Λ := Λ) A)
    (g : ι → I.M) (hg : Submodule.span (RealNovikovSeries A) (Set.range g) = ⊤)
    (c : ι → ι → RealNovikovSeries A)
    (herror : ∀ i, I.frobeniusEquiv (g i) - g i = ∑ j, c i j • g j)
    (J : Ideal A)
    (hcpos : ∀ i j, IsPositive (realNovikovSeriesMap (Ideal.Quotient.mk J) (c i j))) :
    let I' := I.baseChange (Ideal.Quotient.mk J)
    ∃ L : I'.Lattice,
      ∀ x : L.carrier,
        I'.frobeniusEquiv (x : I'.M) - (x : I'.M) ∈
          RealNovikovPowerSeries.positiveIdeal (A := A ⧸ J) • L.carrier := by
  classical
  let q := Ideal.Quotient.mk J
  let I' := I.baseChange q
  let ρ := baseChangeUnit (M := I.M) (realNovikovSeriesMap q)
  let g' : ι → I'.M := ρ ∘ g
  let L : I'.Lattice :=
    { carrier := Submodule.span (RealNovikovPowerSeries (A ⧸ J)) (Set.range g')
      finite := Module.Finite.span_of_finite _ (Set.finite_range g')
      span_eq_top := by
        let := realNovikovSeriesAlgebra q
        rw [Submodule.span_span_of_tower]
        exact one_tmul_span_eq_top (S := RealNovikovSeries (A ⧸ J)) g hg }
  let K := RealNovikovPowerSeries.positiveIdeal (A := A ⧸ J) • L.carrier
  suffices ∀ y ∈ L.carrier, I'.frobeniusEquiv y - y ∈ K from
    ⟨L, fun x => this x x.property⟩
  intro y hy
  change y ∈ Submodule.span (RealNovikovPowerSeries (A ⧸ J)) (Set.range g') at hy
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨i, rfl⟩ := hy
    have hi := congrArg ρ (herror i)
    simp only [map_sub, map_sum, map_smulₛₗ] at hi
    rw [← baseChangeUnit_frobeniusEquiv q I] at hi
    change I'.frobeniusEquiv (g' i) - g' i ∈ K
    rw [show I'.frobeniusEquiv (g' i) - g' i = _ from hi]
    refine Submodule.sum_mem _ fun j _ => ?_
    let a : RealNovikovPowerSeries (A ⧸ J) :=
      ⟨realNovikovSeriesMap q (c i j), (OneVarNovikovSeries.isPositive_iff.mp (hcpos i j)).1⟩
    change a • g' j ∈ K
    exact Submodule.smul_mem_smul
      (RealNovikovPowerSeries.mem_positiveIdeal_iff_isPositive.mpr (hcpos i j))
      (Submodule.subset_span ⟨j, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz =>
    simpa only [map_add, add_sub_add_comm] using K.add_mem hy hz
  | smul a y hy ih =>
    let Fa : RealNovikovPowerSeries (A ⧸ J) :=
      ⟨frobenius Λ (a : RealNovikovSeries (A ⧸ J)), by
        simpa only [mem_realNovikovPowerSeries, mul_zero] using
          frobenius_filtration (Λ := Λ) _ 0 a.property⟩
    have hFa : Fa - a ∈ RealNovikovPowerSeries.positiveIdeal :=
      RealNovikovPowerSeries.mem_positiveIdeal_iff_isPositive.mpr
        (RealNovikovPowerSeries.frobenius_sub_self_isPositive a)
    -- F(a y) - a y = F(a) (F(y) - y) + (F(a) - a) y.
    have h := K.add_mem (K.smul_mem Fa ih) (Submodule.smul_mem_smul hFa hy)
    rw [smul_sub, sub_smul, sub_add_sub_cancel] at h
    change I'.frobeniusEquiv ((a : RealNovikovSeries (A ⧸ J)) • y) -
      (a : RealNovikovSeries (A ⧸ J)) • y ∈ K
    rw [map_smulₛₗ]
    exact h

/-- Every real Novikov descent datum becomes constant after quotienting by a
nilpotent ideal. -/
theorem exists_nilpotent_ideal_descent_const
    (A : Type u) [CommRing A] (M : NovikovDescentDatum.{0, u, u} Γ A) :
    ∃ J : Ideal A, IsNilpotent J ∧
      NovikovDescentDatum.IsConstant Γ (A ⧸ J)
        (M.baseChange (realCCoeffHom (Ideal.Quotient.mk J))) := by
  let : Fact ((2 : ℝ) > 1) := ⟨by norm_num⟩
  let q := Ideal.Quotient.mk (nilradical A)
  let I := (descentToIsocrystal.{u, u} (Λ := 2) A).obj M
  let : IsReduced (A ⧸ nilradical A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical (⊥ : Ideal A))
  have hred : (I.baseChange q).IsConstant :=
    (descentToIsocrystal_obj_is_const_of_reduced (Λ := 2) _ (M.baseChange (realCCoeffHom q))).of_iso
      (descentToIsocrystalBaseChangeIso q M).symm
  obtain ⟨n, k, g, hg, hzero⟩ :=
    exists_generators_reduction_frobenius_error_zero q Ideal.Quotient.mk_surjective I hred
  obtain ⟨c, herror, hc⟩ :=
    exists_frobenius_error_coefficients q Ideal.Quotient.mk_surjective I g hg hzero
  obtain ⟨J, hJ, hcpos⟩ := exists_nilpotent_ideal_coefficients_positive c hc
  obtain ⟨L, hL⟩ := exists_lattice_frobenius_error_positive I g hg c herror J hcpos
  exact ⟨J, hJ, (isConstant_descentToIsocrystal_obj_iff (Λ := 2) _).mp
    ((L.isConstant_of_positiveIdeal hL).of_iso
      (descentToIsocrystalBaseChangeIso (Ideal.Quotient.mk J) M))⟩

/-- Constant real Novikov descent is an equivalence over every commutative ring. -/
theorem vectToNovikovDescent_isEquivalence_real (A : Type u) [CommRing A] :
    (vectToNovikovDescent.{0, u, u} Γ A).IsEquivalence := by
  refine vectToNovikovDescent_isEquivalence_of_isConstant fun M => ?_
  obtain ⟨J, hJ, hM⟩ := exists_nilpotent_ideal_descent_const A M
  exact novikovDescent_nilpotent A J hJ M hM

/-- The bundled equivalence for constant real Novikov descent over an arbitrary
commutative ring. -/
noncomputable def vectToNovikovDescentEquivalenceReal (A : Type u) [CommRing A] :
    FiniteProjectiveModule.{u, u} A ≌ NovikovDescentDatum.{0, u, u} Γ A := by
  letI := vectToNovikovDescent_isEquivalence_real A
  exact (vectToNovikovDescent Γ A).asEquivalence

end Novikov.Descent
