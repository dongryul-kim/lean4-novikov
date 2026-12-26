module

public import Novikov.Descent.CoefficientBaseChange
public import Novikov.Descent.Constancy -- shake: keep (isocrystal constancy criterion)
public import Novikov.Descent.Product
public import Novikov.Isocrystal.Injective
public import Novikov.Isocrystal.Constant -- shake: keep (constant functor)
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Real Novikov descent over reduced rings

A reduced ring embeds in the product of algebraic closures of the fraction
fields of its prime quotients. After extending coefficients along this map,
product-field descent makes every descent datum constant. Isocrystal
base-change compatibility and injectivity then descend constancy to the
original ring.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Novikov Novikov.Descent.Abstract Novikov.LinearAlgebra

namespace Novikov.Descent

/-- An algebraic closure of the fraction field of the residue domain at a
prime ideal. -/
abbrev algClosedResidueField (A : Type u) [CommRing A]
    (p : PrimeSpectrum A) : Type u :=
  AlgebraicClosure p.asIdeal.ResidueField

/-- The canonical map from a ring to the product of its algebraically closed
residue fields. -/
noncomputable def reducedEmbedding (A : Type u) [CommRing A] :
    A →+* (∀ p : PrimeSpectrum A, algClosedResidueField A p) :=
  RingHom.pi fun p =>
    (algebraMap p.asIdeal.ResidueField (algClosedResidueField A p)).comp
      (algebraMap A p.asIdeal.ResidueField)

/-- The canonical product map `reducedEmbedding` is injective for a reduced
ring. -/
lemma reducedEmbedding_injective (A : Type u) [CommRing A] [IsReduced A] :
    Function.Injective (reducedEmbedding A) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_bot]
    apply (nilradical_eq_zero A) ▸ (show x ∈ nilradical A from ?_)
    rw [PrimeSpectrum.nilradical_eq_iInf]
    rw [Ideal.mem_iInf]
    intro p
    rw [← Ideal.algebraMap_residueField_eq_zero]
    apply (algebraMap p.asIdeal.ResidueField
      (algClosedResidueField A p)).injective
    rw [map_zero]
    exact congrFun hx p
  · exact bot_le

/-- Over a reduced ring, the isocrystal attached to any real Novikov descent
datum is constant. -/
theorem descentToIsocrystal_obj_is_const_of_reduced
    {Λ : ℝ} [Fact (Λ > 1)]
    (A : Type u) [CommRing A] [IsReduced A]
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A) :
    ((descentToIsocrystal.{u, u} (Λ := Λ) A).obj M).IsConstant := by
  let K : PrimeSpectrum A → Type u := fun p => algClosedResidueField A p
  let B : Type u := ∀ p : PrimeSpectrum A, K p
  let f : A →+* B := reducedEmbedding A
  have h := isConstant_pi_of_isAlgClosed K (M.baseChange (realCCoeffHom f))
  have hI := (isConstant_descentToIsocrystal_obj_iff (Λ := Λ) _).mpr h
  exact NovikovIsocrystal.IsConstant.of_baseChange (reducedEmbedding_injective A)
    (hI.of_iso (descentToIsocrystalBaseChangeIso (Λ := Λ) f M).symm)

/-- Constant real Novikov descent over a reduced ring is an equivalence. -/
theorem vectToNovikovDescent_isEquivalence_reduced
    (A : Type u) [CommRing A] [IsReduced A] :
    (vectToNovikovDescent.{0, u, u}
      (⊤ : AddSubgroup ℝ) A).IsEquivalence := by
  let : Fact ((2 : ℝ) > 1) := ⟨by norm_num⟩
  exact vectToNovikovDescent_isEquivalence_of_isConstant_descentToIsocrystal (Λ := 2)
    (descentToIsocrystal_obj_is_const_of_reduced A)

/-- The bundled equivalence for constant real Novikov descent over a reduced
ring. -/
noncomputable def vectToNovikovDescentEquivalenceReduced
    (A : Type u) [CommRing A] [IsReduced A] :
    FiniteProjectiveModule.{u, u} A ≌
      NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A := by
  let F := vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) A
  haveI : F.IsEquivalence :=
    vectToNovikovDescent_isEquivalence_reduced A
  exact F.asEquivalence

end Novikov.Descent
