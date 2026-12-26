module

public import Novikov.Descent.Abstract.Constant -- shake: keep (transport of constancy)
public import Novikov.Descent.Basic -- shake: keep (constancy of Novikov data)
public import Novikov.Descent.CoefficientMap -- shake: keep (composition of coefficient maps)
public import Novikov.Descent.SquareZeroDeformation
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Nilpotent deformation of real Novikov descent data

Induct on the kernel of a surjection. In the induction step the map factors through an
intermediate quotient, so we can apply both induction hypotheses without comparing quotients.
-/

public section

namespace Novikov.Descent

open Abstract

universe u

local notation "Γ" => (⊤ : AddSubgroup ℝ)

/-- Constancy lifts across a surjection with nilpotent kernel. -/
theorem novikovDescent_of_surjective_of_isNilpotent_ker
    {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B) (hq : Function.Surjective q)
    (hK : IsNilpotent (RingHom.ker q)) (M : NovikovDescentDatum.{0, u, u} Γ A)
    (hM : NovikovDescentDatum.IsConstant Γ B (M.baseChange (realCCoeffHom q))) :
    NovikovDescentDatum.IsConstant Γ A M := by
  let P : ∀ {R : Type u} [CommRing R], Ideal R → Prop := fun {R} _ K =>
    ∀ {S : Type u} [CommRing S] (f : R →+* S), Function.Surjective f → RingHom.ker f = K →
      ∀ N : NovikovDescentDatum.{0, u, u} Γ R,
        NovikovDescentDatum.IsConstant Γ S (N.baseChange (realCCoeffHom f)) →
          NovikovDescentDatum.IsConstant Γ R N
  suffices P (RingHom.ker q) from this q hq rfl M hM
  apply Ideal.IsNilpotent.induction_on (I := RingHom.ker q) hK
  · intro R _ K hK S _ f hf hker
    exact novikovDescent_squareZero_of_surjective R S f hf (by rw [hker, hK])
  · intro R _ I J hIJ hI hJI S _ f hf hker N hN
    have hIf : I ≤ RingHom.ker f := hker.symm ▸ hIJ
    let g := Ideal.Quotient.lift I f hIf
    have hg : Function.Surjective g := Ideal.Quotient.lift_surjective_of_surjective I hIf hf
    have hgker : RingHom.ker g = J.map (Ideal.Quotient.mk I) := by
      rw [Ideal.ker_quotient_lift f hIf, hker]
    apply hI (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Ideal.mk_ker N
    apply hJI g hg hgker
    exact (DescentDatum.isConstant_iff_of_iso (E := novikovExtendedCosimplicialRing Γ S)
      (novikovDescentBaseChangeCompIso (Ideal.Quotient.mk I) g N)).mpr hN

/-- Constancy lifts modulo a nilpotent ideal. -/
theorem novikovDescent_nilpotent (A : Type u) [CommRing A] (I : Ideal A) (hI : IsNilpotent I)
    (M : NovikovDescentDatum.{0, u, u} Γ A)
    (hM : NovikovDescentDatum.IsConstant Γ (A ⧸ I)
      (M.baseChange (realCCoeffHom (Ideal.Quotient.mk I)))) :
    NovikovDescentDatum.IsConstant Γ A M :=
  novikovDescent_of_surjective_of_isNilpotent_ker (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (by simpa only [Ideal.mk_ker] using hI) M hM

end Novikov.Descent
