module

public import Novikov.Descent.Basic -- shake: keep (constant descent)
public import Novikov.Descent.Isocrystal
public import Novikov.Isocrystal.Basic -- shake: keep (Novikov isocrystals)
public import Novikov.Isocrystal.Constant
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (equivariant isomorphisms)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (ambient algebra action)
public import Novikov.LinearAlgebra.Projective -- shake: keep (finite projective modules)
public import Novikov.Series.OneVar.Basic -- shake: keep (real Novikov ring)
public import Novikov.Series.Ring -- shake: keep (coefficient algebra)
import Novikov.Descent.Abstract.ExtendedRightAction -- shake: keep (action on constants)
import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (effectiveness)
import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (extended action)
import Novikov.LinearAlgebra.Semilinear.Coherence -- shake: keep (ambient algebra action)
import Novikov.Series.Frobenius -- shake: keep (one-variable Frobenius)

/-!
# The isocrystal of a constant descent datum

The generic comparison for scalar extension along the algebra map identifies the explicit
module structure of constant descent with the coefficientwise one of constant isocrystals.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type*} [CommRing A]

/-- The isocrystal associated to a constant descent datum is constant. -/
noncomputable def descentToIsocrystalVectToNovikovDescentObjIso
    (P : FiniteProjectiveModule A) :
    (descentToIsocrystal (Λ := Λ) A).obj
        ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P) ≅
      (NovikovIsocrystal.constantFunctor (Λ := Λ) A).obj P := by
  let e := baseChangeAlongAlgebraMapEquiv A (RealNovikovSeries A) P.M
  refine NovikovIsocrystal.isoOfLinearEquiv e fun x => ?_
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
  let a := realFrobeniusExtendedRightAction (Λ := Λ) A
  have h := @ExtendedCosimplicialRing.RightAction.descendedAction_constant E a
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    P.M inferInstance P.instModule P.instFinite P.instProjective
  have he := baseChangeAlongAlgebraMapEquiv_semilinear A
    (frobeniusRingEquiv (Λ := Λ) (A := A)) (realFrobeniusRightAction_σ₁_fixes_π₀ A) P.M x
  exact he.trans (congrArg e (DFunLike.congr_fun h x).symm)

/-- The comparison with the constant isocrystal is natural in the coefficient module. -/
noncomputable def descentToIsocrystalCompVectToNovikovDescentIso :
    (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A) ⋙
        (descentToIsocrystal (Λ := Λ) A) ≅
      NovikovIsocrystal.constantFunctor (Λ := Λ) A :=
  NatIso.ofComponents (fun P => descentToIsocrystalVectToNovikovDescentObjIso (Λ := Λ) P) <| by
    intro P Q f
    symm
    apply Novikov.Isocrystal.Abstract.SemilinearModule.Hom.ext
    exact baseChangeAlongAlgebraMapEquiv_naturality A (RealNovikovSeries A)
      (show P.M →ₗ[A] Q.M from f)

end Novikov.Descent
