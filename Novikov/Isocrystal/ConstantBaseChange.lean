module

public import Novikov.Isocrystal.BaseChange
public import Novikov.Isocrystal.Constant
public import Novikov.Isocrystal.Basic -- shake: keep (equivariant isomorphisms)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (unit of scalar extension)
import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (extensionality on generators)
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (coefficient functor)
public import Novikov.Series.Module.Compatibility -- shake: keep (coefficient base change)
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Coefficient base change of constant isocrystals

`constantBaseChangeIso` compares extending the coefficients of a constant isocrystal with
forming the constant isocrystal of the extended module. Both equivariance and naturality
can be tested on the original generators `1 ⊗ (1 ⊗ p)`.
-/

@[expose] public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace Novikov.NovikovIsocrystal

open LinearAlgebra

universe u v

variable {Λ : ℝ} [Fact (Λ > 1)] {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) (P : FiniteProjectiveModule.{u, v} A)

/-- The comparison between the two tensor presentations. -/
noncomputable def constantBaseChangeLinearEquiv :
    ((constant (Λ := Λ) P).baseChange f).M ≃ₗ[RealNovikovSeries B]
      (constant (Λ := Λ) (P.baseChange f)).M :=
  coefficientModuleBaseChangeEquiv (ι := Unit) f P

@[simp]
lemma constantBaseChangeLinearEquiv_tmul (s : RealNovikovSeries B) (r : RealNovikovSeries A)
    (p : P.M) :
    constantBaseChangeLinearEquiv (Λ := Λ) f P
      (s ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f] (r ⊗ₜ[A] p)) =
      (realNovikovSeriesMap f r * s) ⊗ₜ[B] baseChangeUnit f p := rfl

lemma constantBaseChangeLinearEquiv_commute
    (x : ((constant (Λ := Λ) P).baseChange f).M) :
    (constant (Λ := Λ) (P.baseChange f)).frobeniusEquiv (constantBaseChangeLinearEquiv f P x) =
      constantBaseChangeLinearEquiv f P
        (((constant (Λ := Λ) P).baseChange f).frobeniusEquiv x) := by
  let R := RealNovikovSeries A
  let S := RealNovikovSeries B
  let : Algebra R S := realNovikovSeriesAlgebra f
  let X := (constant (Λ := Λ) P).baseChange f
  let Y := constant (Λ := Λ) (P.baseChange f)
  let e := constantBaseChangeLinearEquiv (Λ := Λ) f P
  suffices Y.frobeniusEquiv.toLinearMap.comp e.toLinearMap =
      e.toLinearMap.comp X.frobeniusEquiv.toLinearMap from LinearMap.congr_fun this x
  refine baseChange_ext₂_of_algebra (A := A) (R := R) (S := S) (M := P.M) fun p => ?_
  let q := realNovikovSeriesMap f
  let F := frobeniusRingHom (Λ := Λ) (A := B)
  let G := frobeniusRingHom (Λ := Λ) (A := A)
  change F (q 1 * 1) ⊗ₜ[B] baseChangeUnit f p = (q (G 1) * F 1) ⊗ₜ[B] baseChangeUnit f p
  simp

/-- Forming the constant isocrystal commutes naturally with coefficient base change. -/
noncomputable def constantBaseChangeIso :
    (constantFunctor.{u, v} (Λ := Λ) A ⋙ baseChangeFunctor f) ≅
      (FiniteProjectiveModule.baseChangeFunctor f ⋙ constantFunctor (Λ := Λ) B) := by
  refine NatIso.ofComponents (fun P => isoOfLinearEquiv (constantBaseChangeLinearEquiv f P)
    (constantBaseChangeLinearEquiv_commute f P)) ?_
  intro P Q φ
  let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
  apply hom_ext
  refine baseChange_ext₂_of_algebra (A := A) (R := RealNovikovSeries A) (S := RealNovikovSeries B)
    (M := P.M) fun p => ?_
  rfl

@[simp]
lemma constantBaseChangeIso_hom_toLinearMap :
    ((constantBaseChangeIso (Λ := Λ) f).hom.app P).toLinearMap =
      (constantBaseChangeLinearEquiv f P).toLinearMap := rfl

@[simp]
lemma constantBaseChangeIso_inv_toLinearMap :
    ((constantBaseChangeIso (Λ := Λ) f).inv.app P).toLinearMap =
      (constantBaseChangeLinearEquiv f P).symm.toLinearMap := rfl

@[simp↓]
lemma constantBaseChangeIso_hom_tmul (s : RealNovikovSeries B) (r : RealNovikovSeries A)
    (p : P.M) :
    (constantBaseChangeIso (Λ := Λ) f).hom.app P
      (s ⊗ₜ[RealNovikovSeries A,realNovikovSeriesMap f] (r ⊗ₜ[A] p)) =
      (realNovikovSeriesMap f r * s) ⊗ₜ[B] baseChangeUnit f p := rfl

/-- Constantness is preserved by coefficient base change. -/
lemma IsConstant.baseChange {M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (hM : IsConstant.{u, v} M) : IsConstant.{u, max u v} (M.baseChange f) := by
  obtain ⟨Q, ⟨e⟩⟩ := hM
  exact ⟨Q.baseChange f, ⟨((constantBaseChangeIso (Λ := Λ) f).app Q).symm ≪≫
    (baseChangeFunctor f).mapIso e⟩⟩

end Novikov.NovikovIsocrystal
