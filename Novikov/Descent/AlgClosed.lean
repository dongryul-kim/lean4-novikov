module

public import Novikov.Descent.AlgClosed.Triangular
public import Novikov.Descent.Constancy
public import Novikov.Descent.Basic -- shake: keep (constant functor, second face)
public import Novikov.Descent.Abstract.Basic -- shake: keep (generators)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (second pullback)
public import Novikov.Descent.Isocrystal -- shake: keep (associated isocrystal)
public import Novikov.Descent.Isocrystal.DescendedFrobenius -- shake: keep (action on M)
public import Novikov.Descent.Recovery.Diagram -- shake: keep (Frobenius on generators)
public import Novikov.Isocrystal.Constant -- shake: keep (essential image)
public import Novikov.Isocrystal.Field.Triangular
import Novikov.Descent.AlgClosed.Frobenius -- shake: keep (second face and Frobenius)
import Novikov.Descent.FullFaithful -- shake: keep (FM2_tmulπ₂)
import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (FM2)
import Novikov.Descent.Isocrystal.FaceFrobenius -- shake: keep (F2)
import Novikov.Isocrystal.Abstract.Category -- shake: keep (equivariant isomorphisms)
import Novikov.Isocrystal.Basic -- shake: keep (Frobenius equivalence)
public import Novikov.Series.Frobenius -- shake: keep (one-variable Frobenius)
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Constant descent over algebraically closed fields

Triangularize the associated isocrystal. In these coordinates the descent generators give
spanning fixed solutions over the second face. Splitting off the last row inductively then
trivializes the triangular action. Full faithfulness lifts this trivialization to descent data.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract Matrix
open Novikov.NovikovIsocrystal

namespace Novikov.Descent

universe u

variable {Λ : ℝ} [Fact (Λ > 1)] {K : Type u} [Field K] {n : ℕ}

local notation "Γ" => (⊤ : AddSubgroup ℝ)
local notation "R" => RealNovikovSeries K
local notation "S" => CosimplicialRing.R₂ (realC K)
local notation "π" => CosimplicialRing.π₂ (realC K)
local notation "σ" => frobeniusRingHom (Λ := Λ) (A := K)
local notation "F" => F2 (Λ := Λ) K

section Coordinates

attribute [local instance] instAlgebraR₁RealCR₂

variable (M : NovikovDescentDatum Γ K)
  (e : M.M ≃ₗ[(realC K).R₁] (Fin n → (realC K).R₁))

/-- Coordinates on the second pullback induced by coordinates on `M`. -/
private noncomputable def secondFaceCoordinates :
    π₂s (realC K) M.M ≃ₗ[S] (Fin n → S) :=
  (LinearEquiv.baseChange _ S _ _ e).trans (TensorProduct.piScalarRight (realC K).R₁ S S (Fin n))

private lemma secondFaceCoordinates_tmul (s : S) (m : M.M) :
    secondFaceCoordinates M e (s ⊗ₜ[(realC K).R₁] m) = s • (π ∘ e m) := by
  funext i
  change e m i • s = s * π (e m i)
  rw [Algebra.smul_def, mul_comm]
  rfl

/-- In these coordinates the Frobenius on the second pullback is given by `T.map π₂`. -/
private lemma secondFaceCoordinates_FM2 (T : Matrix (Fin n) (Fin n) (realC K).R₁)
    (hF : ∀ m, e (descentFrobenius (Λ := Λ) K M m) = T *ᵥ (σ ∘ e m))
    (x : π₂s (realC K) M.M) :
    secondFaceCoordinates M e (FM2 (Λ := Λ) K M x) =
      T.map π *ᵥ (F ∘ secondFaceCoordinates M e x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, ← mulVec_add]
    exact congrArg _ (funext fun i => (map_add F _ _).symm)
  | tmul s m =>
    rw [FM2_tmulπ₂, secondFaceCoordinates_tmul, secondFaceCoordinates_tmul, hF]
    have h : F ∘ (s • (π ∘ e m)) = F s • (π ∘ (σ ∘ e m)) := by
      funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, F2_π₂_apply]
      rfl
    rw [h, mulVec_smul]
    exact congrArg (F s • ·) (funext (RingHom.map_mulVec π T (σ ∘ e m)))

/-- The fixed solutions include the coordinates of all the descent generators `M.delta m`. -/
lemma matrixFixedSpans_of_descent (T : Matrix (Fin n) (Fin n) R)
    (hF : ∀ m, e (descentFrobenius (Λ := Λ) K M m) = T *ᵥ (σ ∘ e m)) :
    MatrixFixedSpans (Λ := Λ) T := by
  intro l hl
  apply (LinearMap.cancel_right (g := (secondFaceCoordinates M e).toLinearMap)
    (secondFaceCoordinates M e).surjective).mp
  apply M.ext_of_delta
  intro m
  apply hl (secondFaceCoordinates M e (M.delta m))
  exact (congrArg (secondFaceCoordinates M e) (FM2_delta (Λ := Λ) K M m)).symm.trans
    (secondFaceCoordinates_FM2 (Λ := Λ) M e T hF _)

end Coordinates

/-- Coordinatewise Frobenius identifies an isocrystal with the constant free isocrystal. -/
private lemma isConstant_of_coordinates (I : NovikovIsocrystal.{u, u} (Λ := Λ) K)
    (e : I.M ≃ₗ[R] (Fin n → R)) (he : ∀ x, e (I.frobeniusEquiv x) = σ ∘ e x) :
    I.IsConstant := by
  let P : FiniteProjectiveModule K := { M := Fin n → K }
  let J := constant (Λ := Λ) P
  let f : J.M ≃ₗ[R] (Fin n → R) := TensorProduct.piScalarRight K R R (Fin n)
  have hf (x : J.M) : f (J.frobeniusEquiv x) = σ ∘ f x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      erw [map_add, map_add f, hx, hy, map_add f]
      exact funext fun i => (map_add σ (f x i) (f y i)).symm
    | tmul r v => rfl
  refine ⟨P, ⟨show J ≅ I from
    NovikovIsocrystal.isoOfLinearEquiv (f.trans e.symm) fun x => e.injective ?_⟩⟩
  change e (I.frobeniusEquiv (e.symm (f x))) = e (e.symm (f (J.frobeniusEquiv x)))
  rw [he, hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Over an algebraically closed field the associated isocrystal is constant. -/
theorem isConstant_descentToIsocrystal_obj_of_isAlgClosed [IsAlgClosed K]
    (M : NovikovDescentDatum.{0, u, u} Γ K) :
    ((descentToIsocrystal.{u, u} (Λ := Λ) K).obj M).IsConstant := by
  let I := (descentToIsocrystal.{u, u} (Λ := Λ) K).obj M
  obtain ⟨n, e, c, T, ht, hd, hF⟩ := NovikovIsocrystal.exists_upperTriangular I
  have h := matrixFixedSpans_of_descent (Λ := Λ) M e T hF
  obtain ⟨B, hB⟩ := triangular_matrix_conjugates_to_identity T c h ht hd
  exact isConstant_of_coordinates I (e.trans B) fun x => (congrArg B (hF x)).trans (hB (e x))

/-- Constant real Novikov descent over an algebraically closed field is an equivalence. -/
theorem vectToNovikovDescent_isEquivalence_algClosed (K : Type u) [Field K] [IsAlgClosed K] :
    (vectToNovikovDescent.{0, u, u} Γ K).IsEquivalence := by
  let : Fact ((2 : ℝ) > 1) := ⟨by norm_num⟩
  exact vectToNovikovDescent_isEquivalence_of_isConstant_descentToIsocrystal (Λ := 2)
    isConstant_descentToIsocrystal_obj_of_isAlgClosed

/-- The bundled equivalence over an algebraically closed field. -/
noncomputable def vectToNovikovDescentEquivalenceAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] :
    FiniteProjectiveModule.{u, u} K ≌ NovikovDescentDatum.{0, u, u} Γ K :=
  let := vectToNovikovDescent_isEquivalence_algClosed K
  (vectToNovikovDescent Γ K).asEquivalence

end Novikov.Descent
