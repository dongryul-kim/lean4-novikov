module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Splitting a triangular semilinear action

Isolate the last coordinate of an upper triangular matrix. A solution of the extension
column equation gives a shear that splits the action. This calculation is used both over
the one-variable field and after pulling back to the two-variable ring.
-/

@[expose] public section

open Matrix

namespace Novikov.Descent

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Separate the last coordinate, putting it first in the product. -/
noncomputable def lastInitEquiv (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) where
  toEquiv := (Fin.snocEquiv (fun _ => R)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Separate the last coordinate `r` and subtract `r • Z` from the remaining coordinates. -/
noncomputable def blockCoordinates (Z : Fin n → R) :
    (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) :=
  (lastInitEquiv R n).trans ((LinearEquiv.refl R R).skewProd
    (LinearEquiv.refl R _) (LinearMap.toSpanSingleton R _ Z)).symm

lemma blockCoordinates_apply (Z : Fin n → R) (v : Fin (n + 1) → R) :
    blockCoordinates Z v = (v (Fin.last n), Fin.init v - v (Fin.last n) • Z) := rfl

variable (T : Matrix (Fin (n + 1)) (Fin (n + 1)) R)

/-- The upper-left block after removing the last row and column. -/
abbrev upperLeft := T.submatrix Fin.castSucc Fin.castSucc

/-- The extension column, omitting the last diagonal entry. -/
abbrev extensionColumn (i : Fin n) := T i.castSucc (Fin.last n)

lemma mulVec_last_of_isUpperTriangular (ht : T.IsUpperTriangular) (v : Fin (n + 1) → R) :
    (T *ᵥ v) (Fin.last n) = T (Fin.last n) (Fin.last n) * v (Fin.last n) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [show ∀ i : Fin n, T (Fin.last n) i.castSucc = 0 from fun i =>
    ht (Fin.castSucc_lt_last i)]

lemma init_mulVec (v : Fin (n + 1) → R) :
    Fin.init (T *ᵥ v) = upperLeft T *ᵥ Fin.init v + v (Fin.last n) • extensionColumn T := by
  funext i
  change (T *ᵥ v) i.castSucc = _
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [upperLeft, extensionColumn, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, submatrix_apply, Fin.init]
  rw [mul_comm (v (Fin.last n))]

/-- The shear given by `Z = A σ(Z) + C` conjugates `T σ` to the product of `σ` and `A σ`. -/
lemma blockCoordinates_mulVec (σ : R →+* R) (ht : T.IsUpperTriangular)
    (hd : T (Fin.last n) (Fin.last n) = 1) (Z : Fin n → R)
    (hZ : Z = upperLeft T *ᵥ (σ ∘ Z) + extensionColumn T) (v : Fin (n + 1) → R) :
    blockCoordinates Z (T *ᵥ (σ ∘ v)) =
      (σ (blockCoordinates Z v).1, upperLeft T *ᵥ (σ ∘ (blockCoordinates Z v).2)) := by
  rw [blockCoordinates_apply, blockCoordinates_apply, mulVec_last_of_isUpperTriangular T ht,
    hd, one_mul, init_mulVec]
  have hσ : σ ∘ (Fin.init v - v (Fin.last n) • Z) =
      Fin.init (σ ∘ v) - σ (v (Fin.last n)) • (σ ∘ Z) := by
    funext i
    simp [Fin.init]
  simp only [Function.comp_apply, hσ, mulVec_sub, mulVec_smul]
  congr 1
  conv_lhs => rhs; rw [hZ, smul_add]
  rw [add_sub_add_right_eq_sub]

end Novikov.Descent
