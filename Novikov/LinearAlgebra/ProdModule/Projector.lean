module

public import Novikov.LinearAlgebra.ProdModule.Coordinates
public import Novikov.LinearAlgebra.SplitEmbedding -- shake: keep (coordinates and retraction)
public import Mathlib.LinearAlgebra.TensorProduct.Pi -- shake: keep (piScalarRight)
public import Mathlib.LinearAlgebra.TensorProduct.Tower -- shake: keep (baseChange)
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coordinate projectors for uniformly bounded products

This file defines finite-free coordinate projectors and their matrix coefficients
for split embeddings, and specializes them to uniformly bounded product modules
and their individual fibers.
-/

@[expose] public section

open LinearMap TensorProduct
open scoped BigOperators

namespace Novikov.LinearAlgebra

namespace SplitEmbedding

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {N : ℕ}
variable (into : M →ₗ[A] (Fin N → A)) (down : (Fin N → A) →ₗ[A] M)
variable (S : Type*) [CommRing S] [Algebra A S]

/-- Retract a coordinate vector onto the base-changed module and take its coordinates. -/
noncomputable def projectorCoord : (Fin N → S) →ₗ[S] (Fin N → S) :=
  (baseChangeCoord into S).comp (baseChangeFromCoord down S)

/-- The coordinate projector fixes the image of the base-changed embedding. -/
lemma projectorCoord_baseChangeCoord (h : down.comp into = LinearMap.id) (y : S ⊗[A] M) :
    projectorCoord into down S (baseChangeCoord into S y) = baseChangeCoord into S y :=
  congrArg (baseChangeCoord into S) (baseChangeFromCoord_leftInverse into down S h y)

/-- The row `d`, column `c` coefficient of the projector before base change. -/
def projectorMatrix (d c : Fin N) : A :=
  into (down (Pi.single c 1)) d

/-- The projector sends a coordinate basis vector to the corresponding matrix column. -/
lemma projectorCoord_single (d c : Fin N) :
    projectorCoord into down S (Pi.single c (1 : S)) d =
      algebraMap A S (projectorMatrix into down d c) := by
  simp [projectorCoord, baseChangeFromCoord, projectorMatrix, Algebra.smul_def]

/-- The coordinate projector acts by its matrix with entries extended to `S`. -/
lemma projectorCoord_apply (v : Fin N → S) (d : Fin N) :
    projectorCoord into down S v d =
      ∑ c : Fin N, algebraMap A S (projectorMatrix into down d c) * v c := by
  rw [← LinearMap.toMatrix'_mulVec]
  simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, projectorCoord_single]

end SplitEmbedding

namespace FiniteProjectiveModule

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : ∀ i, FiniteProjectiveModule (K i))
variable (N : ℕ) (hN : ∀ i, Module.finrank (K i) (P i).M ≤ N)

/-- The coordinate projector onto the finite-free coordinate image of
`piOfUniformFinrank`, after base change to an algebra `S`. -/
noncomputable def piUniformProjectorCoord
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S] :
    (Fin N → S) →ₗ[S] (Fin N → S) :=
  SplitEmbedding.projectorCoord (piUniformIntoFree K P N hN) (piUniformFromFree K P N hN) S

/-- Coordinate vectors of actual base-changed `piOfUniformFinrank` elements are
fixed by the coordinate projector. -/
lemma piUniformProjectorCoord_baseChangeCoord
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (y : S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M) :
    piUniformProjectorCoord K P N hN S
      (piUniformBaseChangeCoord K P N hN S y) =
    piUniformBaseChangeCoord K P N hN S y :=
  SplitEmbedding.projectorCoord_baseChangeCoord (piUniformIntoFree K P N hN)
    (piUniformFromFree K P N hN) S (piUniformFromFree_comp_piUniformIntoFree K P N hN) y

/-- Matrix coefficients of the coordinate projector onto the finite-free image of
`piOfUniformFinrank`. -/
noncomputable def piUniformProjectorMatrix (d c : Fin N) : (∀ i, K i) :=
  SplitEmbedding.projectorMatrix (piUniformIntoFree K P N hN) (piUniformFromFree K P N hN) d c

/-- The coordinate projector sends a coordinate basis vector to the corresponding
column of its matrix. -/
lemma piUniformProjectorCoord_single
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (d c : Fin N) :
    piUniformProjectorCoord K P N hN S (Pi.single c (1 : S)) d =
      algebraMap (∀ i, K i) S (piUniformProjectorMatrix K P N hN d c) :=
  SplitEmbedding.projectorCoord_single (piUniformIntoFree K P N hN) (piUniformFromFree K P N hN)
    S d c

/-- Finite matrix formula for the coordinate projector after any base change. -/
lemma piUniformProjectorCoord_apply
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (v : Fin N → S) (d : Fin N) :
    piUniformProjectorCoord K P N hN S v d =
      ∑ c : Fin N,
        algebraMap (∀ i, K i) S (piUniformProjectorMatrix K P N hN d c) * v c :=
  SplitEmbedding.projectorCoord_apply (piUniformIntoFree K P N hN) (piUniformFromFree K P N hN)
    S v d

/-- The coordinate projector onto the finite-free coordinate image of one fiber,
after base change to an algebra `S`. -/
noncomputable def fiberBaseChangeProjectorCoord
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    (Fin N → S) →ₗ[S] (Fin N → S) :=
  SplitEmbedding.projectorCoord (fiberCoordIntoFree K P N hN i) (fiberCoordFromFree K P N hN i) S

/-- Coordinate vectors of actual base-changed fiber elements are fixed by the
fiber coordinate projector. -/
lemma fiberBaseChangeProjectorCoord_baseChangeCoord
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (y : S ⊗[K i] (P i).M) :
    fiberBaseChangeProjectorCoord K P N hN i S
      (fiberBaseChangeCoord K P N hN i S y) =
    fiberBaseChangeCoord K P N hN i S y :=
  SplitEmbedding.projectorCoord_baseChangeCoord (fiberCoordIntoFree K P N hN i)
    (fiberCoordFromFree K P N hN i) S (fiberCoordFromFree_comp_fiberCoordIntoFree K P N hN i) y

/-- Matrix coefficients of the coordinate projector on one fiber. -/
noncomputable def fiberProjectorMatrix (i : I) (d c : Fin N) : K i :=
  SplitEmbedding.projectorMatrix (fiberCoordIntoFree K P N hN i) (fiberCoordFromFree K P N hN i) d c

/-- The product projector matrix evaluates to the fiber projector matrix. -/
@[simp]
lemma piUniformProjectorMatrix_apply (d c : Fin N) (i : I) :
    piUniformProjectorMatrix K P N hN d c i = fiberProjectorMatrix K P N hN i d c := by
  change ((piUniformIntoFree K P N hN)
      ((piUniformFromFree K P N hN) (Pi.single c 1)) d) i = _
  rw [piUniformIntoFree_apply]
  have hsingle : (fun j : Fin N => ((Pi.single c (1 : ∀ i, K i) :
        Fin N → (∀ i, K i)) j) i) = Pi.single c (1 : K i) := by
    ext j
    by_cases h : j = c
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [piUniformFromFree_apply, hsingle]
  rfl

/-- The fiber coordinate projector sends a coordinate basis vector to the
corresponding column of its matrix. -/
lemma fiberBaseChangeProjectorCoord_single
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (d c : Fin N) :
    fiberBaseChangeProjectorCoord K P N hN i S (Pi.single c (1 : S)) d =
      algebraMap (K i) S (fiberProjectorMatrix K P N hN i d c) :=
  SplitEmbedding.projectorCoord_single (fiberCoordIntoFree K P N hN i)
    (fiberCoordFromFree K P N hN i) S d c

/-- Finite matrix formula for the coordinate projector on one fiber. -/
lemma fiberBaseChangeProjectorCoord_apply
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (v : Fin N → S) (d : Fin N) :
    fiberBaseChangeProjectorCoord K P N hN i S v d =
      ∑ c : Fin N,
        algebraMap (K i) S (fiberProjectorMatrix K P N hN i d c) * v c :=
  SplitEmbedding.projectorCoord_apply (fiberCoordIntoFree K P N hN i)
    (fiberCoordFromFree K P N hN i) S v d

end FiniteProjectiveModule

end Novikov.LinearAlgebra
