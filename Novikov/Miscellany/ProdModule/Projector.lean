import Novikov.Miscellany.ProdModule.Coordinates

/-!
# Coordinate projectors for uniformly bounded products

This file defines finite-free coordinate projectors and projector matrices for
uniformly bounded product modules and their individual fibers.
-/

open LinearMap TensorProduct CategoryTheory
open scoped BigOperators

namespace Novikov.Miscellany

namespace FiniteProjectiveModule

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : ∀ i, FiniteProjectiveModule (K i))
variable (N : ℕ) (hN : ∀ i, Module.finrank (K i) (P i).M ≤ N)

/-- The coordinate projector onto the finite-free coordinate image of
`piOfUniformFinrank`, after base change to an algebra `S`. -/
noncomputable def piUniformProjectorCoord
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S] :
    (Fin N → S) →ₗ[S] (Fin N → S) :=
  (piUniformBaseChangeCoord K P N hN S).comp
    ((LinearMap.baseChange S (piUniformFromFree K P N hN)).comp
      (TensorProduct.piScalarRight (∀ i, K i) S S (Fin N)).symm.toLinearMap)

/-- A finite-free vector is recovered by applying the explicit split retraction
and taking coordinates iff it is fixed by the coordinate projector. -/
lemma piUniformBaseChangeCoord_fromFree_eq_iff_projector
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (v : Fin N → S) :
    piUniformBaseChangeCoord K P N hN S
      ((LinearMap.baseChange S (piUniformFromFree K P N hN))
        ((TensorProduct.piScalarRight (∀ i, K i) S S (Fin N)).symm v)) = v ↔
      piUniformProjectorCoord K P N hN S v = v := by
  rfl

/-- Coordinate vectors of actual base-changed `piOfUniformFinrank` elements are
fixed by the coordinate projector. -/
lemma piUniformProjectorCoord_baseChangeCoord
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (y : S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M) :
    piUniformProjectorCoord K P N hN S
      (piUniformBaseChangeCoord K P N hN S y) =
    piUniformBaseChangeCoord K P N hN S y := by
  classical
  let A := ∀ i, K i
  let into := piUniformIntoFree K P N hN
  let down := piUniformFromFree K P N hN
  let e := TensorProduct.piScalarRight A S S (Fin N)
  change e ((LinearMap.baseChange S into)
      ((LinearMap.baseChange S down) (e.symm (e ((LinearMap.baseChange S into) y))))) =
    e ((LinearMap.baseChange S into) y)
  rw [LinearEquiv.symm_apply_apply]
  have hsplit : (LinearMap.baseChange S down).comp (LinearMap.baseChange S into) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, piUniformFromFree_comp_piUniformIntoFree,
      LinearMap.baseChange_id]
  change e ((LinearMap.baseChange S into)
      (((LinearMap.baseChange S down).comp (LinearMap.baseChange S into)) y)) = _
  rw [hsplit]
  rfl

/-- Matrix coefficients of the coordinate projector onto the finite-free image of
`piOfUniformFinrank`. -/
noncomputable def piUniformProjectorMatrix (d c : Fin N) : (∀ i, K i) :=
  piUniformIntoFree K P N hN (piUniformFromFree K P N hN (Pi.single c 1)) d

/-- The coordinate projector sends a coordinate basis vector to the corresponding
column of its matrix. -/
lemma piUniformProjectorCoord_single
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (d c : Fin N) :
    piUniformProjectorCoord K P N hN S (Pi.single c (1 : S)) d =
      algebraMap (∀ i, K i) S (piUniformProjectorMatrix K P N hN d c) := by
  classical
  simp [piUniformProjectorCoord, piUniformBaseChangeCoord,
    piUniformBaseChangeIntoFree, piUniformProjectorMatrix, Algebra.smul_def]

private lemma fin_sum_single_eq {S : Type*} [AddCommMonoid S]
    (v : Fin N → S) :
    (∑ c : Fin N, Pi.single c (v c)) = v := by
  ext d
  simp

/-- Finite matrix formula for the coordinate projector after any base change. -/
lemma piUniformProjectorCoord_apply
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (v : Fin N → S) (d : Fin N) :
    piUniformProjectorCoord K P N hN S v d =
      ∑ c : Fin N,
        algebraMap (∀ i, K i) S (piUniformProjectorMatrix K P N hN d c) * v c := by
  classical
  calc
    piUniformProjectorCoord K P N hN S v d =
        piUniformProjectorCoord K P N hN S (∑ c : Fin N, Pi.single c (v c)) d := by
          rw [fin_sum_single_eq]
    _ = (∑ c : Fin N, piUniformProjectorCoord K P N hN S (Pi.single c (v c)) :
          Fin N → S) d := by
          rw [map_sum]
    _ = ∑ c : Fin N, piUniformProjectorCoord K P N hN S (Pi.single c (v c)) d := by
          simp
    _ = ∑ c : Fin N,
          algebraMap (∀ i, K i) S (piUniformProjectorMatrix K P N hN d c) * v c := by
          apply Finset.sum_congr rfl
          intro c _
          have hsingle := piUniformProjectorCoord_single K P N hN S d c
          have hsmul : Pi.single c (v c) = v c • Pi.single c (1 : S) := by
            ext e
            by_cases h : e = c
            · subst e
              simp
            · rw [Pi.single_eq_of_ne h]
              simp [Pi.single_eq_of_ne h]
          rw [hsmul, map_smul]
          change (v c * (piUniformProjectorCoord K P N hN S (Pi.single c (1 : S)) d)) = _
          rw [hsingle]
          ring

/-- The coordinate projector onto the finite-free coordinate image of one fiber,
after base change to an algebra `S`. -/
noncomputable def fiberBaseChangeProjectorCoord
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    (Fin N → S) →ₗ[S] (Fin N → S) :=
  (fiberBaseChangeCoord K P N i S).comp
    ((LinearMap.baseChange S (fiberCoordFromFree K P N hN i)).comp
      (TensorProduct.piScalarRight (K i) S S (Fin N)).symm.toLinearMap)

/-- Coordinate vectors of actual base-changed fiber elements are fixed by the
fiber coordinate projector. -/
lemma fiberBaseChangeProjectorCoord_baseChangeCoord
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (y : S ⊗[K i] (P i).M) :
    fiberBaseChangeProjectorCoord K P N hN i S
      (fiberBaseChangeCoord K P N i S y) =
    fiberBaseChangeCoord K P N i S y := by
  let into := fiberCoordIntoFree K P N i
  let down := fiberCoordFromFree K P N hN i
  let e := TensorProduct.piScalarRight (K i) S S (Fin N)
  change e ((LinearMap.baseChange S into)
      ((LinearMap.baseChange S down) (e.symm (e ((LinearMap.baseChange S into) y))))) =
    e ((LinearMap.baseChange S into) y)
  rw [LinearEquiv.symm_apply_apply]
  have hsplit : (LinearMap.baseChange S down).comp (LinearMap.baseChange S into) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, fiberCoordFromFree_comp_fiberCoordIntoFree,
      LinearMap.baseChange_id]
  change e ((LinearMap.baseChange S into)
      (((LinearMap.baseChange S down).comp (LinearMap.baseChange S into)) y)) = _
  rw [hsplit]
  rfl

/-- Matrix coefficients of the coordinate projector on one fiber. -/
noncomputable def fiberProjectorMatrix (i : I) (d c : Fin N) : K i :=
  fiberCoordIntoFree K P N i (fiberCoordFromFree K P N hN i (Pi.single c 1)) d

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
  change (fiberCoordIntoFree K P N i)
      ((fiberCoordFromFree K P N hN i)
        (fun j : Fin N => ((Pi.single c (1 : ∀ i, K i) : Fin N → (∀ i, K i)) j) i)) d =
    (fiberCoordIntoFree K P N i)
      ((fiberCoordFromFree K P N hN i) (Pi.single c (1 : K i))) d
  rw [hsingle]

/-- The fiber coordinate projector sends a coordinate basis vector to the
corresponding column of its matrix. -/
lemma fiberBaseChangeProjectorCoord_single
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (d c : Fin N) :
    fiberBaseChangeProjectorCoord K P N hN i S (Pi.single c (1 : S)) d =
      algebraMap (K i) S (fiberProjectorMatrix K P N hN i d c) := by
  classical
  simp [fiberBaseChangeProjectorCoord, fiberBaseChangeCoord,
    fiberProjectorMatrix, Algebra.smul_def]

/-- Finite matrix formula for the coordinate projector on one fiber. -/
lemma fiberBaseChangeProjectorCoord_apply
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (v : Fin N → S) (d : Fin N) :
    fiberBaseChangeProjectorCoord K P N hN i S v d =
      ∑ c : Fin N,
        algebraMap (K i) S (fiberProjectorMatrix K P N hN i d c) * v c := by
  classical
  calc
    fiberBaseChangeProjectorCoord K P N hN i S v d =
        fiberBaseChangeProjectorCoord K P N hN i S (∑ c : Fin N, Pi.single c (v c)) d := by
          rw [fin_sum_single_eq]
    _ = (∑ c : Fin N, fiberBaseChangeProjectorCoord K P N hN i S (Pi.single c (v c)) :
          Fin N → S) d := by
          rw [map_sum]
    _ = ∑ c : Fin N, fiberBaseChangeProjectorCoord K P N hN i S (Pi.single c (v c)) d := by
          simp
    _ = ∑ c : Fin N,
          algebraMap (K i) S (fiberProjectorMatrix K P N hN i d c) * v c := by
          apply Finset.sum_congr rfl
          intro c _
          have hsingle := fiberBaseChangeProjectorCoord_single K P N hN i S d c
          have hsmul : Pi.single c (v c) = v c • Pi.single c (1 : S) := by
            ext e
            by_cases h : e = c
            · subst e
              simp
            · rw [Pi.single_eq_of_ne h]
              simp [Pi.single_eq_of_ne h]
          rw [hsmul, map_smul]
          change (v c * (fiberBaseChangeProjectorCoord K P N hN i S (Pi.single c (1 : S)) d)) = _
          rw [hsingle]
          ring

end FiniteProjectiveModule

end Novikov.Miscellany
