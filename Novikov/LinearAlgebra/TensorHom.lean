module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Scalar extension of maps out of a finite projective module

The target need not be finite, projective or flat. After restriction along `m ↦ 1 ⊗ m`,
the comparison is the tensor–Hom equivalence for a finite projective source.
-/

public section

open TensorProduct

namespace LinearMap

/-- Scalar extension commutes with `Hom(M, -)` when `M` is finite projective. -/
theorem tensorProduct_bijective_of_finite_projective (R S M N : Type*)
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (tensorProduct R S M N) := by
  let e := liftBaseChangeEquiv (R := R) (M := M) (N := S ⊗[R] N) S
  let f := (e.symm.toLinearMap ∘ₗ tensorProduct R S M N).restrictScalars R
  have hf : f = (lTensorHomEquivHomLTensor R M S N).toLinearMap := by
    apply TensorProduct.ext'
    intro s g
    ext m
    simp [f, e, tensorProduct, smul_tmul']
  rw [← e.symm.comp_bijective]
  change Function.Bijective f
  rw [hf]
  exact (lTensorHomEquivHomLTensor R M S N).bijective

end LinearMap
