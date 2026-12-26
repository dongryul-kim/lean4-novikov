module

public import Novikov.LinearAlgebra.LinearMap
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Scalar extension of Hom modules and duals

For a finite projective source and arbitrary target, `homBaseChangeEquiv` bundles
`LinearMap.tensorProduct` as an equivalence. Its specialization `dualBaseChangeEquiv`
exhibits `Module.Dual.baseChange` as a scalar extension without requiring a basis.
Neither comparison requires the category of finite projective modules.
-/

@[expose] public section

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
    rw [lTensorHomEquivHomLTensor_toLinearMap]
    refine TensorProduct.ext' fun s g => LinearMap.ext fun m => ?_
    change (s * 1) ⊗ₜ[R] g m = s ⊗ₜ[R] g m
    rw [mul_one]
  rw [← e.symm.comp_bijective]
  change Function.Bijective f
  rw [hf]
  exact (lTensorHomEquivHomLTensor R M S N).bijective

end LinearMap

namespace Novikov.LinearAlgebra

variable {R : Type*} [CommSemiring R]

section HomBaseChange

variable {M N : Type*} [AddCommMonoid M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommMonoid N] [Module R N]
  (S : Type*) [CommSemiring S] [Algebra R S]

/-- Hom out of a finite projective module commutes with base change. -/
noncomputable def homBaseChangeEquiv :
    S ⊗[R] (M →ₗ[R] N) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  LinearEquiv.ofBijective (LinearMap.tensorProduct R S M N)
    (LinearMap.tensorProduct_bijective_of_finite_projective R S M N)

lemma homBaseChangeEquiv_toLinearMap :
    (homBaseChangeEquiv S).toLinearMap = LinearMap.tensorProduct R S M N :=
  rfl

@[simp]
lemma homBaseChangeEquiv_tmul (s : S) (f : M →ₗ[R] N) :
    homBaseChangeEquiv S (s ⊗ₜ[R] f) = s • f.baseChange S :=
  LinearMap.tensorProduct_tmul s f

/-- The Hom comparison preserves the evaluation pairing with the dual. -/
lemma homBaseChangeEquiv_baseChange_eval_apply (x : S ⊗[R] M) (y : S ⊗[R] Module.Dual R M) :
    homBaseChangeEquiv S ((Module.Dual.eval R M).baseChange S x) y =
      homBaseChangeEquiv S y x :=
  LinearMap.congr_fun₂ (LinearMap.tensorProduct_baseChange_eval R S M) x y

variable {S}

/-- Evaluation of a base-changed map on a pure tensor. -/
lemma homBaseChangeEquiv_apply_tmul (s : S) (f : M →ₗ[R] N) (s' : S) (m : M) :
    homBaseChangeEquiv S (s ⊗ₜ[R] f) (s' ⊗ₜ[R] m) = s • (s' ⊗ₜ[R] f m) :=
  rfl

/-- Compatibility of `homBaseChangeEquiv` with precomposition. -/
lemma homBaseChangeEquiv_lcomp {M' : Type*} [AddCommMonoid M'] [Module R M']
    [Module.Finite R M'] [Module.Projective R M']
    (f : M' →ₗ[R] M) (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.lcomp R N f).baseChange S x) =
      homBaseChangeEquiv S x ∘ₗ f.baseChange S :=
  LinearMap.tensorProduct_lcomp f x

/-- Compatibility of `homBaseChangeEquiv` with postcomposition. -/
lemma homBaseChangeEquiv_llcomp {N' : Type*} [AddCommMonoid N'] [Module R N']
    (g : N →ₗ[R] N') (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.llcomp R M N N' g).baseChange S x) =
      g.baseChange S ∘ₗ homBaseChangeEquiv S x :=
  LinearMap.tensorProduct_llcomp g x

/-- The Hom comparison intertwines simultaneous precomposition and postcomposition. -/
lemma homBaseChangeEquiv_internalHomMap {M' N' : Type*}
    [AddCommMonoid M'] [Module R M'] [Module.Finite R M'] [Module.Projective R M']
    [AddCommMonoid N'] [Module R N'] (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S
        (((LinearMap.llcomp R M' N N' g).comp (LinearMap.lcomp R N f)).baseChange S x) =
      (g.baseChange S).comp ((homBaseChangeEquiv S x).comp (f.baseChange S)) := by
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, homBaseChangeEquiv_llcomp,
    homBaseChangeEquiv_lcomp]

end HomBaseChange

section DualBaseChange

variable {M : Type*} [AddCommMonoid M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] (S : Type*) [CommSemiring S] [Algebra R S]

/-- The dual of a finite projective module commutes with arbitrary scalar extension. -/
noncomputable def dualBaseChangeEquiv :
    S ⊗[R] Module.Dual R M ≃ₗ[S] Module.Dual S (S ⊗[R] M) :=
  (homBaseChangeEquiv S).trans (AlgebraTensorModule.rid R S S).congrRight

lemma dualBaseChangeEquiv_apply (z : S ⊗[R] Module.Dual R M) (x : S ⊗[R] M) :
    dualBaseChangeEquiv S z x = AlgebraTensorModule.rid R S S (homBaseChangeEquiv S z x) :=
  rfl

@[simp]
lemma dualBaseChangeEquiv_tmul (s : S) (f : Module.Dual R M) :
    dualBaseChangeEquiv S (s ⊗ₜ[R] f) = s • Module.Dual.baseChange S f := by
  apply LinearMap.ext
  intro x
  exact map_smul (AlgebraTensorModule.rid R S S) s (LinearMap.baseChange S f x)

/-- The canonical map on duals is a base change even when the source is not free. -/
theorem isBaseChange_dual_baseChange :
    IsBaseChange S (Module.Dual.baseChange (R := R) (V := M) S) :=
  IsBaseChange.of_equiv (dualBaseChangeEquiv S) fun f =>
    (dualBaseChangeEquiv_tmul S 1 f).trans (one_smul _ _)

/-- Evaluation of a base-changed functional on a pure tensor. -/
lemma dualBaseChangeEquiv_tmul_apply (s t : S) (f : Module.Dual R M) (m : M) :
    dualBaseChangeEquiv S (s ⊗ₜ[R] f) (t ⊗ₜ[R] m) = algebraMap R S (f m) * (s * t) :=
  Algebra.smul_def (f m) (s * t)

/-- The comparison is natural in the dualized module. -/
lemma dualBaseChangeEquiv_dualMap {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N) (z : S ⊗[R] Module.Dual R N) :
    dualBaseChangeEquiv S (f.dualMap.baseChange S z) =
      (f.baseChange S).dualMap (dualBaseChangeEquiv S z) := by
  apply LinearMap.ext
  intro x
  exact congrArg (AlgebraTensorModule.rid R S S)
    (LinearMap.congr_fun (homBaseChangeEquiv_lcomp f z) x)

end DualBaseChange

open TensorProduct.AlgebraTensorModule in
/-- For a commutative square `C → R → S` and `C → D → S`, the canonical comparison
conjugates the base change of `r • u.baseChange R` to the base change of `u` through `D`
scaled by the image of `r` in `S`. -/
lemma algebraMap_smul_baseChange_baseChange_eq_conjRingEquiv
    {C D S M : Type*} [CommSemiring C] [CommSemiring D] [CommSemiring S]
    [Algebra C D] [Algebra C R] [Algebra C S] [Algebra R S] [Algebra D S]
    [IsScalarTower C D S] [IsScalarTower C R S] [AddCommMonoid M] [Module C M]
    (u : Module.End C M) (r : R) :
    algebraMap R S r • LinearMap.baseChange S (LinearMap.baseChange D u) =
      ((cancelBaseChange C R S S M).trans (cancelBaseChange C D S S M).symm).conjRingEquiv
        (LinearMap.baseChange S (r • LinearMap.baseChange R u)) := by
  let e := cancelBaseChange C R S S M
  let e' := cancelBaseChange C D S S M
  change _ = (e.trans e'.symm).conj _
  rw [LinearMap.baseChange_smul, ← IsScalarTower.algebraMap_smul S r, map_smul,
    LinearMap.baseChange_baseChange, LinearMap.baseChange_baseChange]
  change _ = algebraMap R S r • (e.trans e'.symm).conj (e.symm.conj (LinearMap.baseChange S u))
  rw [← LinearEquiv.conj_trans, LinearEquiv.trans_apply, LinearEquiv.conj_conj_symm]
  rfl

end Novikov.LinearAlgebra
