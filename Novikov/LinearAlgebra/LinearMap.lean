module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Composition and scalar extension of linear maps

The laws of pre- and postcomposition and the naturality of `LinearMap.tensorProduct`
require no finiteness or projectivity assumptions. For the equivalence with finite
projective source, see `BaseChange.Hom`.
-/

public section

namespace Novikov.LinearAlgebra

/-- A commutative square whose horizontal maps are linear equivalences remains
commutative after replacing those maps by their inverses. -/
lemma linearMap_comp_symm_of_comp {R : Type*} [CommSemiring R]
    {M₁ M₂ N₁ N₂ : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    {Φ : M₂ →ₗ[R] N₂} {Ψ : M₁ →ₗ[R] N₁}
    {B : M₁ ≃ₗ[R] M₂} {C : N₁ ≃ₗ[R] N₂}
    (h : Φ ∘ₗ B.toLinearMap = C.toLinearMap ∘ₗ Ψ) :
    Ψ ∘ₗ B.symm.toLinearMap = C.symm.toLinearMap ∘ₗ Φ := by
  rw [B.comp_toLinearMap_symm_eq, LinearMap.comp_assoc, eq_comm,
    C.toLinearMap_symm_comp_eq]
  exact h

variable {R : Type*} [CommSemiring R]
variable {M M₂ M₃ N P Q : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

@[simp]
lemma lcomp_id (M N : Type*) [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  rfl

@[simp]
lemma llcomp_id (M N : Type*) [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    LinearMap.llcomp R M N N (LinearMap.id : N →ₗ[R] N) =
      (LinearMap.id : (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N)) :=
  rfl

/-- Precomposition reverses the order of composition. -/
lemma lcomp_comp (f : M →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) :
    LinearMap.lcomp R N (g.comp f) =
      (LinearMap.lcomp R N f).comp (LinearMap.lcomp R N g) :=
  rfl

/-- Postcomposition preserves the order of composition. -/
lemma llcomp_comp (f : N →ₗ[R] P) (g : P →ₗ[R] Q) :
    LinearMap.llcomp R M N Q (g.comp f) =
      ((LinearMap.llcomp R M P Q g).comp (LinearMap.llcomp R M N P f) :
        (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] Q)) :=
  rfl

/-- Precomposition and postcomposition on Hom spaces commute. -/
lemma llcomp_comp_lcomp_comm (f : N →ₗ[R] P) (g : M₃ →ₗ[R] M₂) :
    (LinearMap.llcomp R M₃ N P f).comp (LinearMap.lcomp R N g) =
      (LinearMap.lcomp R P g).comp (LinearMap.llcomp R M₂ N P f) :=
  rfl

end Novikov.LinearAlgebra

open TensorProduct

namespace LinearMap

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

@[simp]
lemma tensorProduct_tmul (s : S) (f : M →ₗ[R] N) :
    tensorProduct R S M N (s ⊗ₜ[R] f) = s • f.baseChange S :=
  rfl

/-- Scalar extension of Hom commutes with precomposition. -/
lemma tensorProduct_lcomp {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : M' →ₗ[R] M) (x : S ⊗[R] (M →ₗ[R] N)) :
    tensorProduct R S M' N ((lcomp R N f).baseChange S x) =
      tensorProduct R S M N x ∘ₗ f.baseChange S := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_comp]
  | tmul s g => rw [baseChange_tmul, lcomp_apply', tensorProduct_tmul, tensorProduct_tmul,
      baseChange_comp, smul_comp]

/-- Scalar extension of Hom commutes with postcomposition. -/
lemma tensorProduct_llcomp {N' : Type*} [AddCommMonoid N'] [Module R N']
    (g : N →ₗ[R] N') (x : S ⊗[R] (M →ₗ[R] N)) :
    tensorProduct R S M N' ((llcomp R M N N' g).baseChange S x) =
      g.baseChange S ∘ₗ tensorProduct R S M N x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, comp_add]
  | tmul s f => rw [baseChange_tmul, llcomp_apply', tensorProduct_tmul, tensorProduct_tmul,
      baseChange_comp, comp_smul]

/-- Base changing evaluation into the double dual interchanges the two tensor arguments. -/
lemma tensorProduct_baseChange_eval (R S M : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] :
    tensorProduct R S (Module.Dual R M) R ∘ₗ (Module.Dual.eval R M).baseChange S =
      (tensorProduct R S M R).flip := by
  refine AlgebraTensorModule.ext fun s m => AlgebraTensorModule.ext fun t f => ?_
  change (s * t) ⊗ₜ[R] f m = (t * s) ⊗ₜ[R] f m
  rw [mul_comm]

end LinearMap
