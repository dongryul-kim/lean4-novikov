module

public import Novikov.LinearAlgebra.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensor products and products of modules

Evaluation at a factor commutes with scalar extension from a product ring.
Tensoring with a finite projective module commutes with arbitrary products by duality.
-/

@[expose] public section

open LinearMap TensorProduct

namespace Novikov.LinearAlgebra

section EvalTensorPi

variable {I : Type*} (K : I → Type*) [∀ i, CommRing (K i)]
variable (P : I → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module (K i) (P i)]

/-- Base change along evaluation at `i` only sees the `i`-th factor of a product module.
Use `evalTensorPiEquiv_tmul` to compute the forward map `s ⊗ p ↦ s ⊗ p i`: the universal
property of scalar extension initially gives `s • (1 ⊗ p i)`. -/
noncomputable def evalTensorPiEquiv (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    letI : Algebra (∀ i, K i) S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
    S ⊗[(∀ i, K i)] (∀ i, P i) ≃ₗ[S] S ⊗[K i] P i := by
  classical
  let A := ∀ i, K i
  let f := (algebraMap (K i) S).comp (Pi.evalRingHom K i)
  letI : Algebra A S := f.toAlgebra
  let forward : S ⊗[A] (∀ i, P i) →ₗ[S] S ⊗[K i] P i := baseChangeHomEquiv f
    { toFun := fun p => (1 : S) ⊗ₜ[K i] p i
      map_add' := fun p q => by rw [Pi.add_apply, tmul_add]
      map_smul' := fun a p => by
        rw [Pi.smul_apply', tmul_smul, smul_tmul', smul_tmul', Algebra.smul_def]
        rfl }
  let backward : S ⊗[K i] P i →ₗ[S] S ⊗[A] (∀ i, P i) := LinearMap.liftBaseChange S
    { toFun := fun p => (1 : S) ⊗ₜ[A] (Pi.single i p : ∀ i, P i)
      map_add' := fun p q => by rw [Pi.single_add, tmul_add]
      map_smul' := fun a p => by
        have h : (Pi.single i (a • p) : ∀ i, P i) = (Pi.single i a : A) • Pi.single i p := by
          ext j
          by_cases hj : j = i
          · subst j; simp
          · simp [Pi.single_eq_of_ne hj]
        rw [h, tmul_smul, smul_tmul', smul_tmul', Algebra.smul_def, Algebra.smul_def]
        change (algebraMap (K i) S ((Pi.single i a) i) * 1) ⊗ₜ[A] (Pi.single i p : ∀ i, P i) = _
        rw [Pi.single_eq_same, RingHom.id_apply] }
  refine LinearEquiv.ofLinearMap forward backward ?_ ?_
  · apply TensorProduct.AlgebraTensorModule.ext
    intro s p
    change forward (s • ((1 : S) ⊗ₜ[A] (Pi.single i p : ∀ i, P i))) = s ⊗ₜ[K i] p
    rw [← tmul_eq_smul_one_tmul]
    change s • ((1 : S) ⊗ₜ[K i] (Pi.single i p : ∀ i, P i) i) = _
    rw [Pi.single_eq_same, ← tmul_eq_smul_one_tmul]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro s p
    have h : (Pi.single i (p i) : ∀ i, P i) = (Pi.single i (1 : K i) : A) • p := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    have he : (Pi.single i (1 : K i) : A) • s = s := by
      change algebraMap (K i) S ((Pi.single i (1 : K i)) i) * s = s
      simp
    change backward (s • ((1 : S) ⊗ₜ[K i] p i)) = s ⊗ₜ[A] p
    rw [← tmul_eq_smul_one_tmul]
    change s • ((1 : S) ⊗ₜ[A] (Pi.single i (p i) : ∀ i, P i)) = _
    rw [← tmul_eq_smul_one_tmul, h, tmul_smul]
    exact congrArg (fun t : S => t ⊗ₜ[A] p) he

@[simp]
lemma evalTensorPiEquiv_tmul
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (s : S) (p : ∀ i, P i) :
    (letI : Algebra (∀ i, K i) S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
     evalTensorPiEquiv K P i S (s ⊗ₜ[(∀ i, K i)] p)) = s ⊗ₜ[K i] p i := by
  change s • ((1 : S) ⊗ₜ[K i] p i) = _
  exact (tmul_eq_smul_one_tmul s (p i)).symm

end EvalTensorPi

section TensorProductPiLeft

variable {R : Type*} [CommRing R]
variable {I : Type*} (S : I → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The natural map from tensoring with a product ring on the left to the product
of tensor products. It sends `s ⊗ m` to the family `i ↦ s i ⊗ m`. -/
noncomputable def tensorProductPiLeftHom :
    (∀ i, S i) ⊗[R] M →ₗ[∀ i, S i] ∀ i, S i ⊗[R] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s => LinearMap.pi fun i => TensorProduct.mk R (S i) M (s i)
      map_add' := fun s t => by ext m i; simp
      map_smul' := fun s t => by
        ext m i
        change (s i * t i) ⊗ₜ[R] m = s i • (t i ⊗ₜ[R] m)
        rw [TensorProduct.smul_tmul', smul_eq_mul] }

@[simp]
lemma tensorProductPiLeftHom_tmul (s : ∀ i, S i) (m : M) (i : I) :
    tensorProductPiLeftHom S M (s ⊗ₜ[R] m) i = s i ⊗ₜ[R] m := rfl

/-- Componentwise compatibility with a further scalar extension of the product ring. -/
lemma tensorProductPiLeftHom_cancelBaseChange_apply
    (T : I → Type*) [∀ i, CommRing (T i)] [∀ i, Algebra (S i) (T i)]
    [∀ i, Algebra R (T i)] [∀ i, IsScalarTower R (S i) (T i)]
    (x : (∀ i, S i) ⊗[R] M) (i : I) :
    let B₁ := ∀ i, S i
    let B₂ := ∀ i, T i
    (tensorProductPiLeftHom T M
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R B₁ B₂ B₂ M)
        ((1 : B₂) ⊗ₜ[B₁] x)) : ∀ i, T i ⊗[R] M) i =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R (S i) (T i) (T i) M)
        ((1 : T i) ⊗ₜ[S i] ((tensorProductPiLeftHom S M x : ∀ i, S i ⊗[R] M) i)) := by
  intro B₁ B₂
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, Pi.add_apply, hx, hy]
  | tmul s m =>
    rw [AlgebraTensorModule.cancelBaseChange_tmul, tensorProductPiLeftHom_tmul,
      tensorProductPiLeftHom_tmul, AlgebraTensorModule.cancelBaseChange_tmul]
    rfl

/-- Apply a base-changed map in each factor of a product of tensor products. -/
noncomputable def piBaseChangeMap {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    (∀ i, S i ⊗[R] M) →ₗ[∀ i, S i] ∀ i, S i ⊗[R] N where
  toFun x i := LinearMap.baseChange (S i) φ (x i)
  map_add' x y := funext fun i => map_add (φ.baseChange (S i)) (x i) (y i)
  map_smul' a x := funext fun i => map_smul (φ.baseChange (S i)) (a i) (x i)

/-- Naturality of `tensorProductPiLeftHom` with respect to a map in the tensor factor. -/
lemma piBaseChangeMap_comp_tensorProductPiLeftHom {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    (piBaseChangeMap S φ).comp (tensorProductPiLeftHom S M) =
      (tensorProductPiLeftHom S N).comp (LinearMap.baseChange (∀ i, S i) φ) :=
  TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl

variable [Module.Finite R M] [Module.Projective R M]

/-- Tensoring with `M` represents maps out of its dual. -/
private noncomputable def tensorEquivDualHom (T : Type*) [AddCommGroup T] [Module R T] :
    T ⊗[R] M ≃ₗ[R] (Module.Dual R M →ₗ[R] T) :=
  TensorProduct.comm R T M ≪≫ₗ (Module.evalEquiv R M).rTensor T ≪≫ₗ
    dualTensorHomEquiv R (Module.Dual R M) T

/-- After duality the comparison is just the universal property of the product. -/
lemma tensorProductPiLeftHom_bijective :
    Function.Bijective (tensorProductPiLeftHom (R := R) S M) := by
  let e := tensorEquivDualHom (R := R) M (∀ i, S i) ≪≫ₗ (LinearEquiv.linearMapPi R).symm
  let g := LinearEquiv.piCongrRight fun i => tensorEquivDualHom (R := R) M (S i)
  have h : g.toLinearMap ∘ₗ (tensorProductPiLeftHom S M).restrictScalars R = e.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  rw [← g.comp_bijective]
  exact (show g ∘ tensorProductPiLeftHom S M = e from congrArg DFunLike.coe h) ▸ e.bijective

/-- Tensoring a finite projective module commutes with arbitrary products on the left. -/
noncomputable def tensorProductPiLeftOfFiniteProjective :
    (∀ i, S i) ⊗[R] M ≃ₗ[∀ i, S i] ∀ i, S i ⊗[R] M :=
  LinearEquiv.ofBijective _ (tensorProductPiLeftHom_bijective S M)

@[simp]
lemma tensorProductPiLeftOfFiniteProjective_tmul (s : ∀ i, S i) (m : M) (i : I) :
    (tensorProductPiLeftOfFiniteProjective (R := R) S M (s ⊗ₜ[R] m)) i = s i ⊗ₜ[R] m := rfl

end TensorProductPiLeft

end Novikov.LinearAlgebra
