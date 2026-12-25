module

public import Novikov.LinearAlgebra.Projective
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor products and products of modules

This file constructs evaluation and product/tensor comparison equivalences,
first for finite free modules and then for finite projective modules.
-/

@[expose] public section

open LinearMap TensorProduct

namespace Novikov.LinearAlgebra

section EvalTensorPi

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : I → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module (K i) (P i)]

/-- Evaluating the product coefficient ring at one factor commutes with tensoring
with the product module.  The equivalence sends `s ⊗ p` to `s ⊗ p i` and its
inverse sends `s ⊗ pᵢ` to `s ⊗ Pi.single i pᵢ`. -/
noncomputable def evalTensorPiEquiv (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    letI : Algebra (∀ i, K i) S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
    S ⊗[(∀ i, K i)] (∀ i, P i) ≃ₗ[S] S ⊗[K i] P i := by
  classical
  let A := ∀ i, K i
  letI : Algebra A S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
  let forward : S ⊗[A] (∀ i, P i) →ₗ[S] S ⊗[K i] P i :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s =>
          { toFun := fun p => s ⊗ₜ[K i] p i
            map_add' := by intro p q; simp [TensorProduct.tmul_add]
            map_smul' := by
              intro a p
              change s ⊗ₜ[K i] (a i • p i) =
                (a • (s ⊗ₜ[K i] p i) : S ⊗[K i] P i)
              rw [TensorProduct.tmul_smul]
              rw [TensorProduct.smul_tmul']
              rw [TensorProduct.smul_tmul']
              have hs : (a i • s : S) = (a • s : S) := by
                simp only [Algebra.smul_def]
                rfl
              rw [hs] }
        map_add' := by
          intro s t
          apply LinearMap.ext
          intro p
          simp [TensorProduct.add_tmul]
        map_smul' := by
          intro s t
          apply LinearMap.ext
          intro p
          rw [LinearMap.smul_apply]
          change (s * t) ⊗ₜ[K i] p i = s • (t ⊗ₜ[K i] p i)
          rw [TensorProduct.smul_tmul']
          rfl }
  let backward : S ⊗[K i] P i →ₗ[S] S ⊗[A] (∀ i, P i) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s =>
          { toFun := fun p => s ⊗ₜ[A] (Pi.single i p : ∀ i, P i)
            map_add' := by
              intro p q
              have hsingle : (Pi.single i (p + q) : ∀ i, P i) = Pi.single i p + Pi.single i q := by
                ext j
                by_cases h : j = i
                · subst j
                  simp
                · simp [Pi.single_eq_of_ne h]
              rw [hsingle, TensorProduct.tmul_add]
            map_smul' := by
              intro a p
              let e : A := Pi.single i a
              have hsingle : (Pi.single i (a • p) : ∀ i, P i) =
                  (Pi.single i a : A) • Pi.single i p := by
                ext j
                by_cases h : j = i
                · subst j
                  simp
                · simp [Pi.single_eq_of_ne h]
              change s ⊗ₜ[A] (Pi.single i (a • p) : ∀ i, P i) =
                (a • (s ⊗ₜ[A] (Pi.single i p : ∀ i, P i)) : S ⊗[A] (∀ i, P i))
              rw [hsingle]
              rw [TensorProduct.tmul_smul]
              rw [TensorProduct.smul_tmul']
              have hs : (e • s : S) = (a • s : S) := by
                simp only [Algebra.smul_def]
                dsimp [e]
                change (algebraMap (K i) S ((Pi.single i a) i)) * s =
                  (algebraMap (K i) S a) * s
                rw [Pi.single_eq_same]
              rw [hs]
              change (a • s) ⊗ₜ[A] (Pi.single i p : ∀ i, P i) =
                (a • s) ⊗ₜ[A] (Pi.single i p : ∀ i, P i)
              rfl }
        map_add' := by
          intro s t
          apply LinearMap.ext
          intro p
          simp [TensorProduct.add_tmul]
        map_smul' := by
          intro s t
          apply LinearMap.ext
          intro p
          rw [LinearMap.smul_apply]
          change (s * t) ⊗ₜ[A] (Pi.single i p : ∀ i, P i) =
            s • (t ⊗ₜ[A] (Pi.single i p : ∀ i, P i))
          rw [TensorProduct.smul_tmul']
          rfl }
  refine LinearEquiv.ofLinearMap forward backward ?_ ?_
  · apply TensorProduct.AlgebraTensorModule.ext
    intro s p
    change forward (backward (s ⊗ₜ[K i] p)) = s ⊗ₜ[K i] p
    dsimp [forward, backward]
    rw [Pi.single_eq_same]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro s p
    change backward (forward (s ⊗ₜ[A] p)) = s ⊗ₜ[A] p
    dsimp [forward, backward]
    let e : A := Pi.single i (1 : K i)
    have hp : (Pi.single i (p i) : ∀ i, P i) = e • p := by
      dsimp [e]
      ext j
      by_cases h : j = i
      · subst j
        rw [Pi.smul_apply']
        rw [Pi.single_eq_same]
        simp
      · rw [Pi.smul_apply']
        rw [Pi.single_eq_of_ne h]
        simp [Pi.single_eq_of_ne h]
    have he : (e • s : S) = s := by
      change (algebraMap A S e) * s = s
      dsimp [e]
      change (algebraMap (K i) S ((Pi.single i (1 : K i)) i)) * s = s
      rw [Pi.single_eq_same]
      simp
    calc
      s ⊗ₜ[A] (Pi.single i (p i) : ∀ i, P i) = s ⊗ₜ[A] (e • p) := by rw [hp]
      _ = (e • s) ⊗ₜ[A] p := by
        rw [TensorProduct.tmul_smul]
        change e • s ⊗ₜ[A] p = (e • s) ⊗ₜ[A] p
        rfl
      _ = s ⊗ₜ[A] p := by rw [he]

@[simp]
lemma evalTensorPiEquiv_tmul
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (s : S) (p : ∀ i, P i) :
    (letI : Algebra (∀ i, K i) S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra;
      evalTensorPiEquiv K P i S (s ⊗ₜ[(∀ i, K i)] p)) = s ⊗ₜ[K i] p i := by
  rfl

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
    { toFun := fun s =>
        { toFun := fun m i => s i ⊗ₜ[R] m
          map_add' := by intro m n; ext i; simp [tmul_add]
          map_smul' := by
            intro r m
            ext i
            simp [TensorProduct.smul_tmul'] }
      map_add' := by
        intro s t
        ext m i
        simp [add_tmul]
      map_smul' := by
        intro s t
        ext m i
        change (s i * t i) ⊗ₜ[R] m = s i • (t i ⊗ₜ[R] m)
        rw [TensorProduct.smul_tmul', Algebra.smul_def]
        simp }

@[simp]
lemma tensorProductPiLeftHom_tmul (s : ∀ i, S i) (m : M) (i : I) :
    tensorProductPiLeftHom S M (s ⊗ₜ[R] m) i = s i ⊗ₜ[R] m := by
  rfl

/-- Componentwise compatibility of `tensorProductPiLeftHom` with a further scalar
extension of the product scalar ring. -/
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
  classical
  intro B₁ B₂
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      rw [map_add (TensorProduct.AlgebraTensorModule.cancelBaseChange R B₁ B₂ B₂ M)]
      rw [map_add (tensorProductPiLeftHom T M)]
      rw [Pi.add_apply]
      rw [map_add (tensorProductPiLeftHom S M)]
      rw [Pi.add_apply]
      rw [TensorProduct.tmul_add]
      rw [map_add (TensorProduct.AlgebraTensorModule.cancelBaseChange R (S i) (T i) (T i) M)]
      rw [hx, hy]
  | tmul s m =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      rw [tensorProductPiLeftHom_tmul]
      rw [tensorProductPiLeftHom_tmul]
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      have h : (s • (1 : B₂)) i = s i • (1 : T i) := rfl
      exact congrArg (fun t => t ⊗ₜ[R] m) h

/-- Swap a finite product with an arbitrary product, linearly over the product ring. -/
noncomputable def finPiSwapLinearEquiv (n : ℕ) :
    (Fin n → ∀ i, S i) ≃ₗ[∀ i, S i] ∀ i, Fin n → S i where
  toFun x i j := x j i
  invFun y j i := y i j
  left_inv x := by ext j i; rfl
  right_inv y := by ext i j; rfl
  map_add' x y := by ext i j; rfl
  map_smul' a x := by ext i j; rfl

/-- Coordinate equivalence on a product of tensor products with a finite free module. -/
noncomputable def piTensorFreeCoordEquiv (n : ℕ) :
    (∀ i, S i ⊗[R] (Fin n → R)) ≃ₗ[∀ i, S i] ∀ i, Fin n → S i where
  toFun x i := TensorProduct.piScalarRight R (S i) (S i) (Fin n) (x i)
  invFun y i := (TensorProduct.piScalarRight R (S i) (S i) (Fin n)).symm (y i)
  left_inv x := by
    ext i
    exact LinearEquiv.symm_apply_apply (TensorProduct.piScalarRight R (S i) (S i) (Fin n)) (x i)
  right_inv y := by
    ext i j
    exact congrFun
      (LinearEquiv.apply_symm_apply (TensorProduct.piScalarRight R (S i) (S i) (Fin n)) (y i)) j
  map_add' x y := by
    ext i j
    simp
  map_smul' a x := by
    ext i j
    simp

/-- Tensoring a finite free module commutes with arbitrary products on the left. -/
noncomputable def tensorProductPiLeftFreeEquiv (n : ℕ) :
    (∀ i, S i) ⊗[R] (Fin n → R) ≃ₗ[∀ i, S i]
      ∀ i, S i ⊗[R] (Fin n → R) :=
  (TensorProduct.piScalarRight R (∀ i, S i) (∀ i, S i) (Fin n)).trans
    ((finPiSwapLinearEquiv S n).trans (piTensorFreeCoordEquiv S n).symm)

/-- On pure tensors, the finite-free equivalence agrees with
`tensorProductPiLeftHom`. -/
lemma tensorProductPiLeftFreeEquiv_apply_tmul (n : ℕ) (s : ∀ i, S i) (v : Fin n → R) :
    tensorProductPiLeftFreeEquiv S n (s ⊗ₜ[R] v) =
      tensorProductPiLeftHom S (Fin n → R) (s ⊗ₜ[R] v) := by
  ext i
  change (TensorProduct.piScalarRight R (S i) (S i) (Fin n)).symm
      (fun j => v j • s i) = s i ⊗ₜ[R] v
  apply (TensorProduct.piScalarRight R (S i) (S i) (Fin n)).injective
  ext j
  simp

/-- The finite-free equivalence has the natural map as its underlying linear map. -/
lemma tensorProductPiLeftFreeEquiv_toLinearMap (n : ℕ) :
    (tensorProductPiLeftFreeEquiv S n).toLinearMap =
      tensorProductPiLeftHom S (Fin n → R) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s v
  exact tensorProductPiLeftFreeEquiv_apply_tmul S n s v

/-- Apply a base-changed map in each factor of a product of tensor products. -/
noncomputable def piBaseChangeMap {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    (∀ i, S i ⊗[R] M) →ₗ[∀ i, S i] ∀ i, S i ⊗[R] N where
  toFun x i := LinearMap.baseChange (S i) φ (x i)
  map_add' x y := by
    ext i
    simp
  map_smul' a x := by
    ext i
    exact map_smul (LinearMap.baseChange (S i) φ) (a i) (x i)

/-- Naturality of `tensorProductPiLeftHom` with respect to a map in the tensor
factor. -/
lemma piBaseChangeMap_comp_tensorProductPiLeftHom {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    (piBaseChangeMap S φ).comp (tensorProductPiLeftHom S M) =
      (tensorProductPiLeftHom S N).comp (LinearMap.baseChange (∀ i, S i) φ) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s m
  ext i
  simp [piBaseChangeMap]

/-- Functoriality of applying base-changed maps in each product factor. -/
lemma piBaseChangeMap_comp {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N) :
    (piBaseChangeMap S ψ).comp (piBaseChangeMap S φ) = piBaseChangeMap S (ψ.comp φ) := by
  ext x i
  simp [piBaseChangeMap, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]

@[simp]
lemma piBaseChangeMap_id (M : Type*) [AddCommGroup M] [Module R M] :
    piBaseChangeMap S (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext x i
  simp [piBaseChangeMap]

/-- Tensoring a finite projective module commutes with arbitrary products on the
left. -/
noncomputable def tensorProductPiLeftOfFiniteProjective (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    (∀ i, S i) ⊗[R] M ≃ₗ[∀ i, S i] ∀ i, S i ⊗[R] M := by
  classical
  let h0 := Module.Finite.exists_comp_eq_id_of_projective R M
  let n := Classical.choose h0
  let h1 := Classical.choose_spec h0
  let f := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let g := Classical.choose h2
  let h3 := Classical.choose_spec h2
  have hfg : f.comp g = (LinearMap.id : M →ₗ[R] M) := h3.2.2
  let F := Fin n → R
  let A := ∀ i, S i
  let freeEquiv := tensorProductPiLeftFreeEquiv (R := R) S n
  let forward : A ⊗[R] M →ₗ[A] ∀ i, S i ⊗[R] M := tensorProductPiLeftHom S M
  let inverse : (∀ i, S i ⊗[R] M) →ₗ[A] A ⊗[R] M :=
    (LinearMap.baseChange A f).comp (freeEquiv.symm.toLinearMap.comp (piBaseChangeMap S g))
  refine LinearEquiv.ofLinearMap forward inverse ?_ ?_
  · apply LinearMap.ext
    intro y
    change forward (inverse y) = y
    have hnat := LinearMap.congr_fun (piBaseChangeMap_comp_tensorProductPiLeftHom S f)
      (freeEquiv.symm ((piBaseChangeMap S g) y))
    have hsplit_pi : (piBaseChangeMap S f).comp (piBaseChangeMap S g) = LinearMap.id := by
      rw [piBaseChangeMap_comp, hfg, piBaseChangeMap_id]
    simp only [inverse, forward, LinearMap.comp_apply] at hnat ⊢
    change (tensorProductPiLeftHom S M)
      ((LinearMap.baseChange ((i : I) → S i) f) (freeEquiv.symm ((piBaseChangeMap S g) y))) = y
    rw [← hnat]
    change (piBaseChangeMap S f)
      (tensorProductPiLeftHom S F (freeEquiv.symm ((piBaseChangeMap S g) y))) = y
    rw [← tensorProductPiLeftFreeEquiv_toLinearMap]
    change (piBaseChangeMap S f) (freeEquiv (freeEquiv.symm ((piBaseChangeMap S g) y))) = y
    simp only [LinearEquiv.apply_symm_apply]
    change ((piBaseChangeMap S f).comp (piBaseChangeMap S g)) y = y
    rw [hsplit_pi]
    rfl
  · apply LinearMap.ext
    intro x
    change inverse (forward x) = x
    have hnat := LinearMap.congr_fun (piBaseChangeMap_comp_tensorProductPiLeftHom S g) x
    have hsplit : (LinearMap.baseChange A f).comp (LinearMap.baseChange A g) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_id]
    simp only [inverse, forward, LinearMap.comp_apply] at hnat ⊢
    rw [hnat]
    change (LinearMap.baseChange A f)
      (freeEquiv.symm (tensorProductPiLeftHom S F ((LinearMap.baseChange A g) x))) = x
    rw [← tensorProductPiLeftFreeEquiv_toLinearMap]
    change (LinearMap.baseChange A f)
      (freeEquiv.symm (freeEquiv ((LinearMap.baseChange A g) x))) = x
    simp only [LinearEquiv.symm_apply_apply]
    change ((LinearMap.baseChange A f).comp (LinearMap.baseChange A g)) x = x
    rw [hsplit]
    rfl

@[simp]
lemma tensorProductPiLeftOfFiniteProjective_tmul (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M]
    (s : ∀ i, S i) (m : M) (i : I) :
    (tensorProductPiLeftOfFiniteProjective (R := R) S M (s ⊗ₜ[R] m)) i =
      s i ⊗ₜ[R] m := by
  change tensorProductPiLeftHom S M (s ⊗ₜ[R] m) i = s i ⊗ₜ[R] m
  rfl

end TensorProductPiLeft

end Novikov.LinearAlgebra
