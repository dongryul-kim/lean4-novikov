module

public import Novikov.LinearAlgebra.Projective.Basic
public import Novikov.LinearAlgebra.TensorHom
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite projectivity and scalar extension of Hom modules

For finite projective `M`, the identification of `Hom(M, N)` with `Mᵛ ⊗ N` transfers
finiteness and projectivity separately from `N`. Scalar extension of `Hom(M, N)`
requires neither assumption on `N`.
-/

@[expose] public section

namespace Novikov.LinearAlgebra

open TensorProduct

variable {R : Type*} [CommRing R]

/-- Maps from a finite projective module to a finite module form a finite module. -/
instance linearMap_finite_of_finite_projective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] : Module.Finite R (M →ₗ[R] N) :=
  Module.Finite.equiv (dualTensorHomEquiv R M N)

/-- Maps from a finite projective module to a projective module form a projective module. -/
instance linearMap_projective_of_finite_projective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    [Module.Projective R N] : Module.Projective R (M →ₗ[R] N) :=
  Module.Projective.of_equiv (dualTensorHomEquiv R M N)

/-- The Hom between two finite projective modules as a finite projective module. -/
noncomputable def FiniteProjectiveModule.homModule (M₀ N₀ : FiniteProjectiveModule R) :
    FiniteProjectiveModule R where
  M := M₀.M →ₗ[R] N₀.M
  instFinite := linearMap_finite_of_finite_projective (M := M₀.M) (N := N₀.M)
  instProjective := linearMap_projective_of_finite_projective (M := M₀.M) (N := N₀.M)

section HomBaseChange

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (S : Type*) [CommRing S] [Algebra R S]

/-- The natural map from the base change of Hom to Hom between the base changes. -/
def homBaseChangeMap : S ⊗[R] (M →ₗ[R] N) →ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  LinearMap.tensorProduct R S M N

/-- `homBaseChangeMap` is Mathlib's standard tensor-product map. -/
lemma homBaseChangeMap_eq_tensorProduct :
    homBaseChangeMap (R := R) (M := M) (N := N) S = LinearMap.tensorProduct R S M N :=
  rfl

/-- Formula for `homBaseChangeMap` on a pure tensor. -/
@[simp]
theorem homBaseChangeMap_tmul (s : S) (f : M →ₗ[R] N) :
    homBaseChangeMap S (s ⊗ₜ[R] f) = s • LinearMap.baseChange S f :=
  rfl

variable [Module.Finite R M] [Module.Projective R M]

/-- The Hom comparison is bijective for a finite projective source and any target. -/
theorem homBaseChange_bijective :
    Function.Bijective (homBaseChangeMap (R := R) (M := M) (N := N) S) :=
  LinearMap.tensorProduct_bijective_of_finite_projective R S M N

/-- Hom out of a finite projective module commutes with base change. -/
noncomputable def homBaseChangeEquiv :
    S ⊗[R] (M →ₗ[R] N) ≃ₗ[S] (S ⊗[R] M →ₗ[S] S ⊗[R] N) :=
  LinearEquiv.ofBijective (LinearMap.tensorProduct R S M N) (homBaseChange_bijective S)

/-- Formula for `homBaseChangeEquiv` on a pure tensor. -/
@[simp]
theorem homBaseChangeEquiv_tmul (s : S) (f : M →ₗ[R] N) :
    homBaseChangeEquiv S (s ⊗ₜ[R] f) = s • LinearMap.baseChange S f :=
  homBaseChangeMap_tmul S s f

end HomBaseChange

open TensorProduct.AlgebraTensorModule in
/-- For a commutative square `C → R → S` and `C → D → S`, the canonical comparison
conjugates the base change of `r • u.baseChange R` to the base change of `u` through `D`
scaled by the image of `r` in `S`. -/
lemma algebraMap_smul_baseChange_baseChange_eq_conjRingEquiv
    {C D S M : Type*} [CommRing C] [CommRing D] [CommRing S]
    [Algebra C D] [Algebra C R] [Algebra C S] [Algebra R S] [Algebra D S]
    [IsScalarTower C D S] [IsScalarTower C R S] [AddCommGroup M] [Module C M]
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

/-- Precomposition with the identity is the identity on Hom spaces. -/
@[simp]
lemma lcomp_id (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext g x
  rfl

/-- Postcomposition with the identity is the identity on Hom spaces. -/
@[simp]
lemma llcomp_id (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    LinearMap.llcomp R M N N (LinearMap.id : N →ₗ[R] N) =
      (LinearMap.id : (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N)) := by
  ext g x
  rfl

/-- Precomposition with a composite is the composite of the precompositions,
in reverse order (precomposition is contravariant). -/
lemma lcomp_comp {M M₂ M₃ N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) :
    LinearMap.lcomp R N (g.comp f) =
      (LinearMap.lcomp R N f).comp (LinearMap.lcomp R N g) := by
  ext h x
  rfl

/-- Postcomposition with a composite is the composite of the postcompositions. -/
lemma llcomp_comp {M N P Q : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    (f : N →ₗ[R] P) (g : P →ₗ[R] Q) :
    LinearMap.llcomp R M N Q (g.comp f) =
      ((LinearMap.llcomp R M P Q g).comp (LinearMap.llcomp R M N P f) :
        (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] Q)) := by
  ext h x
  rfl

/-- Precomposition and postcomposition on Hom spaces commute. -/
lemma llcomp_comp_lcomp_comm {M₂ M₃ N P : Type*} [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃]
    [Module R M₃] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] P) (g : M₃ →ₗ[R] M₂) :
    (LinearMap.llcomp R M₃ N P f).comp (LinearMap.lcomp R N g) =
      (LinearMap.lcomp R P g).comp (LinearMap.llcomp R M₂ N P f) := by
  ext h x
  rfl

section Naturality

variable {S M N P : Type*} [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Compatibility of `homBaseChangeEquiv` with precomposition. -/
lemma homBaseChangeEquiv_lcomp {M' : Type*} [AddCommGroup M'] [Module R M']
    [Module.Finite R M'] [Module.Projective R M']
    (f : M' →ₗ[R] M) (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.lcomp R N f).baseChange S x) =
      homBaseChangeEquiv S x ∘ₗ f.baseChange S := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_comp]
  | tmul s g =>
    rw [LinearMap.baseChange_tmul, LinearMap.lcomp_apply', homBaseChangeEquiv_tmul,
      homBaseChangeEquiv_tmul, LinearMap.baseChange_comp, LinearMap.smul_comp]

/-- Compatibility of `homBaseChangeEquiv` with postcomposition. -/
lemma homBaseChangeEquiv_llcomp {N' : Type*} [AddCommGroup N'] [Module R N']
    (g : N →ₗ[R] N') (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.llcomp R M N N' g).baseChange S x) =
      g.baseChange S ∘ₗ homBaseChangeEquiv S x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.comp_add]
  | tmul s f =>
    rw [LinearMap.baseChange_tmul, LinearMap.llcomp_apply', homBaseChangeEquiv_tmul,
      homBaseChangeEquiv_tmul, LinearMap.baseChange_comp, LinearMap.comp_smul]

/-- The Hom comparison intertwines simultaneous precomposition and postcomposition. -/
lemma homBaseChangeEquiv_internalHomMap {M' N' : Type*}
    [AddCommGroup M'] [Module R M'] [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup N'] [Module R N'] (f : M' →ₗ[R] M) (g : N →ₗ[R] N')
    (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S
        (((LinearMap.llcomp R M' N N' g).comp (LinearMap.lcomp R N f)).baseChange S x) =
      (g.baseChange S).comp ((homBaseChangeEquiv S x).comp (f.baseChange S)) := by
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, homBaseChangeEquiv_llcomp,
    homBaseChangeEquiv_lcomp]

/-- Precomposition with the identity preserves the Hom comparison. -/
lemma homBaseChangeEquiv_precomp_id (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.lcomp R N (LinearMap.id : M →ₗ[R] M)).baseChange S x) =
      homBaseChangeEquiv S x := by
  rw [lcomp_id, LinearMap.baseChange_id, LinearMap.id_apply]

/-- Postcomposition with the identity preserves the Hom comparison. -/
lemma homBaseChangeEquiv_postcomp_id (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.llcomp R M N N (LinearMap.id : N →ₗ[R] N)).baseChange S x) =
      homBaseChangeEquiv S x := by
  rw [llcomp_id, LinearMap.baseChange_id, LinearMap.id_apply]

-- Keep the explicit linear maps in these two statements for `rw` on older goals.
/-- `homBaseChangeEquiv_lcomp` for the explicitly constructed precomposition map. -/
lemma homBaseChangeEquiv_precomp [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    homBaseChangeEquiv S (LinearMap.baseChange S
      ({ toFun := fun g : N →ₗ[R] P => g.comp f
         map_add' := fun _ _ => LinearMap.add_comp ..
         map_smul' := fun _ _ => LinearMap.smul_comp .. } :
        (N →ₗ[R] P) →ₗ[R] (M →ₗ[R] P)) x) =
      homBaseChangeEquiv S x ∘ₗ f.baseChange S :=
  homBaseChangeEquiv_lcomp f x

/-- `homBaseChangeEquiv_llcomp` for the explicitly constructed postcomposition map. -/
lemma homBaseChangeEquiv_postcomp (f : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S (LinearMap.baseChange S
      ({ toFun := fun g : M →ₗ[R] N => f.comp g
         map_add' := fun _ _ => LinearMap.comp_add ..
         map_smul' := fun _ _ => LinearMap.comp_smul .. } :
        (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] P)) x) =
      f.baseChange S ∘ₗ homBaseChangeEquiv S x :=
  homBaseChangeEquiv_llcomp f x

/-- Postcomposition with a composite corresponds to postcomposition with the factors. -/
lemma homBaseChangeEquiv_postcomp_comp {Q : Type*} [AddCommGroup Q] [Module R Q]
    (f : N →ₗ[R] P) (g : P →ₗ[R] Q) (x : S ⊗[R] (M →ₗ[R] N)) :
    homBaseChangeEquiv S ((LinearMap.llcomp R M N Q (g.comp f)).baseChange S x) =
      g.baseChange S ∘ₗ f.baseChange S ∘ₗ homBaseChangeEquiv S x := by
  rw [homBaseChangeEquiv_llcomp, LinearMap.baseChange_comp, LinearMap.comp_assoc]

/-- Evaluation of a base-changed map on a pure tensor. -/
lemma homBaseChangeEquiv_apply_tmul (s : S) (f : M →ₗ[R] N) (s' : S) (m : M) :
    homBaseChangeEquiv S (s ⊗ₜ[R] f) (s' ⊗ₜ[R] m) = s • (s' ⊗ₜ[R] f m) := by
  rw [homBaseChangeEquiv_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul]

end Naturality

/-- Precomposition with a composite reverses the order of the factors. Only the
endpoints of the composite have to be finite projective. -/
lemma homBaseChangeEquiv_precomp_comp {S M M' N P : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [Module.Finite R M'] [Module.Projective R M']
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [AddCommGroup P] [Module R P]
    (f : M' →ₗ[R] M) (g : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    homBaseChangeEquiv S ((LinearMap.lcomp R P (g.comp f)).baseChange S x) =
      (homBaseChangeEquiv S x ∘ₗ g.baseChange S) ∘ₗ f.baseChange S := by
  rw [homBaseChangeEquiv_lcomp, LinearMap.baseChange_comp, LinearMap.comp_assoc]

/-- The Hom comparison preserves the evaluation pairing with the dual. -/
lemma homBaseChangeEquiv_baseChange_eval_apply {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] M) (y : S ⊗[R] Module.Dual R M) :
    (homBaseChangeEquiv (R := R) (M := Module.Dual R M) (N := R) S
      ((LinearMap.baseChange S (Module.Dual.eval R M)) x)) y =
    (homBaseChangeEquiv (R := R) (M := M) (N := R) S y) x := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    | tmul t f =>
      rw [LinearMap.baseChange_tmul, homBaseChangeEquiv_apply_tmul,
        homBaseChangeEquiv_apply_tmul, Module.Dual.eval_apply]
      change (s * t) ⊗ₜ[R] f m = (t * s) ⊗ₜ[R] f m
      rw [mul_comm]

end Novikov.LinearAlgebra
