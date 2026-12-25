module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.RingTheory.IsTensorProduct

/-!
# Tensor-product base-change comparisons

This file collects generic linear maps and equivalences for scalar extension.
It supplies pure-tensor formulas, naturality, associativity, congruence under
equality of ring homomorphisms, commutative-square comparisons, and the
three-level tetrahedron coherence used by descent constructions.

## Main declarations

* `baseChangeMap`: base change of a linear map along a ring homomorphism.
* `baseChangeHomEquiv`: linearize a semilinear map along the specified ring map.
* `baseChangeUnit`, `baseChange_ext`: introduce and reason on generators.
* `baseChangeAlongHom`: extend scalars on the coefficient factor of a tensor product.
* `baseChangeIdLinearEquivOfEq`: identity scalar-extension comparison.
* `baseChangeAssoc`: associativity of iterated scalar extension.
* `baseChangeAlongAlgebraMapEquiv`: compare explicit and ambient algebra actions.
* `baseChangeCongrRingHom`: comparison of base changes along equal ring maps.
* `baseChangeSquare`: comparison around a commutative square of ring maps.
* `baseChangeAssoc_tetrahedron`: coherence for three successive base changes.
-/

@[expose] public section

open LinearMap TensorProduct
open scoped ChangeOfRings

namespace TensorProduct.AlgebraTensorModule

/-- In a tower `A → B → C → D`, cancelling two intermediate base changes is independent
of the order of cancellation. -/
lemma cancelBaseChange_trans (A B C D M : Type*)
    [CommSemiring A] [CommSemiring B] [CommSemiring C] [Semiring D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B C] [Algebra B D] [Algebra C D]
    [IsScalarTower A B C] [IsScalarTower A B D] [IsScalarTower A C D] [IsScalarTower B C D]
    [AddCommMonoid M] [Module A M] :
    (LinearEquiv.baseChange C D _ _ (cancelBaseChange A B C C M)).trans
        (cancelBaseChange A C D D M) =
      (cancelBaseChange B C D D (B ⊗[A] M)).trans (cancelBaseChange A B D D M) := by
  -- Both inverses insert the same two units on a pure tensor.
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.toLinearMap_injective
  exact AlgebraTensorModule.ext fun _ _ => rfl

end TensorProduct.AlgebraTensorModule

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

section BaseChange

universe u

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- Base change of `M` along a ring homomorphism `f : A →+* B`, with the algebra
structure on `B` taken from `f`. -/
@[reducible]
def baseChangeAlong (f : A →+* B) (M : Type*) [AddCommGroup M] [Module A M] : Type _ :=
  letI : Algebra A B := f.toAlgebra
  B ⊗[A] M

/-- Base change of a linear map along a ring homomorphism, with the algebra
structure on the target ring taken from the ring homomorphism. -/
noncomputable def baseChangeMap (f : A →+* B) {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) :
    letI : Algebra A B := f.toAlgebra
    (B ⊗[A] M) →ₗ[B] (B ⊗[A] N) :=
  letI : Algebra A B := f.toAlgebra
  LinearMap.baseChange B φ

/-- `baseChangeMap` is Mathlib's standard linear-map base change under the
algebra structure induced by the explicit ring homomorphism. -/
lemma baseChangeMap_eq_baseChange (f : A →+* B) {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (φ : M →ₗ[A] N) :
    baseChangeMap f φ =
      (letI : Algebra A B := f.toAlgebra
       LinearMap.baseChange B φ) :=
  rfl

@[simp]
theorem baseChangeMap_tmul (f : A →+* B) {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) (b : B) (m : M) :
    baseChangeMap f φ (b ⊗ₜ[A,f] m) = b ⊗ₜ[A,f] φ m :=
  rfl

@[simp]
lemma baseChangeMap_id (f : A →+* B) {M : Type*} [AddCommGroup M] [Module A M] :
    baseChangeMap f (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by
  let := f.toAlgebra
  exact LinearMap.baseChange_id

lemma baseChangeMap_comp (f : A →+* B) {M N P : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (u : M →ₗ[A] N) (v : N →ₗ[A] P) :
    baseChangeMap f (v ∘ₗ u) = baseChangeMap f v ∘ₗ baseChangeMap f u := by
  let := f.toAlgebra
  exact LinearMap.baseChange_comp u v

section Generators

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

/-- Linearizing an `f`-semilinear map, without choosing an ambient `A`-action on `B` or
`N`. Restrict scalars on `N` only for the application of `LinearMap.liftBaseChangeEquiv`. -/
noncomputable def baseChangeHomEquiv (f : A →+* B) :
    (M →ₛₗ[f] N) ≃ₗ[B] (baseChangeAlong f M →ₗ[B] N) := by
  letI := f.toAlgebra
  letI := Module.compHom N f
  letI : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  let e : (M →ₛₗ[f] N) ≃ₗ[B] (M →ₗ[A] N) :=
    { toFun u := { toFun := u, map_add' := u.map_add, map_smul' := u.map_smulₛₗ }
      invFun v := { toFun := v, map_add' := v.map_add, map_smul' := v.map_smul }
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact e.trans (LinearMap.liftBaseChangeEquiv B)

@[simp]
lemma baseChangeHomEquiv_tmul (f : A →+* B) (u : M →ₛₗ[f] N) (b : B) (m : M) :
    baseChangeHomEquiv f u (b ⊗ₜ[A,f] m) = b • u m := rfl

/-- The canonical semilinear map sending `m` to `1 ⊗ m` along `f`. -/
noncomputable def baseChangeUnit (f : A →+* B) : M →ₛₗ[f] baseChangeAlong f M :=
  (baseChangeHomEquiv f).symm LinearMap.id

lemma baseChangeUnit_apply (f : A →+* B) (m : M) :
    baseChangeUnit f m = (1 : B) ⊗ₜ[A,f] m := rfl

@[simp]
lemma baseChangeHomEquiv_symm_apply (f : A →+* B) (u : baseChangeAlong f M →ₗ[B] N) (m : M) :
    (baseChangeHomEquiv f).symm u m = u (baseChangeUnit f m) := rfl

@[simp]
lemma baseChangeHomEquiv_apply_unit (f : A →+* B) (u : M →ₛₗ[f] N) (m : M) :
    baseChangeHomEquiv f u (baseChangeUnit f m) = u m := one_smul B _

@[simp]
lemma baseChangeMap_unit (f : A →+* B) {P : Type*} [AddCommGroup P] [Module A P]
    (u : M →ₗ[A] P) (m : M) : baseChangeMap f u (baseChangeUnit f m) = baseChangeUnit f (u m) :=
  rfl

lemma range_baseChangeHomEquiv (f : A →+* B) (u : M →ₛₗ[f] N) :
    LinearMap.range (baseChangeHomEquiv f u) = Submodule.span B (Set.range u) := by
  let := f.toAlgebra
  let := Module.compHom N f
  let : IsScalarTower A B N := IsScalarTower.of_compHom A B N
  exact LinearMap.range_liftBaseChange B
    ({ toFun := u, map_add' := u.map_add, map_smul' := u.map_smulₛₗ } : M →ₗ[A] N)

@[simp]
lemma span_range_baseChangeUnit (f : A →+* B) :
    Submodule.span B (Set.range (baseChangeUnit (M := M) f)) = ⊤ := by
  rw [← range_baseChangeHomEquiv, baseChangeUnit, LinearEquiv.apply_symm_apply,
    LinearMap.range_id]

/-- Semilinear maps out of a scalar extension agree if they agree on generators. -/
lemma baseChange_ext (f : A →+* B) {S P : Type*} [Semiring S] [AddCommMonoid P] [Module S P]
    {σ : B →+* S} {u v : baseChangeAlong f M →ₛₗ[σ] P}
    (h : ∀ m, u (baseChangeUnit f m) = v (baseChangeUnit f m)) : u = v := by
  refine LinearMap.ext_on (span_range_baseChangeUnit f) ?_
  rintro _ ⟨m, rfl⟩
  exact h m

end Generators

/-- The canonical linear equivalence from scalar extension along a ring map
identified with the identity back to the original module. -/
noncomputable def baseChangeIdLinearEquivOfEq
    {R : Type*} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R)
    (M : Type*) [AddCommGroup M] [Module R M] :
    baseChangeAlong f M ≃ₗ[R] M := by
  subst f
  letI : Algebra R R := (RingHom.id R).toAlgebra
  exact TensorProduct.lidOfCompatibleSMul R R M

/-- The identity-base-change equivalence on a pure tensor. -/
@[simp]
lemma baseChangeIdLinearEquivOfEq_tmul
    {R : Type*} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R)
    (M : Type*) [AddCommGroup M] [Module R M] (r : R) (m : M) :
    baseChangeIdLinearEquivOfEq hf M
      (letI : Algebra R R := f.toAlgebra
       letI : Module R R := Algebra.toModule
       r ⊗ₜ[R] m) = r • m := by
  subst f
  exact TensorProduct.lidOfCompatibleSMul_tmul R R M r m

/-- The inverse identity-base-change equivalence inserts a unit tensor. -/
@[simp]
lemma baseChangeIdLinearEquivOfEq_symm_apply
    {R : Type*} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R)
    (M : Type*) [AddCommGroup M] [Module R M] (m : M) :
    (baseChangeIdLinearEquivOfEq hf M).symm m =
      (letI : Algebra R R := f.toAlgebra
       letI : Module R R := Algebra.toModule
       (1 : R) ⊗ₜ[R] m) := by
  apply (baseChangeIdLinearEquivOfEq hf M).injective
  rw [LinearEquiv.apply_symm_apply, baseChangeIdLinearEquivOfEq_tmul, one_smul]

/-- The identity-base-change equivalence is natural in the module. -/
lemma baseChangeIdLinearEquivOfEq_naturality
    {R : Type*} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R)
    {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (x : baseChangeAlong f M) :
    baseChangeIdLinearEquivOfEq hf N (baseChangeMap f φ x) =
      φ (baseChangeIdLinearEquivOfEq hf M x) := by
  subst f
  let : Algebra R R := (RingHom.id R).toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r m => simp

/-- Extend the ring factor of a tensor product along an algebra homomorphism. -/
def algebraTensorMap [Algebra A B] [Algebra A C] (f : B →ₐ[A] C)
    (M : Type*) [AddCommGroup M] [Module A M] :
    (B ⊗[A] M) →ₗ[A] (C ⊗[A] M) :=
  f.toLinearMap.rTensor M

/-- `algebraTensorMap` is the right tensor product of the underlying linear
map with the identity. -/
lemma algebraTensorMap_eq_rTensor [Algebra A B] [Algebra A C] (f : B →ₐ[A] C)
    (M : Type*) [AddCommGroup M] [Module A M] :
    algebraTensorMap f M = f.toLinearMap.rTensor M :=
  rfl

@[simp]
lemma algebraTensorMap_tmul [Algebra A B] [Algebra A C] (f : B →ₐ[A] C)
    (M : Type*) [AddCommGroup M] [Module A M] (b : B) (m : M) :
    algebraTensorMap f M (b ⊗ₜ[A] m) = f b ⊗ₜ[A] m := by
  simp [algebraTensorMap]

/-- Cancel two explicit scalar extensions into the given `A`-algebra `C`. The `A`-action
on `C` need not be definitionally the one induced by the composite ring map. -/
noncomputable def baseChangeAssocToAlgebra [Algebra A C] (f : A →+* B) (g : B →+* C)
    (h : g.comp f = algebraMap A C) (M : Type*) [AddCommGroup M] [Module A M] :
    baseChangeAlong g (baseChangeAlong f M) ≃ₗ[C] C ⊗[A] M :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun h.symm)
  TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M

section AlgebraMap

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- Identify extension along the explicit `algebraMap` with extension using the given
algebra structure. The scalar actions need not agree definitionally. Cancelling the
identity extension avoids transporting the tensor product along an instance equality. -/
noncomputable def baseChangeAlongAlgebraMapEquiv :
    letI : Module S (baseChangeAlong (algebraMap R S) M) := by
      letI := (algebraMap R S).toAlgebra
      infer_instance
    baseChangeAlong (algebraMap R S) M ≃ₗ[S] S ⊗[R] M :=
  let l := letI := (algebraMap R S).toAlgebra; TensorProduct.lid S (S ⊗[R] M)
  l.symm.trans (baseChangeAssocToAlgebra (algebraMap R S) (RingHom.id S) rfl M)

@[simp]
lemma baseChangeAlongAlgebraMapEquiv_tmul (s : S) (m : M) :
    baseChangeAlongAlgebraMapEquiv R S M (letI := (algebraMap R S).toAlgebra; s ⊗ₜ[R] m) =
      s ⊗ₜ[R] m := by
  change (s * 1) ⊗ₜ[R] m = s ⊗ₜ[R] m
  rw [mul_one]

@[simp]
lemma baseChangeAlongAlgebraMapEquiv_symm_tmul (s : S) (m : M) :
    (baseChangeAlongAlgebraMapEquiv R S M).symm (s ⊗ₜ[R] m) =
      (letI := (algebraMap R S).toAlgebra; s ⊗ₜ[R] m) :=
  (baseChangeAlongAlgebraMapEquiv R S M).symm_apply_eq.mpr
    (baseChangeAlongAlgebraMapEquiv_tmul R S M s m).symm

/-- Changing the presentation of the extended module commutes with extending linear maps. -/
lemma baseChangeAlongAlgebraMapEquiv_naturality {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : baseChangeAlong (algebraMap R S) M) :
    f.baseChange S (baseChangeAlongAlgebraMapEquiv R S M x) =
      baseChangeAlongAlgebraMapEquiv R S N (baseChangeMap (algebraMap R S) f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    rw [baseChangeAlongAlgebraMapEquiv_tmul, LinearMap.baseChange_tmul, baseChangeMap_tmul,
      baseChangeAlongAlgebraMapEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end AlgebraMap

/-- Associativity of base change with target `baseChangeAlong ρ M` for an explicit
composite `ρ`. The equality is used only to prove the scalar tower law, so evaluating
this map never requires transporting a tensor product along a ring homomorphism equality. -/
noncomputable def baseChangeAssocOfEq
    {R₀ R₁ R₂ : Type*} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    (π₀ : R₀ →+* R₁) (π : R₁ →+* R₂)
    {ρ : R₀ →+* R₂} (h : π.comp π₀ = ρ)
    (M : Type*) [AddCommGroup M] [Module R₀ M] :
    letI : Algebra R₀ R₁ := π₀.toAlgebra
    letI : Algebra R₁ R₂ := π.toAlgebra
    letI : Algebra R₀ R₂ := ρ.toAlgebra
    (R₂ ⊗[R₁] (R₁ ⊗[R₀] M)) ≃ₗ[R₂] (R₂ ⊗[R₀] M) :=
  letI := ρ.toAlgebra
  baseChangeAssocToAlgebra π₀ π h M

/-- Associativity of iterated base change: `C ⊗[B] (B ⊗[A] M) ≃ C ⊗[A] M`. -/
noncomputable def baseChangeAssoc (f : A →+* B) (g : B →+* C)
    (M : Type*) [AddCommGroup M] [Module A M] :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    (C ⊗[B] (B ⊗[A] M)) ≃ₗ[C] (C ⊗[A] M) :=
  baseChangeAssocOfEq f g rfl M

/-- The comparison for a literal composite is ordinary base-change associativity. -/
lemma baseChangeAssocOfEq_rfl (f : A →+* B) (g : B →+* C)
    (M : Type*) [AddCommGroup M] [Module A M] :
    baseChangeAssocOfEq f g rfl M = baseChangeAssoc f g M := rfl

/-- `baseChangeAssoc` is Mathlib's standard cancellation of an iterated base
change under the algebra structures induced by the explicit ring homomorphisms. -/
lemma baseChangeAssoc_eq_cancelBaseChange (f : A →+* B) (g : B →+* C)
    (M : Type*) [AddCommGroup M] [Module A M] :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    letI : IsScalarTower A B C :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := C) (fun _ => rfl)
    baseChangeAssoc f g M =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M :=
  rfl

/-- Pure-tensor formula for `baseChangeAssoc`. -/
@[simp]
theorem baseChangeAssoc_tmul (f : A →+* B) (g : B →+* C)
    {M : Type*} [AddCommGroup M] [Module A M] (c : C) (b : B) (m : M) :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    baseChangeAssoc f g M (c ⊗ₜ[B] (b ⊗ₜ[A] m)) = (b • c) ⊗ₜ[A] m := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : IsScalarTower A B C :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := C) (fun _ => rfl)
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul A B C c m b

/-- Moving a scalar on the outer tensor factor through the associativity
comparison for iterated base change. -/
lemma cancelBaseChange_tmul_left {R A B M : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [AddCommGroup M] [Module R M]
    (b : B) (x : A ⊗[R] M) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M)
      (b ⊗ₜ[A] x) =
    b • (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M)
      ((1 : B) ⊗ₜ[A] x) := by
  have h : (b ⊗ₜ[A] x : B ⊗[A] (A ⊗[R] M)) =
      b • ((1 : B) ⊗ₜ[A] x) := by
    rw [TensorProduct.smul_tmul']
    simp
  rw [h]
  rw [map_smul]

/-- Pure-tensor formula for `baseChangeAssoc.symm`. -/
@[simp]
theorem baseChangeAssoc_symm_tmul (f : A →+* B) (g : B →+* C)
    {M : Type*} [AddCommGroup M] [Module A M] (c : C) (m : M) :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    (baseChangeAssoc f g M).symm (c ⊗ₜ[A] m) = c ⊗ₜ[B] (1 ⊗ₜ[A] m) := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : IsScalarTower A B C :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := C) (fun _ => rfl)
  apply (baseChangeAssoc f g M).injective
  rw [LinearEquiv.apply_symm_apply, baseChangeAssoc_tmul, one_smul]

@[simp]
lemma baseChangeAssocOfEq_tmul
    {R₀ R₁ R₂ : Type*} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    (π₀ : R₀ →+* R₁) (π : R₁ →+* R₂)
    {ρ : R₀ →+* R₂} (h : π.comp π₀ = ρ)
    (M : Type*) [AddCommGroup M] [Module R₀ M]
    (c : R₂) (b : R₁) (m : M) :
    letI : Algebra R₀ R₁ := π₀.toAlgebra
    letI : Algebra R₁ R₂ := π.toAlgebra
    letI : Algebra R₀ R₂ := ρ.toAlgebra
    (baseChangeAssocOfEq π₀ π h M) (c ⊗ₜ[R₁] (b ⊗ₜ[R₀] m)) = (b • c) ⊗ₜ[R₀] m := by
  subst h
  exact Novikov.LinearAlgebra.baseChangeAssoc_tmul π₀ π c b m

@[simp]
lemma baseChangeAssocOfEq_symm_tmul
    {R₀ R₁ R₂ : Type*} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    (π₀ : R₀ →+* R₁) (π : R₁ →+* R₂)
    {ρ : R₀ →+* R₂} (h : π.comp π₀ = ρ)
    (M : Type*) [AddCommGroup M] [Module R₀ M]
    (c : R₂) (m : M) :
    letI : Algebra R₀ R₁ := π₀.toAlgebra
    letI : Algebra R₁ R₂ := π.toAlgebra
    letI : Algebra R₀ R₂ := ρ.toAlgebra
    (baseChangeAssocOfEq π₀ π h M).symm (c ⊗ₜ[R₀] m) = c ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R₀] m) := by
  subst h
  exact Novikov.LinearAlgebra.baseChangeAssoc_symm_tmul π₀ π c m

/-- Maps out of two successive scalar extensions are determined by the images of
`1 ⊗ (1 ⊗ m)`. Use the composite base change so that no scalar tower is required on `N`. -/
lemma baseChange_ext₂ (f : A →+* B) (g : B →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    {u v : baseChangeAlong g (baseChangeAlong f M) →ₗ[C] N}
    (h : ∀ m : M, u ((1 : C) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[A,f] m)) =
      v ((1 : C) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[A,f] m))) :
    u = v := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  let e := (baseChangeAssoc f g M).symm
  apply (LinearMap.cancel_right (g := e.toLinearMap) e.surjective).mp
  refine baseChange_ext (g.comp f) (M := M) fun m => ?_
  simpa only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeUnit_apply,
    baseChangeAssoc_symm_tmul] using h m

/-- The three-step version of `baseChange_ext₂` for coherence diagrams. -/
lemma baseChange_ext₃ (f : A →+* B) (g : B →+* C) (k : C →+* D)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module D N]
    {u v : baseChangeAlong k (baseChangeAlong g (baseChangeAlong f M)) →ₗ[D] N}
    (h : letI := f.toAlgebra
         letI := g.toAlgebra
         letI := k.toAlgebra
         ∀ m : M, u ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m))) =
           v (1 ⊗ₜ[C] (1 ⊗ₜ[B] (1 ⊗ₜ[A] m)))) : u = v := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := k.toAlgebra
  let := (k.comp g).toAlgebra
  let e := (baseChangeAssoc g k (baseChangeAlong f M)).symm
  apply (LinearMap.cancel_right (g := e.toLinearMap) e.surjective).mp
  refine baseChange_ext₂ f (k.comp g) (M := M) fun m => ?_
  simpa only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    baseChangeAssoc_symm_tmul] using h m

/-- Naturality: `LinearMap.baseChange` commutes with `baseChangeAssoc`. -/
theorem baseChangeAssoc_naturality (f : A →+* B) (g : B →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (h : M →ₗ[A] N) :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := (g.comp f).toAlgebra
    (LinearMap.baseChange C h) ∘ₗ (baseChangeAssoc f g M).toLinearMap =
      (baseChangeAssoc f g N).toLinearMap ∘ₗ
        (LinearMap.baseChange C (LinearMap.baseChange B h)) := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  refine baseChange_ext₂ f g (M := M) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeAssoc_tmul,
    LinearMap.baseChange_tmul]

section RingHomCongr

variable {R S : Type*} [CommRing R] [CommRing S]
variable {f g : R →+* S}

/-- Base-change modules along propositionally equal ring homomorphisms are
canonically linearly equivalent. -/
noncomputable def baseChangeCongrRingHom (h : f = g)
    (M : Type*) [AddCommGroup M] [Module R M] :
    baseChangeAlong f M ≃ₗ[S] baseChangeAlong g M := by
  subst h
  exact LinearEquiv.refl S _

@[simp]
lemma baseChangeCongrRingHom_refl
    (M : Type*) [AddCommGroup M] [Module R M] :
    baseChangeCongrRingHom (f := f) (g := f) rfl M =
      LinearEquiv.refl S (baseChangeAlong f M) := rfl

@[simp]
lemma baseChangeCongrRingHom_tmul (h : f = g)
    (M : Type*) [AddCommGroup M] [Module R M] (s : S) (m : M) :
    baseChangeCongrRingHom (f := f) (g := g) h M
      ((letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] m)) =
      (letI : Algebra R S := g.toAlgebra; s ⊗ₜ[R] m) := by
  subst h
  rfl

/-- `baseChangeAssocOfEq` is `baseChangeAssoc` followed by the canonical
congruence for the propositionally equal composite ring homomorphisms. -/
lemma baseChangeAssocOfEq_apply_eq_congr
    {R₀ R₁ R₂ : Type*} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    (π₀ : R₀ →+* R₁) (π : R₁ →+* R₂)
    {ρ : R₀ →+* R₂} (h : π.comp π₀ = ρ)
    (M : Type*) [AddCommGroup M] [Module R₀ M]
    (z : letI : Algebra R₀ R₁ := π₀.toAlgebra; letI : Algebra R₁ R₂ := π.toAlgebra;
      R₂ ⊗[R₁] (R₁ ⊗[R₀] M)) :
    letI : Algebra R₀ R₁ := π₀.toAlgebra
    letI : Algebra R₁ R₂ := π.toAlgebra
    letI : Algebra R₀ R₂ := ρ.toAlgebra
    (baseChangeAssocOfEq π₀ π h M) z =
      (baseChangeCongrRingHom h M) ((baseChangeAssoc π₀ π M) z) := by
  subst h
  rfl

/-- Naturality of `baseChangeCongrRingHom`: it commutes with base-changed maps. -/
lemma baseChangeCongrRingHom_naturality {R S : Type*} [CommRing R] [CommRing S]
    {f g : R →+* S} (h : f = g)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) :
    (baseChangeCongrRingHom h N).toLinearMap ∘ₗ baseChangeMap f φ =
      baseChangeMap g φ ∘ₗ (baseChangeCongrRingHom h M).toLinearMap := by
  subst h
  rfl

end RingHomCongr

/-- Naturality of `baseChangeAssoc` in `baseChangeMap` form. -/
lemma baseChangeAssoc_baseChangeMap_naturality (f : A →+* B) (g : B →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (φ : M →ₗ[A] N) :
    (baseChangeAssoc f g N).toLinearMap ∘ₗ baseChangeMap g (baseChangeMap f φ) =
      baseChangeMap (g.comp f) φ ∘ₗ (baseChangeAssoc f g M).toLinearMap :=
  (baseChangeAssoc_naturality f g φ).symm

/-- Naturality of `baseChangeAssocOfEq` with respect to a module map. -/
lemma baseChangeAssocOfEq_naturality
    (f : A →+* B) (g : B →+* C) {ρ : A →+* C} (h : g.comp f = ρ)
    {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) :
    letI : Algebra A B := f.toAlgebra
    letI : Algebra B C := g.toAlgebra
    letI : Algebra A C := ρ.toAlgebra
    (baseChangeAssocOfEq f g h N).toLinearMap.comp
        (baseChangeMap g (baseChangeMap f φ)) =
      (baseChangeMap ρ φ).comp (baseChangeAssocOfEq f g h M).toLinearMap := by
  subst ρ
  exact baseChangeAssoc_baseChangeMap_naturality f g φ

/-- Compare two ways of extending scalars around a commutative square of ring
homomorphisms. -/
noncomputable def baseChangeSquare (f : A →+* B) (f' : A →+* C)
    (g : B →+* D) (g' : C →+* D) (h : g.comp f = g'.comp f')
    (M : Type*) [AddCommGroup M] [Module A M] :
    baseChangeAlong g (baseChangeAlong f M) ≃ₗ[D]
      letI : Algebra C D := g'.toAlgebra
      D ⊗[C] baseChangeAlong f' M := by
  let e1 : baseChangeAlong g (baseChangeAlong f M) ≃ₗ[D]
      baseChangeAlong (g.comp f) M :=
    baseChangeAssoc f g M
  let e2 : baseChangeAlong (g.comp f) M ≃ₗ[D]
      baseChangeAlong (g'.comp f') M :=
    baseChangeCongrRingHom h M
  let e3 : (letI : Algebra C D := g'.toAlgebra
      D ⊗[C] baseChangeAlong f' M) ≃ₗ[D]
      baseChangeAlong (g'.comp f') M :=
    baseChangeAssoc f' g' M
  exact e1.trans (e2.trans e3.symm)

/-- Pure-tensor formula for `baseChangeSquare`. -/
@[simp]
theorem baseChangeSquare_tmul (f : A →+* B) (f' : A →+* C)
    (g : B →+* D) (g' : C →+* D) (h : g.comp f = g'.comp f')
    {M : Type*} [AddCommGroup M] [Module A M] (d : D) (b : B) (m : M) :
    baseChangeSquare f f' g g' h M
      ((letI : Algebra B D := g.toAlgebra
        letI : Algebra A B := f.toAlgebra
        d ⊗ₜ[B] (b ⊗ₜ[A] m))) =
      (letI : Algebra C D := g'.toAlgebra
       letI : Algebra A C := f'.toAlgebra
       letI : Algebra B D := g.toAlgebra
       (b • d) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] m)) := by
  simp [baseChangeSquare]

/-- Pure-tensor formula for `baseChangeSquare.symm`. -/
@[simp]
theorem baseChangeSquare_symm_tmul (f : A →+* B) (f' : A →+* C)
    (g : B →+* D) (g' : C →+* D) (h : g.comp f = g'.comp f')
    {M : Type*} [AddCommGroup M] [Module A M] (d : D) (c : C) (m : M) :
    (baseChangeSquare f f' g g' h M).symm
      ((letI : Algebra C D := g'.toAlgebra
        letI : Algebra A C := f'.toAlgebra
        d ⊗ₜ[C] (c ⊗ₜ[A] m))) =
      (letI : Algebra C D := g'.toAlgebra
       letI : Algebra B D := g.toAlgebra
       letI : Algebra A B := f.toAlgebra
       (c • d) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m)) := by
  let : Algebra C D := g'.toAlgebra
  let : Algebra A C := f'.toAlgebra
  rw [show d ⊗ₜ[C] (c ⊗ₜ[A] m) = (c • d) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] m) from by
    rw [smul_tmul, smul_tmul', smul_eq_mul, mul_one]]
  apply (baseChangeSquare f f' g g' h M).injective
  rw [LinearEquiv.apply_symm_apply, baseChangeSquare_tmul]
  let : Algebra B D := g.toAlgebra
  simp

/-- Naturality of `baseChangeSquare` with respect to maps of modules. -/
lemma baseChangeSquare_naturality (f : A →+* B) (f' : A →+* C)
    (g : B →+* D) (g' : C →+* D) (h : g.comp f = g'.comp f')
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (φ : M →ₗ[A] N) :
    (baseChangeSquare f f' g g' h N).toLinearMap ∘ₗ baseChangeMap g (baseChangeMap f φ) =
      baseChangeMap g' (baseChangeMap f' φ) ∘ₗ
        (baseChangeSquare f f' g g' h M).toLinearMap := by
  have nat1 := baseChangeAssoc_baseChangeMap_naturality f g φ
  have nat3 := baseChangeAssoc_baseChangeMap_naturality f' g' φ
  have nat2 := baseChangeCongrRingHom_naturality h φ
  have nat3' : (baseChangeAssoc f' g' N).symm.toLinearMap ∘ₗ
        baseChangeMap (g'.comp f') φ =
      baseChangeMap g' (baseChangeMap f' φ) ∘ₗ
        (baseChangeAssoc f' g' M).symm.toLinearMap := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_eq]
    have hn := LinearMap.congr_fun nat3 ((baseChangeAssoc f' g' M).symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at hn
    exact hn.symm
  apply LinearMap.ext; intro x
  have h1 := LinearMap.congr_fun nat1 x
  have h2 := LinearMap.congr_fun nat2 ((baseChangeAssoc f g M) x)
  have h3 := LinearMap.congr_fun nat3'
    ((baseChangeCongrRingHom h M) ((baseChangeAssoc f g M) x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2 h3 ⊢
  simp only [baseChangeSquare, LinearEquiv.trans_apply]
  rw [h1, h2, h3]

/-- Cancelling into the given algebra structures commutes with a further base change.
The outer composite `k` can be a chosen representative, as for a Čech face map. -/
lemma baseChangeAssocToAlgebra_trans [Algebra A C] [Algebra A D]
    (f : A →+* B) (g : B →+* C) (h : C →ₐ[A] D) {k : B →+* D}
    (hcomp : h.toRingHom.comp g = k) (hg : g.comp f = algebraMap A C)
    (hk : k.comp f = algebraMap A D) (M : Type*) [AddCommGroup M] [Module A M] :
    letI := h.toRingHom.toAlgebra
    letI : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq (fun a => (h.commutes a).symm)
    (LinearEquiv.baseChange C D _ _ (baseChangeAssocToAlgebra f g hg M)).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A C D D M) =
      (baseChangeAssocOfEq g h.toRingHom hcomp (baseChangeAlong f M)).trans
        (baseChangeAssocToAlgebra f k hk M) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := h.toRingHom.toAlgebra
  let := k.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun hg.symm)
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun hk.symm)
  have : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq (fun a => (h.commutes a).symm)
  have : IsScalarTower B C D := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun hcomp.symm)
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange_trans A B C D M

/-- Tetrahedron coherence: three levels of base change assoc compose consistently.

Given ring maps `f : A → B`, `g : B → C`, `h : C → D` and an `A`-module `M`,
the two natural ways to go from `D ⊗[C] (C ⊗[B] (B ⊗[A] M))` to `D ⊗[A] M`
(inner assoc first vs outer assoc first) are equal. -/
theorem baseChangeAssoc_tetrahedron (f : A →+* B) (g : B →+* C) (h : C →+* D)
    {M : Type*} [AddCommGroup M] [Module A M] :
    letI : Algebra A B := f.toAlgebra;
    letI : Algebra B C := g.toAlgebra;
    letI : Algebra C D := h.toAlgebra;
    letI : Algebra A C := (g.comp f).toAlgebra;
    letI : Algebra B D := (h.comp g).toAlgebra;
    letI : Algebra A D := (h.comp (g.comp f)).toAlgebra;
    (baseChangeAssoc (g.comp f) h M).toLinearMap ∘ₗ
      (LinearEquiv.baseChange C D (C ⊗[B] (B ⊗[A] M)) (C ⊗[A] M)
        (baseChangeAssoc f g M)).toLinearMap =
    (letI : Algebra A D := ((h.comp g).comp f).toAlgebra;
    (baseChangeAssoc f (h.comp g) M).toLinearMap ∘ₗ
      (baseChangeAssoc g h (B ⊗[A] M)).toLinearMap) := by
  let : Algebra A C := (g.comp f).toAlgebra
  let : Algebra A D := (h.comp (g.comp f)).toAlgebra
  let h' : C →ₐ[A] D := { h with commutes' := fun _ => rfl }
  exact congrArg LinearEquiv.toLinearMap (baseChangeAssocToAlgebra_trans f g h' rfl rfl rfl M)

/-- The commutative-square comparison for identity vertical maps is compatible
with the canonical identity scalar-extension equivalence. -/
lemma baseChangeSquare_id
    {A B : Type u} [CommRing A] [CommRing B]
    (π : A →+* B)
    (h : (RingHom.id B).comp π = π.comp (RingHom.id A))
    (M : Type u) [AddCommGroup M] [Module A M] :
    baseChangeMap π (TensorProduct.lid A M).toLinearMap ∘ₗ
        (baseChangeSquare π (RingHom.id A) (RingHom.id B) π h M).toLinearMap =
      (baseChangeIdLinearEquivOfEq rfl (baseChangeAlong π M)).toLinearMap := by
  refine baseChange_ext₂ π (RingHom.id B) (M := M) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeSquare_tmul,
    baseChangeMap_tmul, baseChangeIdLinearEquivOfEq_tmul, TensorProduct.lid_tmul, one_smul]

/-- Horizontal composition coherence for scalar extension around two
successive commutative squares. -/
lemma baseChangeSquare_comp
    {A B C D E F : Type u}
    [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [CommRing E] [CommRing F]
    (πA : A →+* B) (q₀ : A →+* C) (q₁ : B →+* D) (πC : C →+* D)
    (r₀ : C →+* E) (r₁ : D →+* F) (πE : E →+* F)
    (h₁ : q₁.comp πA = πC.comp q₀)
    (h₂ : r₁.comp πC = πE.comp r₀)
    (hcomp : (r₁.comp q₁).comp πA = πE.comp (r₀.comp q₀))
    (M : Type u) [AddCommGroup M] [Module A M] :
    baseChangeMap πE (baseChangeAssoc q₀ r₀ M).toLinearMap ∘ₗ
        (baseChangeSquare πC r₀ r₁ πE h₂ (baseChangeAlong q₀ M)).toLinearMap ∘ₗ
          baseChangeMap r₁ (baseChangeSquare πA q₀ q₁ πC h₁ M).toLinearMap =
      (baseChangeSquare πA (r₀.comp q₀) (r₁.comp q₁) πE hcomp M).toLinearMap ∘ₗ
        (baseChangeAssoc q₁ r₁ (baseChangeAlong πA M)).toLinearMap := by
  let := q₁.toAlgebra
  let := r₁.toAlgebra
  let := (r₁.comp q₁).toAlgebra
  let := r₀.toAlgebra
  refine baseChange_ext₃ πA q₁ r₁ (M := M) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap_tmul,
    baseChangeSquare_tmul, baseChangeAssoc_tmul, one_smul]

/-- The project identity-base-change equivalence has the same underlying map as
Mathlib's left tensor-unit equivalence. -/
lemma baseChangeIdLinearEquivOfEq_toLinearMap_eq_lid
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    (baseChangeIdLinearEquivOfEq rfl M).toLinearMap =
      (TensorProduct.lid R M).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r m
  exact baseChangeIdLinearEquivOfEq_tmul rfl M r m

/-- Associating scalar extension with identity extension on the right gives the
canonical identity-base-change equivalence. -/
lemma baseChangeAssocOfEq_right_id
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (h : (RingHom.id B).comp f = f)
    (M : Type u) [AddCommGroup M] [Module A M] :
    (baseChangeAssocOfEq f (RingHom.id B) h M).toLinearMap =
      (baseChangeIdLinearEquivOfEq rfl (baseChangeAlong f M)).toLinearMap := by
  refine baseChange_ext₂ f (RingHom.id B) (M := M) fun m => ?_
  simp only [LinearEquiv.coe_toLinearMap, baseChangeAssocOfEq_tmul,
    baseChangeIdLinearEquivOfEq_tmul, one_smul]

/-- Associating identity extension on the left with scalar extension gives base
change of the canonical identity-base-change equivalence. -/
lemma baseChangeAssocOfEq_left_id
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (h : f.comp (RingHom.id A) = f)
    (M : Type u) [AddCommGroup M] [Module A M] :
    (baseChangeAssocOfEq (RingHom.id A) f h M).toLinearMap =
      baseChangeMap f (baseChangeIdLinearEquivOfEq rfl M).toLinearMap := by
  let := f.toAlgebra
  refine baseChange_ext₂ (RingHom.id A) f (M := M) fun m => ?_
  simp only [LinearEquiv.coe_toLinearMap, baseChangeAssocOfEq_tmul, baseChangeMap_tmul,
    baseChangeIdLinearEquivOfEq_tmul, one_smul]

/-! ### Scalar extension on the coefficient factor -/

section AlongHom

variable (f : A →+* B) (g : B →+* C) {h : A →+* C} (hh : g.comp f = h)
variable (M : Type*) [AddCommGroup M] [Module A M]

/-- The `g`-semilinear map `b ⊗ m ↦ g b ⊗ m`. Using `hh` only to construct the
algebra homomorphism avoids transporting the tensor product along an equality. -/
noncomputable def baseChangeAlongHom (hh : g.comp f = h) (M : Type*) [AddCommGroup M]
    [Module A M] : baseChangeAlong f M →ₛₗ[g] baseChangeAlong h M := by
  letI := f.toAlgebra
  letI := h.toAlgebra
  let G : B →ₐ[A] C := { g with commutes' := RingHom.congr_fun hh }
  refine { toFun := G.toLinearMap.rTensor M, map_add' := map_add _, map_smul' := ?_ }
  intro b x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    simp only [smul_tmul', smul_eq_mul, rTensor_tmul, AlgHom.toLinearMap_apply, map_mul]
    rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp]
lemma baseChangeAlongHom_tmul (b : B) (m : M) :
    baseChangeAlongHom f g hh M (b ⊗ₜ[A,f] m) = g b ⊗ₜ[A,h] m := rfl

@[simp]
lemma baseChangeAlongHom_unit (m : M) :
    baseChangeAlongHom f g hh M (baseChangeUnit f m) = baseChangeUnit h m := by
  rw [baseChangeUnit_apply, baseChangeAlongHom_tmul, map_one, baseChangeUnit_apply]

variable {M} {N : Type*} [AddCommGroup N] [Module A N]

lemma baseChangeAlongHom_baseChangeMap (φ : M →ₗ[A] N) (x : baseChangeAlong f M) :
    baseChangeAlongHom f g hh N (baseChangeMap f φ x) =
      baseChangeMap h φ (baseChangeAlongHom f g hh M x) := by
  let := f.toAlgebra
  let := h.toAlgebra
  exact LinearMap.rTensor_baseChange ({ g with commutes' := RingHom.congr_fun hh } : B →ₐ[A] C) x φ

variable (M)

lemma baseChangeAlongHom_eq_rTensor
    (G : letI := f.toAlgebra; letI := h.toAlgebra; B →ₗ[A] C)
    (hG : ∀ b, G b = g b) (x : baseChangeAlong f M) :
    baseChangeAlongHom f g hh M x =
      (letI := f.toAlgebra; letI := h.toAlgebra; G.rTensor M x) := by
  let := f.toAlgebra
  let := h.toAlgebra
  let G' : B →ₐ[A] C := { g with commutes' := RingHom.congr_fun hh }
  have he : G = G'.toLinearMap := LinearMap.ext hG
  rw [he]
  rfl

@[simp]
lemma baseChangeAlongHom_id : baseChangeAlongHom f (RingHom.id B) rfl M = LinearMap.id := by
  apply baseChange_ext f
  intro m
  rw [baseChangeAlongHom_unit, LinearMap.id_apply]
  rfl

variable {M}

lemma baseChangeAlongHom_comp (k : C →+* D) (x : baseChangeAlong f M) :
    baseChangeAlongHom (g.comp f) k rfl M (baseChangeAlongHom f g rfl M x) =
      baseChangeAlongHom f (k.comp g) rfl M x := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  let := (k.comp (g.comp f)).toAlgebra
  let G : B →ₐ[A] C := { g with commutes' := fun _ => rfl }
  let K : C →ₐ[A] D := { k with commutes' := fun _ => rfl }
  exact LinearMap.congr_fun (LinearMap.rTensor_comp M K.toLinearMap G.toLinearMap).symm x

/-- Extending the coefficient factor amounts to inserting a unit and reassociating. -/
lemma baseChangeAlongHom_eq_assoc (x : baseChangeAlong f M) :
    baseChangeAlongHom f g rfl M x = baseChangeAssoc f g M (baseChangeUnit g x) := by
  suffices baseChangeAlongHom f g rfl M =
      (baseChangeAssoc f g M).toLinearMap.comp (baseChangeUnit g) from
    LinearMap.congr_fun this x
  apply baseChange_ext f
  intro m
  let := g.toAlgebra
  rw [baseChangeAlongHom_unit, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    baseChangeUnit_apply, baseChangeUnit_apply, baseChangeUnit_apply, baseChangeAssoc_tmul,
    one_smul]

end AlongHom

/-- A ring retraction makes the unit of scalar extension injective on every module. -/
lemma baseChangeUnit_injective_of_comp_eq_id {f : A →+* B} {r : B →+* A}
    (hr : r.comp f = RingHom.id A) (M : Type*) [AddCommGroup M] [Module A M] :
    Function.Injective (baseChangeUnit (M := M) f) := by
  refine Function.LeftInverse.injective
    (g := baseChangeIdLinearEquivOfEq rfl M ∘ baseChangeAlongHom f r hr M) ?_
  intro m
  rw [Function.comp_apply, baseChangeAlongHom_unit, baseChangeUnit_apply,
    baseChangeIdLinearEquivOfEq_tmul, one_smul]

/-- Scalar extension along a split injection is injective, without flatness. -/
lemma baseChangeAlongHom_injective_of_comp_eq_id (f : A →+* B) {g : B →+* C} {h : A →+* C}
    (hh : g.comp f = h) {r : C →+* B} (hr : r.comp g = RingHom.id B)
    (M : Type*) [AddCommGroup M] [Module A M] :
    Function.Injective (baseChangeAlongHom f g hh M) := by
  subst h
  intro x y hxy
  rw [baseChangeAlongHom_eq_assoc, baseChangeAlongHom_eq_assoc] at hxy
  exact baseChangeUnit_injective_of_comp_eq_id hr (baseChangeAlong f M)
    ((baseChangeAssoc f g M).injective hxy)

end BaseChange

end Novikov.LinearAlgebra
