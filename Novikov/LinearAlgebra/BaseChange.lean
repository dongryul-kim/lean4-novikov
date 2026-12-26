module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Scalar extension along an explicit ring homomorphism

This file treats a single extension, its generators and the universal property.
For successive extensions see `BaseChange.Assoc`, for maps on the coefficient factor
see `BaseChange.AlongHom`, and for commutative squares see `BaseChange.Coherence`.

## Main declarations

* `baseChangeMap`, `baseChangeLinearEquiv`: extend maps and equivalences along a ring map.
* `baseChangeHomEquiv`: linearize a semilinear map along the specified ring map.
* `baseChangeUnit`, `baseChange_ext`: introduce and reason on generators.
* `baseChangeIdLinearEquivOfEq`: identity scalar-extension comparison.
* `baseChangeCongrRingHom`: comparison of base changes along equal ring maps.
-/

@[expose] public section

open LinearMap TensorProduct
open scoped ChangeOfRings

namespace Novikov.LinearAlgebra

variable {A B : Type*} [CommRing A] [CommRing B]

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

section Equivalences

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Extend a linear equivalence along the specified ring homomorphism. -/
noncomputable def baseChangeLinearEquiv (f : A →+* B) (e : M ≃ₗ[A] N) :
    baseChangeAlong f M ≃ₗ[B] baseChangeAlong f N :=
  letI := f.toAlgebra
  LinearEquiv.baseChange A B M N e

@[simp]
lemma baseChangeLinearEquiv_toLinearMap (f : A →+* B) (e : M ≃ₗ[A] N) :
    (baseChangeLinearEquiv f e).toLinearMap = baseChangeMap f e.toLinearMap := rfl

@[simp]
lemma baseChangeLinearEquiv_tmul (f : A →+* B) (e : M ≃ₗ[A] N) (b : B) (m : M) :
    baseChangeLinearEquiv f e (b ⊗ₜ[A,f] m) = b ⊗ₜ[A,f] e m := rfl

end Equivalences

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
  suffices (baseChangeIdLinearEquivOfEq rfl N).toLinearMap ∘ₗ baseChangeMap (RingHom.id R) φ =
      φ ∘ₗ (baseChangeIdLinearEquivOfEq rfl M).toLinearMap from LinearMap.congr_fun this x
  refine baseChange_ext (RingHom.id R) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap_tmul,
    baseChangeUnit_apply, baseChangeIdLinearEquivOfEq_tmul, one_smul]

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

end Novikov.LinearAlgebra
