module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (generators)
public import Novikov.LinearAlgebra.BaseChange.Assoc
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Maps on the coefficient factor of a tensor product

`algebraTensorMap` uses given algebra structures. `baseChangeAlongHom` uses explicit ring
homomorphisms and records semilinearity over the coefficient map. A ring retraction gives
injectivity without any flatness assumption.
-/

@[expose] public section

open LinearMap TensorProduct
open scoped ChangeOfRings

namespace Novikov.LinearAlgebra

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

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

end Novikov.LinearAlgebra
