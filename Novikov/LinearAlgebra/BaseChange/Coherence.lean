module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (units and maps)
public import Novikov.LinearAlgebra.BaseChange.Assoc
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Coherence of scalar extension

Commutative squares induce natural comparison isomorphisms. These respect identity
maps and pasting of squares, and reassociation satisfies tetrahedron coherence.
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

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- Compare two ways of extending scalars around a commutative square of ring
homomorphisms. -/
noncomputable def baseChangeSquare (f : A →+* B) (f' : A →+* C)
    (g : B →+* D) (g' : C →+* D) (h : g.comp f = g'.comp f')
    (M : Type*) [AddCommGroup M] [Module A M] :
    baseChangeAlong g (baseChangeAlong f M) ≃ₗ[D] baseChangeAlong g' (baseChangeAlong f' M) :=
  (baseChangeAssocOfEq f g h M).trans (baseChangeAssoc f' g' M).symm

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

/-- Reversing a commutative square inverts its scalar-extension comparison. -/
lemma baseChangeSquare_symm (f : A →+* B) (f' : A →+* C) (g : B →+* D) (g' : C →+* D)
    (h : g.comp f = g'.comp f') (M : Type*) [AddCommGroup M] [Module A M] :
    (baseChangeSquare f f' g g' h M).symm = baseChangeSquare f' f g' g h.symm M := by
  apply LinearEquiv.toLinearMap_injective
  refine baseChange_ext₂ f' g' (M := M) fun m => ?_
  simp only [LinearEquiv.coe_toLinearMap, baseChangeSquare_symm_tmul, baseChangeSquare_tmul]

/-- Naturality of `baseChangeSquare` with respect to maps of modules. -/
lemma baseChangeSquare_naturality (f : A →+* B) (f' : A →+* C)
    (g : B →+* D) (g' : C →+* D) (h : g.comp f = g'.comp f')
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (φ : M →ₗ[A] N) :
    (baseChangeSquare f f' g g' h N).toLinearMap ∘ₗ baseChangeMap g (baseChangeMap f φ) =
      baseChangeMap g' (baseChangeMap f' φ) ∘ₗ
        (baseChangeSquare f f' g g' h M).toLinearMap := by
  refine baseChange_ext₂ f g (M := M) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap_tmul,
    baseChangeSquare_tmul]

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
    (π : A →+* B)
    (h : (RingHom.id B).comp π = π.comp (RingHom.id A))
    (M : Type*) [AddCommGroup M] [Module A M] :
    baseChangeMap π (TensorProduct.lid A M).toLinearMap ∘ₗ
        (baseChangeSquare π (RingHom.id A) (RingHom.id B) π h M).toLinearMap =
      (baseChangeIdLinearEquivOfEq rfl (baseChangeAlong π M)).toLinearMap := by
  refine baseChange_ext₂ π (RingHom.id B) (M := M) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeSquare_tmul,
    baseChangeMap_tmul, baseChangeIdLinearEquivOfEq_tmul, TensorProduct.lid_tmul, one_smul]

/-- Horizontal composition coherence for scalar extension around two
successive commutative squares. -/
lemma baseChangeSquare_comp
    {E F : Type*} [CommRing E] [CommRing F]
    (πA : A →+* B) (q₀ : A →+* C) (q₁ : B →+* D) (πC : C →+* D)
    (r₀ : C →+* E) (r₁ : D →+* F) (πE : E →+* F)
    (h₁ : q₁.comp πA = πC.comp q₀)
    (h₂ : r₁.comp πC = πE.comp r₀)
    (hcomp : (r₁.comp q₁).comp πA = πE.comp (r₀.comp q₀))
    (M : Type*) [AddCommGroup M] [Module A M] :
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
    (f : A →+* B) (h : (RingHom.id B).comp f = f)
    (M : Type*) [AddCommGroup M] [Module A M] :
    (baseChangeAssocOfEq f (RingHom.id B) h M).toLinearMap =
      (baseChangeIdLinearEquivOfEq rfl (baseChangeAlong f M)).toLinearMap := by
  refine baseChange_ext₂ f (RingHom.id B) (M := M) fun m => ?_
  simp only [LinearEquiv.coe_toLinearMap, baseChangeAssocOfEq_tmul,
    baseChangeIdLinearEquivOfEq_tmul, one_smul]

/-- Associating identity extension on the left with scalar extension gives base
change of the canonical identity-base-change equivalence. -/
lemma baseChangeAssocOfEq_left_id
    (f : A →+* B) (h : f.comp (RingHom.id A) = f)
    (M : Type*) [AddCommGroup M] [Module A M] :
    (baseChangeAssocOfEq (RingHom.id A) f h M).toLinearMap =
      baseChangeMap f (baseChangeIdLinearEquivOfEq rfl M).toLinearMap := by
  let := f.toAlgebra
  refine baseChange_ext₂ (RingHom.id A) f (M := M) fun m => ?_
  simp only [LinearEquiv.coe_toLinearMap, baseChangeAssocOfEq_tmul, baseChangeMap_tmul,
    baseChangeIdLinearEquivOfEq_tmul, one_smul]

end Novikov.LinearAlgebra
