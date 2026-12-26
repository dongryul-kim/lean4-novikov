module

public import Novikov.LinearAlgebra.BaseChange
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Iterated scalar extension

`baseChangeAssocToAlgebra` cancels an intermediate extension into a given algebra.
`baseChangeAssocOfEq` and `baseChangeAssoc` specialize this to a chosen or literal composite.
`baseChange_ext₂` and `baseChange_ext₃` reduce comparisons to the original generators.
-/

@[expose] public section

open TensorProduct
open scoped ChangeOfRings

namespace Novikov.LinearAlgebra

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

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
  let : Module S (baseChangeAlong (algebraMap R S) M) :=
    letI := (algebraMap R S).toAlgebra; inferInstance
  let : Module S (baseChangeAlong (algebraMap R S) N) :=
    letI := (algebraMap R S).toAlgebra; inferInstance
  suffices f.baseChange S ∘ₗ (baseChangeAlongAlgebraMapEquiv R S M).toLinearMap =
      (baseChangeAlongAlgebraMapEquiv R S N).toLinearMap ∘ₗ baseChangeMap (algebraMap R S) f from
    LinearMap.congr_fun this x
  refine baseChange_ext (algebraMap R S) fun m => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap_tmul,
    baseChangeUnit_apply, baseChangeAlongAlgebraMapEquiv_tmul, LinearMap.baseChange_tmul]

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

@[simp]
lemma baseChangeAssoc_unit (f : A →+* B) (g : B →+* C)
    {M : Type*} [AddCommGroup M] [Module A M] (m : M) :
    baseChangeAssoc f g M (baseChangeUnit g (baseChangeUnit f m)) =
      baseChangeUnit (g.comp f) m := by
  let := g.toAlgebra
  rw [baseChangeUnit_apply, baseChangeUnit_apply, baseChangeAssoc_tmul, one_smul]
  rfl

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

/-- Semilinear maps out of two successive scalar extensions are determined by the
images of `1 ⊗ (1 ⊗ m)`. The two algebra structures need not be part of a tower. -/
lemma baseChange_ext₂_of_algebra {A R S T M N : Type*} [CommSemiring A] [CommSemiring R]
    [Semiring S] [Semiring T] [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module T N]
    [Algebra A R] [Algebra R S] {σ : S →+* T}
    {u v : (S ⊗[R] (R ⊗[A] M)) →ₛₗ[σ] N}
    (h : ∀ m : M, u (1 ⊗ₜ[R] (1 ⊗ₜ[A] m)) = v (1 ⊗ₜ[R] (1 ⊗ₜ[A] m))) : u = v := by
  have he := congrArg (fun p : Submodule A M => (p.baseChange R).baseChange S)
    (Submodule.span_univ (R := A) (M := M))
  simp only [Submodule.baseChange_top, Submodule.baseChange_span] at he
  refine LinearMap.ext_on he ?_
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
  exact h x

/-- Extensionality for two scalar extensions along explicit ring maps. -/
lemma baseChange_ext₂ (f : A →+* B) (g : B →+* C)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
    {u v : baseChangeAlong g (baseChangeAlong f M) →ₗ[C] N}
    (h : ∀ m : M, u ((1 : C) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[A,f] m)) =
      v ((1 : C) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[A,f] m))) :
    u = v := by
  let := f.toAlgebra
  let := g.toAlgebra
  exact baseChange_ext₂_of_algebra (A := A) (R := B) (S := C) (M := M) h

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

end Novikov.LinearAlgebra
