module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Injectivity and equalizers under flat base change

Tensoring with a flat module preserves injectivity and linear fixed-point equalizers.
For an algebra map as the incoming arrow, the resulting image consists of the tensors
`1 ⊗ n`.
-/

public section

open TensorProduct

/-- If `R → S → T` is exact and `M` is flat, then `M → S ⊗ M → T ⊗ M` is exact,
where the first map sends `m` to `f 1 ⊗ m`. No injectivity of `f` is required. -/
lemma Module.Flat.rTensor_exact_mk {R S T : Type*} [CommRing R]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Flat R M]
    {f : R →ₗ[R] S} {g : S →ₗ[R] T} (h : Function.Exact f g) :
    Function.Exact (TensorProduct.mk R S M (f 1)) (g.rTensor M) :=
  (LinearEquiv.precomp_exact_iff_exact (e := (TensorProduct.lid R M).symm)).mpr
    (Module.Flat.rTensor_exact M h)

namespace Novikov.LinearAlgebra

section FaithfulBaseChange

/-- If `R → S` is injective and `M` is flat over `R`, then `m ↦ 1 ⊗ m` is
injective after base change to `S`. -/
lemma one_tmul_injective_of_injective
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hAlg : Function.Injective (algebraMap R S)) :
    Function.Injective (fun m : M => ((1 : S) ⊗ₜ[R] m : S ⊗[R] M)) := by
  have := (faithfulSMul_iff_algebraMap_injective R S).mpr hAlg
  exact Module.Flat.tensorProduct_mk_injective R M S

/-- Base change along an injective ring map reflects equality of linear maps
whose codomain is flat. -/
lemma linearMap_eq_of_baseChange_eq_of_injective
    {R S X Y : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module.Flat R Y]
    (hAlg : Function.Injective (algebraMap R S))
    {f g : X →ₗ[R] Y}
    (h : LinearMap.baseChange S f = LinearMap.baseChange S g) :
    f = g := by
  have := (faithfulSMul_iff_algebraMap_injective R S).mpr hAlg
  exact (LinearMap.baseChange_inj R X S).mp h

end FaithfulBaseChange

/-- An additive map with unique preimages on a subgroup identifies its source with
that subgroup. This also works for semilinear fixed points without a scalar action. -/
@[expose]
noncomputable def addEquivOfUniquePreimage {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (S : AddSubgroup Y) (hS : ∀ x, f x ∈ S) (hu : ∀ y ∈ S, ∃! x, f x = y) :
    X ≃+ S := by
  let g := f.codRestrict S hS
  refine AddEquiv.ofBijective g ((Function.bijective_iff_existsUnique g).mpr fun y => ?_)
  exact (existsUnique_congr fun x => (Subtype.ext_iff : g x = y ↔ f x = y.val)).mpr
    (hu y y.property)

/-- Tensoring with a flat module preserves the description of fixed points as an image.
The incoming map can be any linear map, not necessarily the unit of an algebra. -/
theorem rTensor_fixed_iff {R : Type*} [CommRing R] {U V : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (i : U →ₗ[R] V) (F : V →ₗ[R] V)
    (h : Function.Exact i (LinearMap.id - F : V →ₗ[R] V))
    (N : Type*) [AddCommGroup N] [Module R N] [Module.Flat R N] (x : V ⊗[R] N) :
    F.rTensor N x = x ↔ ∃ y, i.rTensor N y = x := by
  rw [← Set.mem_range, ← Module.Flat.rTensor_exact N h x, LinearMap.rTensor_sub,
    LinearMap.sub_apply, LinearMap.rTensor_id, LinearMap.id_apply, sub_eq_zero, eq_comm]

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If `Algebra.linearMap R S` followed by `δ` is exact and `N` is flat,
then every element of `S ⊗[R] N` killed by `δ ⊗ id` is a pure tensor
`1 ⊗ n`. -/
theorem module_equalizer_oneTmul_of_exact
    {T : Type*} [AddCommGroup T] [Module R T]
    (δ : S →ₗ[R] T)
    (hexact : Function.Exact (Algebra.linearMap R S) δ)
    (N : Type*) [AddCommGroup N] [Module R N] [Module.Flat R N]
    (x : S ⊗[R] N) (h : δ.rTensor N x = 0) :
    ∃ n : N, x = (1 : S) ⊗ₜ[R] n := by
  obtain ⟨n, rfl⟩ := (Module.Flat.rTensor_exact_mk N hexact x).mp h
  exact ⟨n, by rw [TensorProduct.mk_apply, Algebra.linearMap_apply, map_one]⟩

/-- If `Algebra.linearMap R S` followed by `id - F` is exact and `N` is flat,
then every element of `S ⊗[R] N` fixed by `F ⊗ id` is a pure tensor `1 ⊗ n`. -/
theorem module_frobenius_equalizer_oneTmul
    (F : S →ₗ[R] S)
    (hexact : Function.Exact
      (Algebra.linearMap R S) ((LinearMap.id : S →ₗ[R] S) - F))
    (N : Type*) [AddCommGroup N] [Module R N] [Module.Flat R N]
    (x : S ⊗[R] N) (h : F.rTensor N x = x) :
    ∃ n : N, x = (1 : S) ⊗ₜ[R] n := by
  apply module_equalizer_oneTmul_of_exact _ hexact N x
  rw [LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.rTensor_id, LinearMap.id_apply,
    h, sub_self]

/-- If `F` fixes exactly the image of `Algebra.linearMap R S`, then
`Algebra.linearMap R S` followed by `id - F` is exact. -/
lemma algebraMap_exact_id_sub (F : S →ₗ[R] S)
    (hF : ∀ y : R, F (algebraMap R S y) = algebraMap R S y)
    (hfix : ∀ x : S, F x = x → ∃ y : R, x = algebraMap R S y) :
    Function.Exact (Algebra.linearMap R S) ((LinearMap.id : S →ₗ[R] S) - F) := by
  intro x
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hfix x hx.symm
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    exact (hF y).symm

end Novikov.LinearAlgebra
