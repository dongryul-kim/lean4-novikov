module

public import Mathlib.RingTheory.Flat.Basic

/-!
# Equalizers and flat base change

Generic helpers for transporting an equalizer whose incoming map is an algebra
map through tensoring with a flat module, including the fixed-point case of an
algebra endomorphism.
-/

public section

open TensorProduct

namespace Novikov.Miscellany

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
  have hExact := Module.Flat.rTensor_exact (R := R) N hexact
  rcases (hExact x).mp h with ⟨z, hz⟩
  refine ⟨(TensorProduct.lid R N) z, ?_⟩
  rw [← hz]
  clear hz h
  induction z using TensorProduct.inductionOn with
  | tmul r n =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      change (algebraMap R S r) ⊗ₜ[R] n = (1 : S) ⊗ₜ[R] (r • n)
      rw [TensorProduct.tmul_smul]
      congr 1
      rw [Algebra.smul_def, mul_one]
  | add a b ha hb =>
      simp only [map_add, ha, hb, TensorProduct.tmul_add]

/-- If `Algebra.linearMap R S` followed by `id - F` is exact and `N` is flat,
then every element of `S ⊗[R] N` fixed by `F ⊗ id` is a pure tensor `1 ⊗ n`. -/
theorem module_frobenius_equalizer_oneTmul
    (F : S →ₗ[R] S)
    (hexact : Function.Exact
      (Algebra.linearMap R S) ((LinearMap.id : S →ₗ[R] S) - F))
    (N : Type*) [AddCommGroup N] [Module R N] [Module.Flat R N]
    (x : S ⊗[R] N) (h : F.rTensor N x = x) :
    ∃ n : N, x = (1 : S) ⊗ₜ[R] n := by
  refine module_equalizer_oneTmul_of_exact
    ((LinearMap.id : S →ₗ[R] S) - F) hexact N x ?_
  rw [LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.rTensor_id,
    LinearMap.id_coe, id_eq, h, sub_self]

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

end Novikov.Miscellany
