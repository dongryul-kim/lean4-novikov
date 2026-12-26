module

public import Novikov.LinearAlgebra.BaseChange
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite projective coordinates under scalar extension

A splitting of a finite free presentation yields a finite family of generators and
coordinate functionals. The reconstruction formula survives arbitrary scalar extension;
the coordinates need not be independent.
-/

@[expose] public section

open TensorProduct

namespace Novikov.LinearAlgebra

variable {A B M : Type*} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]

/-- Extend a functional along an explicit ring homomorphism. -/
noncomputable def baseChangeDual (f : A →+* B) (l : Module.Dual A M) :
    Module.Dual B (baseChangeAlong f M) :=
  let := f.toAlgebra
  Module.Dual.baseChange B l

@[simp]
lemma baseChangeDual_unit (f : A →+* B) (l : Module.Dual A M) (x : M) :
    baseChangeDual f l (baseChangeUnit f x) = f (l x) := by
  change f (l x) * 1 = _
  exact mul_one _

/-- A finite dual system for a finite projective module. -/
theorem exists_sum_dual_smul (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] :
    ∃ (n : ℕ) (b : Fin n → M) (l : Fin n → Module.Dual A M), ∀ x, x = ∑ j, l j x • b j := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨n, fun i => p (fun j => if i = j then 1 else 0),
    fun i => (LinearMap.proj i).comp s, fun x => ?_⟩
  exact (LinearMap.congr_fun hs x).symm.trans (LinearMap.pi_apply_eq_sum_univ p (s x))

/-- Base change preserves the reconstruction formula for a finite dual system. -/
lemma eq_sum_baseChangeDual_smul {J : Type*} [Fintype J] (f : A →+* B)
    (b : J → M) (l : J → Module.Dual A M) (h : ∀ x, x = ∑ j, l j x • b j)
    (x : baseChangeAlong f M) :
    x = ∑ j, baseChangeDual f (l j) x • baseChangeUnit f (b j) := by
  let := f.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | tmul s x =>
    rw [tmul_eq_smul_one_tmul]
    change s • baseChangeUnit f x =
      ∑ j, baseChangeDual f (l j) (s • baseChangeUnit f x) • baseChangeUnit f (b j)
    simp only [map_smul, baseChangeDual_unit, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    exact congrArg (s • ·)
      (by simpa only [map_sum, map_smulₛₗ] using congrArg (baseChangeUnit f) (h x))

/-- A jointly injective family of ring maps detects equality in every projective module. -/
theorem eq_of_forall_baseChangeUnit_eq {I : Type*} {S : I → Type*} [∀ i, CommRing (S i)]
    [Module.Projective A M] (f : ∀ i, A →+* S i) (hf : Function.Injective (RingHom.pi f))
    {x y : M} (h : ∀ i, baseChangeUnit (f i) x = baseChangeUnit (f i) y) : x = y := by
  by_contra hne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero A (sub_ne_zero.mpr hne)
  apply hl
  rw [map_sub, sub_eq_zero]
  apply hf
  funext i
  change f i (l x) = f i (l y)
  simpa only [baseChangeDual_unit] using congrArg (baseChangeDual (f i) l) (h i)

end Novikov.LinearAlgebra
