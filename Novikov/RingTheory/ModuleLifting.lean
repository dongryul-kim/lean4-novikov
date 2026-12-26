module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit scalar extension)
public import Novikov.LinearAlgebra.Projective -- shake: keep (finite projective modules)
public import Novikov.LinearAlgebra.Projective.BaseChange
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.CategoryTheory.Iso
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Reduction and lifting of projective modules

For a surjection `q : A →+* B` with kernel `I`, reduction of `M` has kernel `I • ⊤`.
Thus a map vanishing after reduction sends `M` into `I` times its target. Two such maps
compose to zero if `I ^ 2 = ⊥`; an endomorphism of this kind is nilpotent if `I` is.

* `baseChangeMap_surjective_of_projective` lifts maps without any condition on `I`.
* `bijective_of_baseChangeMap_bijective` reflects bijectivity for a projective target
  and nilpotent `I`. In particular, equivalences between projective modules lift.
* `FiniteProjectiveModule.exists_lift_of_isNilpotent_ker` lifts finite projective modules
  by lifting an idempotent on a finite free module.
-/

@[expose] public section

open CategoryTheory LinearMap TensorProduct

namespace Novikov

open LinearAlgebra

universe u

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

namespace RingTheory

/-! ## Reduction along a surjection -/

/-- The `A`-linear form of `baseChangeUnit q`, using the action induced by `q`. -/
noncomputable def reductionMap (q : A →+* B) (M : Type*) [AddCommGroup M] [Module A M] :
    M →ₗ[A] baseChangeAlong q M :=
  letI := q.toAlgebra
  TensorProduct.mk A B M 1

open scoped ChangeOfRings in
@[simp]
theorem reductionMap_apply (q : A →+* B) (m : M) :
    reductionMap q M m = (1 : B) ⊗ₜ[A,q] m := rfl

/-- The canonical map to a base change along a surjective ring map is surjective. -/
theorem reductionMap_surjective (q : A →+* B) (hq : Function.Surjective q) :
    Function.Surjective (reductionMap q M) := by
  let := q.toAlgebra
  exact TensorProduct.mk_surjective A M B hq

/-- Tensoring `ker q → A → B` with `M` identifies the kernel of reduction with `(ker q) M`. -/
theorem reductionMap_ker (q : A →+* B) (hq : Function.Surjective q) :
    LinearMap.ker (reductionMap q M) = RingHom.ker q • (⊤ : Submodule A M) := by
  let := q.toAlgebra
  have h := rTensor_exact M (LinearMap.exact_subtype_ker_map (Algebra.linearMap A B)) hq
  have he : reductionMap q M = ((Algebra.linearMap A B).rTensor M).comp
      (TensorProduct.lid A M).symm.toLinearMap := by
    ext m
    simp [reductionMap]
  rw [he, LinearMap.ker_comp, h.linearMap_ker_eq, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.symm_symm, Submodule.map_range_rTensor_subtype_lid]
  rfl

/-- Reduction kills a map exactly when its image lies in the kernel ideal times the target. -/
theorem baseChangeMap_eq_zero_iff (q : A →+* B) (hq : Function.Surjective q) (u : M →ₗ[A] N) :
    baseChangeMap q u = 0 ↔ u.range ≤ RingHom.ker q • (⊤ : Submodule A N) := by
  rw [← reductionMap_ker q hq, LinearMap.range_le_ker_iff]
  exact ⟨fun h => LinearMap.ext fun m => LinearMap.congr_fun h (baseChangeUnit q m),
    fun h => baseChange_ext q fun m => LinearMap.congr_fun h m⟩

/-- Maps with projective source lift across any surjective scalar reduction. -/
theorem baseChangeMap_surjective_of_projective [Module.Projective A M]
    (q : A →+* B) (hq : Function.Surjective q) :
    Function.Surjective (baseChangeMap q :
      (M →ₗ[A] N) → (baseChangeAlong q M →ₗ[B] baseChangeAlong q N)) := by
  let := q.toAlgebra
  intro u
  obtain ⟨v, hv⟩ := Module.projective_lifting_property
    (reductionMap q N) ((u.restrictScalars A).comp (reductionMap q M))
    (reductionMap_surjective q hq)
  exact ⟨v, baseChange_ext q fun m => LinearMap.congr_fun hv m⟩

/-! ## Maps vanishing after reduction -/

private lemma range_comp_le_smul {L : Type*} [AddCommGroup L] [Module A L]
    {I J : Ideal A} {u : M →ₗ[A] N} {v : L →ₗ[A] M}
    (hu : u.range ≤ I • (⊤ : Submodule A N)) (hv : v.range ≤ J • (⊤ : Submodule A M)) :
    (u.comp v).range ≤ (J * I) • (⊤ : Submodule A N) := by
  rw [LinearMap.range_comp, Submodule.mul_smul]
  refine (Submodule.map_mono hv).trans ?_
  rw [Submodule.map_smul'', Submodule.map_top]
  exact Submodule.smul_mono le_rfl hu

/-- Over a square-zero extension, two maps vanishing after base change compose to zero. -/
theorem comp_eq_zero_of_baseChangeMap_eq_zero {L : Type*} [AddCommGroup L] [Module A L]
    (q : A →+* B) (hq : Function.Surjective q) (hq_sq : RingHom.ker q ^ 2 = ⊥)
    (u : M →ₗ[A] N) (v : L →ₗ[A] M) (hu : baseChangeMap q u = 0) (hv : baseChangeMap q v = 0) :
    u.comp v = 0 := by
  have h := range_comp_le_smul ((baseChangeMap_eq_zero_iff q hq u).mp hu)
    ((baseChangeMap_eq_zero_iff q hq v).mp hv)
  rwa [← pow_two, hq_sq, Submodule.bot_smul, LinearMap.range_le_bot_iff] at h

/-- An endomorphism vanishing modulo a nilpotent ideal is nilpotent, with the same bound
on its nilpotence exponent as the ideal. No finiteness or projectivity is needed. -/
theorem isNilpotent_of_baseChangeMap_eq_zero (q : A →+* B) (hq : Function.Surjective q)
    (hK : IsNilpotent (RingHom.ker q)) (f : Module.End A M) (hf : baseChangeMap q f = 0) :
    IsNilpotent f := by
  have hf' := (baseChangeMap_eq_zero_iff q hq f).mp hf
  have h (n : ℕ) : (f ^ n).range ≤ RingHom.ker q ^ n • (⊤ : Submodule A M) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_eq_comp, pow_succ]
      exact range_comp_le_smul hf' ih
  obtain ⟨n, hn⟩ := hK
  refine ⟨n, (LinearMap.range_le_bot_iff _).mp ?_⟩
  simpa only [hn, Ideal.zero_eq_bot, Submodule.bot_smul] using h n

/-! ## Lifting equivalences -/

private theorem isUnit_of_baseChangeMap_eq_one (q : A →+* B) (hq : Function.Surjective q)
    (hK : IsNilpotent (RingHom.ker q)) (a : Module.End A M) (ha : baseChangeMap q a = 1) :
    IsUnit a := by
  let := q.toAlgebra
  have h : baseChangeMap q (a - 1) = 0 := by
    change Module.End.baseChangeHom A B M (a - 1) = 0
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr ha
  simpa only [sub_add_cancel] using
    (isNilpotent_of_baseChangeMap_eq_zero q hq hK (a - 1) h).isUnit_add_one

/-- Reduction modulo a nilpotent ideal reflects bijectivity for maps into a projective
module. Only the inverse of the reduced map needs to be lifted. -/
theorem bijective_of_baseChangeMap_bijective [Module.Projective A N]
    (q : A →+* B) (hq : Function.Surjective q) (hK : IsNilpotent (RingHom.ker q))
    (f : M →ₗ[A] N) (hf : Function.Bijective (baseChangeMap q f)) : Function.Bijective f := by
  let e := LinearEquiv.ofBijective _ hf
  obtain ⟨g, hg⟩ := baseChangeMap_surjective_of_projective q hq e.symm.toLinearMap
  have hgf : Function.Bijective (g ∘ f) := by
    apply (Module.End.isUnit_iff (g.comp f)).mp
    apply isUnit_of_baseChangeMap_eq_one q hq hK
    rw [baseChangeMap_comp, hg]
    exact LinearMap.ext e.symm_apply_apply
  have hfg : Function.Bijective (f ∘ g) := by
    apply (Module.End.isUnit_iff (f.comp g)).mp
    apply isUnit_of_baseChangeMap_eq_one q hq hK
    rw [baseChangeMap_comp, hg]
    exact LinearMap.ext e.apply_symm_apply
  exact ⟨hgf.injective.of_comp, hfg.surjective.of_comp⟩

/-- An equivalence between reductions of projective modules lifts across a surjection
with nilpotent kernel. -/
theorem exists_linearEquiv_lift_of_isNilpotent_ker [Module.Projective A M] [Module.Projective A N]
    (q : A →+* B) (hq : Function.Surjective q) (hK : IsNilpotent (RingHom.ker q))
    (e : baseChangeAlong q M ≃ₗ[B] baseChangeAlong q N) :
    ∃ f : M ≃ₗ[A] N, baseChangeLinearEquiv q f = e := by
  obtain ⟨f, hf⟩ := baseChangeMap_surjective_of_projective q hq e.toLinearMap
  have h := bijective_of_baseChangeMap_bijective q hq hK f (hf.symm ▸ e.bijective)
  exact ⟨LinearEquiv.ofBijective f h, LinearEquiv.toLinearMap_injective hf⟩

/-- Equivalences lift modulo a square-zero ideal (first clause of Lemma 4.6). -/
theorem exists_linearEquiv_lift_of_quotient_sq [Module.Projective A M] [Module.Projective A N]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (e : baseChangeAlong (Ideal.Quotient.mk I) M ≃ₗ[A ⧸ I]
      baseChangeAlong (Ideal.Quotient.mk I) N) :
    ∃ f : M ≃ₗ[A] N, baseChangeLinearEquiv (Ideal.Quotient.mk I) f = e := by
  apply exists_linearEquiv_lift_of_isNilpotent_ker _ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact ⟨2, hI⟩

end RingTheory

namespace LinearAlgebra.FiniteProjectiveModule

open Novikov.RingTheory

/-- A finite projective module lifts across a surjection with nilpotent kernel. -/
theorem exists_lift_of_isNilpotent_ker {B : Type u} [CommRing B]
    (q : A →+* B) (hq : Function.Surjective q) (hK : IsNilpotent (RingHom.ker q))
    (Q : FiniteProjectiveModule.{u, u} B) :
    ∃ P : FiniteProjectiveModule.{u, u} A, Nonempty (P.baseChange q ≅ Q) := by
  let := q.toAlgebra
  -- Present Q as a summand of the reduction of a free A-module.
  obtain ⟨n, rBar, iBar, _, _, hri⟩ := Module.Finite.exists_comp_eq_id_of_projective B Q.M
  let κ := TensorProduct.piScalarRight A B B (Fin n)
  let r := rBar.comp κ.toLinearMap
  let i := κ.symm.toLinearMap.comp iBar
  have hri' : Function.LeftInverse r i := by
    intro x
    change rBar (κ (κ.symm (iBar x))) = x
    rw [κ.apply_symm_apply]
    exact LinearMap.congr_fun hri x
  -- Lift the projector, not the two maps separately.
  let ρ := (Module.End.baseChangeHom A B (Fin n → A)).toRingHom
  have hpBar : IsIdempotentElem (i.comp r) := by
    change (i.comp r).comp (i.comp r) = i.comp r
    exact LinearMap.ext fun x => congrArg i (hri' (r x))
  have hpBar_range : i.comp r ∈ ρ.range :=
    baseChangeMap_surjective_of_projective (M := Fin n → A) (N := Fin n → A) q hq _
  obtain ⟨p, hp, hpq⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent ρ
    (fun a ha => isNilpotent_of_baseChangeMap_eq_zero q hq hK a (RingHom.mem_ker.mp ha))
    _ hpBar_range hpBar
  have hsplit : p.rangeRestrict.comp p.range.subtype = LinearMap.id :=
    LinearMap.ext (hp.isProj_range p).codRestrict_apply_cod
  let P : FiniteProjectiveModule.{u, u} A :=
    { M := p.range
      instFinite := Module.Finite.of_surjective _ p.surjective_rangeRestrict
      instProjective := Module.Projective.of_split _ _ hsplit }
  -- The inclusion remains split after reduction, with image precisely the image of i.
  have hj : Function.Injective (baseChangeMap q p.range.subtype) := by
    apply LinearMap.injective_of_comp_eq_id _ (baseChangeMap q p.rangeRestrict)
    rw [← baseChangeMap_comp, hsplit, baseChangeMap_id]
  have he : (baseChangeMap q p.range.subtype).range = i.range := by
    change (p.range.subtype.baseChange B).range = i.range
    change p.baseChange B = i.comp r at hpq
    rw [range_baseChange, Submodule.range_subtype, ← range_baseChange, hpq,
      range_comp_of_range_eq_top _ (range_eq_top.mpr hri'.surjective)]
  let e := (LinearEquiv.ofInjective _ hj).trans ((LinearEquiv.ofEq _ _ he).trans
    (LinearEquiv.ofLeftInverse hri').symm)
  exact ⟨P, ⟨isoOfLinearEquiv B e⟩⟩

/-- Finite projective modules lift modulo a square-zero ideal (second clause of Lemma 4.6). -/
theorem exists_lift_of_quotient_sq (I : Ideal A) (hI : I ^ 2 = ⊥)
    (Q : FiniteProjectiveModule.{u, u} (A ⧸ I)) :
    ∃ P : FiniteProjectiveModule.{u, u} A, Nonempty (P.baseChange (Ideal.Quotient.mk I) ≅ Q) := by
  apply exists_lift_of_isNilpotent_ker _ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact ⟨2, hI⟩

end LinearAlgebra.FiniteProjectiveModule

end Novikov
