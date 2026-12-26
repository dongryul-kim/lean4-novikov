module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Descent along a split scalar extension

Finiteness and projectivity descend independently if the algebra map admits a linear
retraction. Neither result requires flatness of the algebra.
-/

public section

open TensorProduct

namespace Novikov.LinearAlgebra

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable (σ : B →ₗ[A] A) (hσ : σ 1 = 1)

/-- Apply the retraction to the coefficient factor. -/
private def retract (M : Type*) [AddCommGroup M] [Module A M] : B ⊗[A] M →ₗ[A] M :=
  (TensorProduct.lid A M).toLinearMap.comp (σ.rTensor M)

private lemma retract_naturality (f : M →ₗ[A] N) :
    f.comp (retract σ M) = (retract σ N).comp ((f.baseChange B).restrictScalars A) := by
  apply TensorProduct.ext'
  intro b m
  simp [retract]

include hσ

/-- A split extension of scalars reflects surjectivity of linear maps. -/
lemma surjective_of_split_baseChange (f : M →ₗ[A] N)
    (hf : Function.Surjective (f.baseChange B)) : Function.Surjective f := by
  intro y
  obtain ⟨x, hx⟩ := hf ((1 : B) ⊗ₜ[A] y)
  refine ⟨retract σ M x, ?_⟩
  rw [← LinearMap.comp_apply, retract_naturality, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, hx]
  simp [retract, hσ]

/-- Finiteness descends along an algebra map admitting a linear retraction. -/
lemma finite_of_split_baseChange [Module.Finite B (B ⊗[A] M)] : Module.Finite A M := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := B) (M := B ⊗[A] M)
  obtain ⟨P, hP, hs⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (Set.range g) (Set.finite_range _)
  have ht : P.baseChange B = ⊤ := eq_top_iff.mpr (hg ▸ Submodule.span_le.mpr hs)
  exact Module.Finite.of_surjective P.subtype
    (surjective_of_split_baseChange σ hσ _ (LinearMap.range_eq_top.mp ht))

/-- Projectivity descends along an algebra map admitting a linear retraction. -/
lemma projective_of_split_baseChange [Module.Projective B (B ⊗[A] M)] :
    Module.Projective A M := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (f.baseChange B) LinearMap.id
    (LinearMap.baseChange_surjective B hf)
  refine ⟨retract σ _ ∘ₗ s.restrictScalars A ∘ₗ TensorProduct.mk A B M 1, ?_⟩
  ext m
  rw [← LinearMap.comp_assoc, retract_naturality]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply]
  rw [← LinearMap.comp_apply (f.baseChange B), hs]
  simp [retract, hσ]

/-- Finite projectivity descends along a split scalar extension. -/
lemma finite_projective_of_split_baseChange [Module.Finite B (B ⊗[A] M)]
    [Module.Projective B (B ⊗[A] M)] : Module.Finite A M ∧ Module.Projective A M :=
  ⟨finite_of_split_baseChange σ hσ, projective_of_split_baseChange σ hσ⟩

end Novikov.LinearAlgebra
