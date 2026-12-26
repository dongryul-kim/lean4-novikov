module

import Novikov.LinearAlgebra.SplitEmbedding
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.Topology.Algebra.Module.IsWeak
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The module topology on projective modules

On a finite projective module the module topology is the weak topology induced by
its algebraic dual. The unit of base change along a closed embedding of semirings is a
closed embedding for this topology. Over a Hausdorff semiring, projectivity alone suffices
for the module topology to be Hausdorff.
-/

public section

open TensorProduct
open Novikov.LinearAlgebra.SplitEmbedding

namespace Novikov.Topology

/-- A topological module has the module topology if it admits a continuous linear
inclusion into a module with the module topology and a linear retraction. -/
lemma isModuleTopology_of_split {R M N : Type*} [Semiring R] [TopologicalSpace R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul R M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] [IsModuleTopology R N]
    (i : M →ₗ[R] N) (p : N →ₗ[R] M) (hp : Function.LeftInverse p i) (hi : Continuous i) :
    IsModuleTopology R M := by
  have hp' : @Continuous _ _ _ (moduleTopology R M) p := by
    let := moduleTopology R M
    have := ModuleTopology.continuousAdd R M
    exact IsModuleTopology.continuous_of_linearMap p
  apply IsModuleTopology.of_continuous_id
  rw [← hp.id]
  exact @Continuous.comp _ _ _ _ _ (moduleTopology R M) _ _ hp' hi

variable (R M : Type*) [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [Module.Projective R M]

/-- The algebraic dual separates points of a projective module, even without finiteness. -/
lemma t2Space_of_projective [T2Space R] [IsModuleTopology R M] : T2Space M := by
  apply T2Space.of_injective_continuous (f := fun m : M => fun φ : Module.Dual R M => φ m)
  · exact fun _ _ h => Module.eval_apply_injective R (LinearMap.ext (congrFun h))
  · exact continuous_pi fun φ => IsModuleTopology.continuous_of_linearMap φ

/-- To recognize the module topology on a finite projective topological module, it
suffices to check continuity of its linear functionals. -/
lemma isModuleTopology_of_continuous_dual [Module.Finite R M] [ContinuousAdd M]
    [ContinuousSMul R M] (h : ∀ φ : Module.Dual R M, Continuous φ) : IsModuleTopology R M := by
  obtain ⟨n, p, i, _, _, hp⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact isModuleTopology_of_split i p (fun m => LinearMap.congr_fun hp m)
    (continuous_pi fun j => h ((LinearMap.proj j).comp i))

/-- On finite projective modules, the module topology is precisely the weak topology
induced by the algebraic dual. -/
lemma isWeak_of_finite_projective [Module.Finite R M] [IsModuleTopology R M] :
    (Module.Dual.eval R M).IsWeak := by
  constructor
  rw [eq_moduleTopology R M]
  let B := Module.Dual.eval R M
  let t := TopologicalSpace.induced (fun m φ => B m φ) Pi.topologicalSpace
  let : TopologicalSpace M := t
  have : B.IsWeak := ⟨rfl⟩
  have := LinearMap.IsWeak.continuousAdd B
  have := LinearMap.IsWeak.continuousSMul B
  have := isModuleTopology_of_continuous_dual R M (LinearMap.IsWeak.continuous_eval B)
  exact (eq_moduleTopology R M).symm

/-- A retract of a closed embedding is a closed embedding. The sections must be
embeddings, but their ranges need not be closed. -/
private lemma isClosedEmbedding_of_retract {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : X → Y} {g : X' → Y'} {i : X → X'} {j : Y → Y'} {p : X' → X} {q : Y' → Y}
    (hg : Topology.IsClosedEmbedding g) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) (hq : Function.LeftInverse q j)
    (hs : ∀ x, j (f x) = g (i x)) (hr : ∀ x, f (p x) = q (g x)) :
    Topology.IsClosedEmbedding f := by
  refine ⟨hj.of_comp_iff.mp ?_, ?_⟩
  · rw [show j ∘ f = g ∘ i from funext hs]
    exact hg.isEmbedding.comp hi
  · have he : Set.range f = j ⁻¹' Set.range g := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨i x, (hs x).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨p x, (hr x).trans ((congrArg q hx).trans (hq y))⟩
    rw [he]
    exact hg.isClosed_range.preimage hj.continuous

/-- Base change of a finite projective module along a closed embedding of semirings
embeds the original module as a closed subspace. -/
lemma isClosedEmbedding_baseChange {S R : Type*} [CommSemiring S]
    [TopologicalSpace S] [IsTopologicalSemiring S]
    [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] [Algebra S R]
    (h : Topology.IsClosedEmbedding (algebraMap S R))
    (M : Type*) [AddCommMonoid M] [Module S M] [Module.Finite S M] [Module.Projective S M] :
    @Topology.IsClosedEmbedding M (R ⊗[S] M) (moduleTopology S M)
      (moduleTopology R (R ⊗[S] M)) (TensorProduct.mk S R M 1) := by
  let := moduleTopology S M
  let := moduleTopology R (R ⊗[S] M)
  have := ModuleTopology.continuousAdd S M
  have := ModuleTopology.continuousAdd R (R ⊗[S] M)
  obtain ⟨n, p, i, _, _, hp⟩ := Module.Finite.exists_comp_eq_id_of_projective S M
  have hpi : Function.LeftInverse p i := fun x => LinearMap.congr_fun hp x
  have hji := baseChangeFromCoord_leftInverse i p R hp
  have hg := Topology.IsClosedEmbedding.piMap (fun _ : Fin n => h)
  refine isClosedEmbedding_of_retract (p := p) hg
    (hpi.isEmbedding (IsModuleTopology.continuous_of_linearMap p)
      (IsModuleTopology.continuous_of_linearMap i))
    (hji.isEmbedding (IsModuleTopology.continuous_of_linearMap _)
      (IsModuleTopology.continuous_of_linearMap _)) hji ?_ ?_
  · intro x
    ext j
    simp [Algebra.smul_def]
  · exact fun v => (baseChangeFromCoord_algebraMap p R v).symm

end Novikov.Topology
