module

public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.IsWeak
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Canonical topologies on modules

The canonical topology on a module over a topological ring is the coarsest one
making every linear functional to the ground ring continuous. This file proves
its additive and scalar continuity properties and its compatibility with finite
products, linear equivalences, and injective scalar extension.

## Main declarations

* `canonicalTopology`: the topology detected by all linear functionals.
* `canonicalTopology_pi_eq`: the canonical topology on a finite free module is
  the product topology.
* `canonicalTopology_linearEquiv`: linear equivalences identify canonical
  topologies.
* `isClosedEmbedding_baseChange`: a closed coefficient embedding induces a
  closed embedding after scalar extension.
-/

@[expose] public section

namespace Novikov.Topology

open scoped _root_.Topology
open TopologicalSpace
open TensorProduct

variable (A M N : Type*) [CommRing A] [TopologicalSpace A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The canonical topology on an `A`-module `M` where `A` is a topological ring.
It is the coarsest topology making all `A`-linear maps `M → A` continuous. -/
@[reducible]
def canonicalTopology : TopologicalSpace M :=
  ⨅ (f : M →ₗ[A] A), TopologicalSpace.induced f ‹_›

/-- The canonical topology is the weak topology for evaluation against the algebraic dual. -/
private theorem canonicalTopology.isWeak :
    letI := canonicalTopology A M; (Module.Dual.eval A M).IsWeak := by
  let := canonicalTopology A M
  constructor
  rw [induced_to_pi]
  rfl

lemma canonicalTopology.continuous_linearMap (φ : M →ₗ[A] N) :
    @Continuous M N (canonicalTopology A M) (canonicalTopology A N) φ := by
  let := canonicalTopology A M
  let := canonicalTopology A N
  have := canonicalTopology.isWeak A M
  have := canonicalTopology.isWeak A N
  exact LinearMap.IsWeak.continuous_of_continuous_eval (Module.Dual.eval A N) fun f =>
    LinearMap.IsWeak.continuous_eval (Module.Dual.eval A M) (f.comp φ)

/-- Negation is continuous for the canonical topology on a module. -/
lemma canonicalTopology.continuousNeg :
    @ContinuousNeg M (canonicalTopology A M) _ := by
  let : TopologicalSpace M := canonicalTopology A M
  refine ⟨?_⟩
  rw [show (fun a : M => -a) = ⇑(-LinearMap.id : M →ₗ[A] M) by
    funext a
    simp]
  exact canonicalTopology.continuous_linearMap A M M (-LinearMap.id)

section WithTopologicalRing
variable [IsTopologicalRing A]

lemma canonicalTopology_self_eq :
    canonicalTopology A A = ‹TopologicalSpace A› := by
  apply le_antisymm
  · exact (iInf_le (fun f : A →ₗ[A] A => TopologicalSpace.induced f ‹_›)
      LinearMap.id).trans_eq induced_id
  · exact le_iInf fun f => continuous_iff_le_induced.mp
      (IsModuleTopology.continuous_of_linearMap f)

lemma canonicalTopology.continuousAdd : @ContinuousAdd M (canonicalTopology A M) _ := by
  let := canonicalTopology A M
  have := canonicalTopology.isWeak A M
  exact LinearMap.IsWeak.continuousAdd (Module.Dual.eval A M)

/-- The canonical topology makes a module into a topological additive group. -/
lemma canonicalTopology.isTopologicalAddGroup :
    @IsTopologicalAddGroup M (canonicalTopology A M) _ := by
  let := canonicalTopology A M
  have := canonicalTopology.isWeak A M
  exact LinearMap.IsWeak.isTopologicalAddGroup (Module.Dual.eval A M)

/-- A surjective linear map onto a projective module is open when both modules
carry their canonical topologies. -/
lemma canonicalTopology.isOpenMap_of_surjective_of_projective
    [Module.Projective A N] (q : M →ₗ[A] N) (hq : Function.Surjective q) :
    @IsOpenMap M N (canonicalTopology A M) (canonicalTopology A N) q := by
  let : TopologicalSpace M := canonicalTopology A M
  let : TopologicalSpace N := canonicalTopology A N
  let : IsTopologicalAddGroup M := canonicalTopology.isTopologicalAddGroup A M
  let : IsTopologicalAddGroup N := canonicalTopology.isTopologicalAddGroup A N
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  have hs_cont : Continuous s :=
    canonicalTopology.continuous_linearMap A N M s
  apply IsOpenMap.of_sections
  intro x
  let g : N → M := fun y => x + s (y - q x)
  refine ⟨g, ?_, ?_, ?_⟩
  · exact (continuous_const.add
      (hs_cont.comp (continuous_id.sub continuous_const))).continuousAt
  · simp [g]
  · intro y
    dsimp [g]
    rw [map_add, ← LinearMap.comp_apply, hs, LinearMap.id_apply]
    abel

lemma canonicalTopology.continuousSMul :
    @ContinuousSMul A M _ ‹TopologicalSpace A› (canonicalTopology A M) := by
  let := canonicalTopology A M
  have := canonicalTopology.isWeak A M
  exact LinearMap.IsWeak.continuousSMul (Module.Dual.eval A M)

lemma canonicalTopology_prod_eq :
    canonicalTopology A (M × N) =
    @TopologicalSpace.induced (M × N) M Prod.fst (canonicalTopology A M) ⊓
    @TopologicalSpace.induced (M × N) N Prod.snd (canonicalTopology A N) := by
  let := canonicalTopology A M
  let := canonicalTopology A N
  apply le_antisymm
  · exact le_inf (continuous_iff_le_induced.mp
      (canonicalTopology.continuous_linearMap A _ _ (LinearMap.fst A M N)))
      (continuous_iff_le_induced.mp
        (canonicalTopology.continuous_linearMap A _ _ (LinearMap.snd A M N)))
  refine le_iInf fun f => continuous_iff_le_induced.mp ?_
  have := canonicalTopology.isWeak A M
  have := canonicalTopology.isWeak A N
  have h₁ := LinearMap.IsWeak.continuous_eval (Module.Dual.eval A M) (f.comp (LinearMap.inl A M N))
  have h₂ := LinearMap.IsWeak.continuous_eval (Module.Dual.eval A N) (f.comp (LinearMap.inr A M N))
  convert (h₁.comp continuous_fst).add (h₂.comp continuous_snd) using 1
  funext p
  change f p = f (p.1, 0) + f (0, p.2)
  rw [← map_add]
  simp

lemma canonicalTopology_pi_eq (A : Type*) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (n : ℕ) :
    canonicalTopology A (Fin n → A) = Pi.topologicalSpace := by
  apply le_antisymm
  · unfold Pi.topologicalSpace
    apply le_iInf; intro i
    exact iInf_le (fun L : (Fin n → A) →ₗ[A] A => TopologicalSpace.induced L ‹_›) (LinearMap.proj i)
  · exact le_iInf fun L => continuous_iff_le_induced.mp L.continuous_on_pi

/-- The canonical topology is compatible with `R`-linear isomorphisms: if `φ : F ≃ₗ[R] G`,
then the canonical topology on `F` equals the topology induced by `φ` from the canonical
topology on `G`. -/
lemma canonicalTopology_linearEquiv {R F G : Type*} [CommRing R] [TopologicalSpace R]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    (φ : F ≃ₗ[R] G) :
    canonicalTopology R F =
      TopologicalSpace.induced (φ : F → G) (canonicalTopology R G) := by
  dsimp [canonicalTopology]
  rw [induced_iInf]
  simp_rw [induced_compose]
  exact (φ.dualMap.toEquiv.iInf_congr fun _ => rfl).symm

lemma isClosedEmbedding_baseChange {S R : Type*} [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra S R]
    (h_closed : Topology.IsClosedEmbedding (algebraMap S R))
    (M : Type*) [AddCommGroup M] [Module S M] [Module.Finite S M] [Module.Projective S M] :
    @Topology.IsClosedEmbedding M (TensorProduct S R M) (canonicalTopology S M)
      (canonicalTopology R (TensorProduct S R M)) (TensorProduct.mk S R M (1 : R)) := by
  have ⟨n, π, σ, _, _, h_split⟩ := Module.Finite.exists_comp_eq_id_of_projective S M
  let tM : TopologicalSpace M := canonicalTopology S M
  let tM_R : TopologicalSpace (TensorProduct S R M) := canonicalTopology R (TensorProduct S R M)
  let tFn_S : TopologicalSpace (Fin n → S) := canonicalTopology S (Fin n → S)
  let tFn_R : TopologicalSpace (Fin n → R) := canonicalTopology R (Fin n → R)
  let tFn_S_R : TopologicalSpace (TensorProduct S R (Fin n → S)) :=
    canonicalTopology R (TensorProduct S R (Fin n → S))
  have : @ContinuousAdd M tM _ := canonicalTopology.continuousAdd S M
  have : @ContinuousAdd (TensorProduct S R M) tM_R _ :=
    canonicalTopology.continuousAdd R (TensorProduct S R M)
  have : @ContinuousAdd (Fin n → S) tFn_S _ := canonicalTopology.continuousAdd S (Fin n → S)
  have : @ContinuousAdd (Fin n → R) tFn_R _ := canonicalTopology.continuousAdd R (Fin n → R)
  have : @ContinuousAdd (TensorProduct S R (Fin n → S)) tFn_S_R _ :=
    canonicalTopology.continuousAdd R (TensorProduct S R (Fin n → S))
  let f : M →ₗ[S] TensorProduct S R M := TensorProduct.mk S R M (1 : R)
  let f_free : (Fin n → S) →ₗ[S] TensorProduct S R (Fin n → S) :=
    TensorProduct.mk S R (Fin n → S) (1 : R)
  let g : (Fin n → S) → (Fin n → R) := fun v i => algebraMap S R (v i)
  have h_canon_S : tFn_S = Pi.topologicalSpace := canonicalTopology_pi_eq S n
  have h_canon_R : tFn_R = Pi.topologicalSpace := canonicalTopology_pi_eq R n
  have h_g_closed : @Topology.IsClosedEmbedding _ _ tFn_S tFn_R g := by
    rw [h_canon_S, h_canon_R]
    have h_piMap : g = Pi.map (fun (_ : Fin n) => (algebraMap S R : S → R)) := by ext v i; rfl
    rw [h_piMap]
    exact Topology.IsClosedEmbedding.piMap (fun _ => h_closed)
  let F_equiv : TensorProduct S R (Fin n → S) ≃ₗ[R] (Fin n → R) :=
    (Algebra.TensorProduct.piScalarRight S R R (Fin n)).toLinearEquiv
  let hF_equiv : Homeomorph (TensorProduct S R (Fin n → S)) (Fin n → R) := {
    toEquiv := F_equiv.toEquiv,
    continuous_toFun := canonicalTopology.continuous_linearMap (A := R)
      (M := TensorProduct S R (Fin n → S)) (N := Fin n → R) F_equiv,
    continuous_invFun := canonicalTopology.continuous_linearMap (A := R)
      (M := Fin n → R) (N := TensorProduct S R (Fin n → S)) F_equiv.symm
  }
  have h_f_free_closed : @Topology.IsClosedEmbedding _ _ tFn_S tFn_S_R f_free := by
    have h_eq : f_free = (F_equiv.symm : (Fin n → R) →ₗ[R] TensorProduct S R (Fin n → S)) ∘ g := by
      ext v
      apply F_equiv.injective
      calc
        F_equiv (f_free v) = F_equiv (1 ⊗ₜ[S] v) := rfl
        _ = g v := by
          ext i
          simp [F_equiv, Algebra.TensorProduct.piScalarRight_tmul_apply, g, Algebra.smul_def]
        _ = F_equiv (F_equiv.symm (g v)) := by simp
    rw [h_eq]
    exact hF_equiv.symm.isClosedEmbedding.comp h_g_closed
  let σR : TensorProduct S R M →ₗ[R] TensorProduct S R (Fin n → S) := σ.baseChange R
  let πR : TensorProduct S R (Fin n → S) →ₗ[R] TensorProduct S R M := π.baseChange R
  have h_comm : (σR.restrictScalars S).comp f = f_free.comp σ := by
    apply LinearMap.ext; intro x
    change σR (1 ⊗ₜ x) = 1 ⊗ₜ (σ x)
    rw [LinearMap.baseChange_tmul]
  have ht_R_inv : πR.comp σR = LinearMap.id := by
    change (π.baseChange R).comp (σ.baseChange R) = _
    rw [← LinearMap.baseChange_comp, h_split, LinearMap.baseChange_id]
  have h_tM_emb : @Topology.IsEmbedding M (Fin n → S) tM tFn_S σ := by
    have h_cont_t : @Continuous M (Fin n → S) tM tFn_S σ :=
      canonicalTopology.continuous_linearMap (A := S) (M := M) (N := Fin n → S) σ
    have h_cont_p : @Continuous (Fin n → S) M tFn_S tM π :=
      canonicalTopology.continuous_linearMap (A := S) (M := Fin n → S) (N := M) π
    have h_leftInv : Function.LeftInverse (π : (Fin n → S) → M) (σ : M → Fin n → S) := by
      intro x; simpa using LinearMap.congr_fun h_split x
    exact h_leftInv.isEmbedding h_cont_p h_cont_t
  have h_tR_inducing : Topology.IsInducing σR := by
    -- t_R has a continuous left inverse p_R, so it's an embedding, hence inducing
    have h_cont : @Continuous (TensorProduct S R M)
        (TensorProduct S R (Fin n → S)) tM_R tFn_S_R σR :=
      canonicalTopology.continuous_linearMap (A := R) (M := TensorProduct S R M)
        (N := TensorProduct S R (Fin n → S)) σR
    have h_cont_p : @Continuous (TensorProduct S R (Fin n → S))
        (TensorProduct S R M) tFn_S_R tM_R πR :=
      canonicalTopology.continuous_linearMap (A := R) (M := TensorProduct S R (Fin n → S))
        (N := TensorProduct S R M) πR
    have h_leftInv : Function.LeftInverse (πR : TensorProduct S R (Fin n → S) → TensorProduct S R M)
        (σR : TensorProduct S R M → TensorProduct S R (Fin n → S)) := by
      intro x
      simpa using LinearMap.congr_fun ht_R_inv x
    exact (h_leftInv.isEmbedding h_cont_p h_cont).isInducing
  have h_eq_fun : σR ∘ f = f_free ∘ σ := by
    have := congrArg (fun (φ : M →ₗ[S] TensorProduct S R (Fin n → S)) =>
        (φ : M → TensorProduct S R (Fin n → S))) h_comm
    simpa [LinearMap.coe_comp] using this
  have h_f_emb : @Topology.IsEmbedding M (TensorProduct S R M) tM tM_R f := by
    apply Topology.IsEmbedding.mk
    · -- IsInducing f: we need tM = induced f tM_R
      apply Topology.IsInducing.mk
      have h_ind_eq := (Topology.isInducing_iff (f_free ∘ σ)).mp
        (h_f_free_closed.isEmbedding.comp h_tM_emb).isInducing
      have h_tR_ind_eq := (Topology.isInducing_iff σR).mp h_tR_inducing
      calc
        tM = TopologicalSpace.induced (f_free ∘ σ) tFn_S_R := h_ind_eq
        _ = TopologicalSpace.induced (σR ∘ f) tFn_S_R := by rw [h_eq_fun]
        _ = TopologicalSpace.induced f (TopologicalSpace.induced σR tFn_S_R) := by
          rw [induced_compose]
        _ = TopologicalSpace.induced f tM_R := by rw [h_tR_ind_eq]
    · -- Injective f
      intro u v h
      have h1 : (σR ∘ f) u = (σR ∘ f) v := by simp [h]
      rw [h_eq_fun] at h1
      exact (h_f_free_closed.isEmbedding.comp h_tM_emb).injective h1
  have h_f_closedRange : IsClosed (Set.range f) := by
    have hS_closed : IsClosed (Set.range f_free : Set (TensorProduct S R (Fin n → S))) :=
      h_f_free_closed.isClosed_range
    have h_eq : Set.range f = σR ⁻¹' (Set.range f_free) := by
      ext x
      constructor
      · rintro ⟨m, hm⟩
        rw [← hm]
        refine ⟨σ m, ?_⟩
        calc
          σR (f m) = σR (1 ⊗ₜ[S] m) := rfl
          _ = 1 ⊗ₜ[S] (σ m) := by rw [LinearMap.baseChange_tmul]
          _ = f_free (σ m) := rfl
      · intro h
        rcases h with ⟨v, hv⟩
        use π v
        have hv' : σR x = 1 ⊗ₜ[S] v := by
          simpa [f_free] using hv.symm
        calc
          f (π v) = 1 ⊗ₜ[S] (π v) := rfl
          _ = πR (1 ⊗ₜ[S] v) := by rw [LinearMap.baseChange_tmul]
          _ = πR (σR x) := by rw [← hv']
          _ = x := by simpa using LinearMap.congr_fun ht_R_inv x
    rw [h_eq]
    exact IsClosed.preimage
      (canonicalTopology.continuous_linearMap (A := R) (M := TensorProduct S R M)
        (N := TensorProduct S R (Fin n → S)) σR)
      hS_closed
  exact Topology.IsClosedEmbedding.mk h_f_emb h_f_closedRange

end WithTopologicalRing

end Novikov.Topology
