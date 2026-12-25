module

public import Novikov.LinearAlgebra.Semilinear

/-!
# Coherence for semilinear scalar extension

This file isolates identity and composition coherence for semilinear scalar
extension from the foundational semilinear constructions.
-/

public section

namespace Novikov.LinearAlgebra

open TensorProduct

/-- The identity-base-change linear equivalence intertwines a semilinear
automorphism with its scalar extension along a ring map equal to the identity. -/
lemma baseChangeSemilinearMapEquiv_baseChangeIdLinearEquivOfEq
    {R : Type*} [CommRing R] {f : R →+* R} (hf : f = RingHom.id R)
    (σ : R ≃+* R) (hσ : RingEquivIntertwines σ σ f)
    (M : Type*) [AddCommGroup M] [Module R M]
    (φ : M ≃ₛₗ[σ.toRingHom] M) (x : baseChangeAlong f M) :
    φ (baseChangeIdLinearEquivOfEq hf M x) =
      baseChangeIdLinearEquivOfEq hf M
        (baseChangeSemilinearMapEquiv f σ σ hσ M M φ x) := by
  subst f
  let : Algebra R R := (RingHom.id R).toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r m =>
      rw [baseChangeIdLinearEquivOfEq_tmul (R := R),
        baseChangeSemilinearMapEquiv_tmul,
        baseChangeIdLinearEquivOfEq_tmul (R := R)]
      exact φ.map_smulₛₗ r m

/-- The associativity equivalence for iterated base change intertwines the
iterated semilinear action with scalar extension along a propositionally equal
composite ring map. -/
lemma baseChangeSemilinearMapEquiv_baseChange_assoc_eq
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) {ρ : R →+* T} (h : g.comp f = ρ)
    (σR : R ≃+* R) (σS : S ≃+* S) (σT : T ≃+* T)
    (hf : RingEquivIntertwines σR σS f)
    (hg : RingEquivIntertwines σS σT g)
    (hρ : RingEquivIntertwines σR σT ρ)
    (M : Type*) [AddCommGroup M] [Module R M]
    (φ : M ≃ₛₗ[σR.toRingHom] M)
    (z : baseChangeAlong g (baseChangeAlong f M)) :
    baseChangeSemilinearMapEquiv ρ σR σT hρ M M φ
        (baseChangeAssocOfEq f g h M z) =
      baseChangeAssocOfEq f g h M
        (baseChangeSemilinearMapEquiv g σS σT hg
          (baseChangeAlong f M) (baseChangeAlong f M)
          (baseChangeSemilinearMapEquiv f σR σS hf M M φ) z) := by
  subst ρ
  let : Algebra R S := f.toAlgebra
  let : Algebra S T := g.toAlgebra
  let : Algebra R T := (g.comp f).toAlgebra
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  | tmul t y =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
          simp only [TensorProduct.tmul_add, map_add, hy₁, hy₂]
      | tmul s m =>
          rw [baseChangeAssocOfEq_tmul,
            baseChangeSemilinearMapEquiv_tmul,
            baseChangeSemilinearMapEquiv_tmul,
            baseChangeSemilinearMapEquiv_tmul,
            baseChangeAssocOfEq_tmul]
          have hscalar : σT (s • t) = σS s • σT t := by
            change σT (g s * t) = g (σS s) * σT t
            rw [map_mul, hg.apply]
          rw [hscalar]

end Novikov.LinearAlgebra
