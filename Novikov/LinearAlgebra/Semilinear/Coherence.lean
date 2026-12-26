module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension and identity)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (coefficient maps)
public import Novikov.LinearAlgebra.BaseChange.Pullback
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (compatibility of automorphisms)
public import Novikov.LinearAlgebra.Semilinear.BaseChange
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps
import Novikov.LinearAlgebra.LinearMap -- shake: keep (semilinear commutation)

/-!
# Semilinear actions and base-change comparisons

Compatibility with the identity, reassociation, the ambient algebra action, maps on
coefficients and conjugation. For descent pullbacks see `Novikov.Descent.Abstract.Semilinear`.
-/

public section

open TensorProduct

namespace Novikov.LinearAlgebra

/-- Reassociation intertwines the semilinear actions along `g` and `g.comp f`. -/
lemma baseChangeSemilinearSelfEquiv_baseChange_assoc
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃) (σ : R₃ ≃+* R₃)
    (hσg : RingEquivFixes σ g)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (y : letI : Algebra R₁ R₂ := f.toAlgebra
         letI : Algebra R₂ R₃ := g.toAlgebra
         R₃ ⊗[R₂] (R₂ ⊗[R₁] M)) :
    letI : Algebra R₁ R₂ := f.toAlgebra
    letI : Algebra R₂ R₃ := g.toAlgebra
    letI : Algebra R₁ R₃ := (g.comp f).toAlgebra
    baseChangeSemilinearSelfEquiv (g.comp f) σ (hσg.comp f) M
        (baseChangeAssoc f g M y) =
      baseChangeAssoc f g M
        (baseChangeSemilinearSelfEquiv g σ hσg (R₂ ⊗[R₁] M) y) := by
  let : Algebra R₁ R₂ := f.toAlgebra
  let : Algebra R₂ R₃ := g.toAlgebra
  let : Algebra R₁ R₃ := (g.comp f).toAlgebra
  induction y using TensorProduct.inductionOn with
  | tmul c z =>
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      simp only [baseChangeAssoc_tmul, baseChangeSemilinearSelfEquiv_tmul]
      have hbc : σ (b • c) = b • σ c := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact hσg.apply b
      rw [hbc]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [TensorProduct.tmul_add, LinearEquiv.map_add, LinearEquiv.map_add,
        LinearEquiv.map_add, LinearEquiv.map_add, hz₁, hz₂]
  | add y₁ y₂ h₁ h₂ =>
    rw [LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
      LinearEquiv.map_add, h₁, h₂]

/-- Under the comparison with the ambient algebra action, the semilinear automorphism
induced by `σ` acts on the first tensor factor alone. -/
lemma baseChangeAlongAlgebraMapEquiv_semilinear
    (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S ≃+* S) (hσ : RingEquivFixes σ (algebraMap R S))
    (M : Type*) [AddCommGroup M] [Module R M] (x : baseChangeAlong (algebraMap R S) M) :
    (AlgEquiv.ofCommutes σ hσ.apply).toLinearMap.rTensor M
        (baseChangeAlongAlgebraMapEquiv R S M x) =
      baseChangeAlongAlgebraMapEquiv R S M
        (baseChangeSemilinearSelfEquiv (algebraMap R S) σ hσ M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    rw [baseChangeAlongAlgebraMapEquiv_tmul, LinearMap.rTensor_tmul,
      baseChangeSemilinearSelfEquiv_tmul, baseChangeAlongAlgebraMapEquiv_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Scalar extension intertwines the actions of `τ` and `σ` when `g` does. -/
lemma baseChangeAlongHom_baseChangeSemilinearSelfEquiv
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    (τ : R₂ ≃+* R₂) (σ : R₃ ≃+* R₃)
    {h : R₁ →+* R₃} (hh : g.comp f = h)
    (hτ : RingEquivFixes τ f) (hσ : RingEquivFixes σ h)
    (hcompat : RingEquivIntertwines τ σ g)
    (M : Type*) [AddCommGroup M] [Module R₁ M]
    (w : baseChangeAlong f M) :
    baseChangeAlongHom f g hh M (baseChangeSemilinearSelfEquiv f τ hτ M w) =
      baseChangeSemilinearSelfEquiv h σ hσ M (baseChangeAlongHom f g hh M w) := by
  subst hh
  let : Algebra R₁ R₂ := f.toAlgebra
  induction w using TensorProduct.inductionOn with
  | tmul s m =>
      rw [baseChangeSemilinearSelfEquiv_tmul, baseChangeAlongHom_tmul,
          baseChangeAlongHom_tmul, baseChangeSemilinearSelfEquiv_tmul]
      congr 1
      exact (hcompat.apply s).symm
  | add x y hx hy => simp only [map_add, hx, hy]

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

/-! ### Hom and the tensor unit -/

variable {R S : Type*} [CommRing R] [CommRing S]
  (f : R →+* S) (σR : R ≃+* R) (σS : S ≃+* S) (hσ : RingEquivIntertwines σR σS f)

/-- Conjugating a base-changed Hom by the extended semilinear equivalences agrees with
extending the conjugation on the original Hom. -/
lemma baseChangeSemilinearMapEquiv_tensorProduct
    {M N M' N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (e : M ≃ₛₗ[σR.toRingHom] M') (e' : N ≃ₛₗ[σR.toRingHom] N')
    (z : baseChangeAlong f (M →ₗ[R] N)) :
    letI := f.toAlgebra
    ((baseChangeSemilinearMapEquiv f σR σS hσ M M' e).arrowCongr
        (baseChangeSemilinearMapEquiv f σR σS hσ N N' e')) (LinearMap.tensorProduct R S M N z) =
      LinearMap.tensorProduct R S M' N'
        (baseChangeSemilinearMapEquiv f σR σS hσ (M →ₗ[R] N) (M' →ₗ[R] N')
          (e.arrowCongr e') z) := by
  let := f.toAlgebra
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s g =>
    rw [baseChangeSemilinearMapEquiv_tmul, LinearMap.tensorProduct_tmul,
      LinearMap.tensorProduct_tmul, map_smulₛₗ]
    congr 1
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := (baseChangeSemilinearMapEquiv f σR σS hσ M M' e).surjective x
    rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
    exact baseChangeSemilinearMapEquiv_baseChangeMap f σR σS hσ e e' g (e.arrowCongr e' g)
      (fun m => by rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]) m

/-- The tensor unit comparison intertwines the extended automorphism with `σS`. -/
lemma baseChangeSemilinearMapEquiv_rid (x : baseChangeAlong f R) :
    letI := f.toAlgebra
    σS (AlgebraTensorModule.rid R S S x) = AlgebraTensorModule.rid R S S
      (baseChangeSemilinearMapEquiv f σR σS hσ R R σR.toSemilinearEquiv x) := by
  let := f.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s r =>
    change σS (f r * s) = f (σR r) * σS s
    rw [map_mul, hσ.apply]

/-- After an intertwining map, the image of a fixed subring is still fixed. -/
lemma RingEquivIntertwines.fixes_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {τ : B ≃+* B} {σ : C ≃+* C} {f : A →+* B} {g : B →+* C}
    (hg : RingEquivIntertwines τ σ g) (hf : RingEquivFixes τ f) : RingEquivFixes σ (g.comp f) :=
  ⟨RingHom.ext fun x => (hg.apply (f x)).trans (congrArg g (hf.apply x))⟩

/-- Pullback along `g` commutes with an automorphism fixing the image of `g`. -/
lemma pullbackMap_baseChangeSemilinearSelfEquiv
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂)
    (σ : R₃ ≃+* R₃) (hσg : RingEquivFixes σ g)
    {M N : Type*} [AddCommGroup M] [Module R₁ M] [AddCommGroup N] [Module R₁ N]
    (φ : baseChangeAlong f₁ M ≃ₗ[R₂] baseChangeAlong f₂ N) (x : baseChangeAlong h₁ M) :
    pullbackMap f₁ f₂ g hh₁ hh₂ M N φ (baseChangeSemilinearSelfEquiv h₁ σ (hh₁ ▸ hσg.comp f₁) M x) =
      baseChangeSemilinearSelfEquiv h₂ σ (hh₂ ▸ hσg.comp f₂) N
        (pullbackMap f₁ f₂ g hh₁ hh₂ M N φ x) := by
  subst h₁ h₂
  let := g.toAlgebra
  obtain ⟨y, rfl⟩ := (baseChangeAssoc f₁ g M).surjective x
  rw [baseChangeSemilinearSelfEquiv_baseChange_assoc f₁ g σ hσg]
  simp only [pullbackMap, baseChangeAssocOfEq_rfl, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rw [baseChangeSemilinearSelfEquiv_baseChange_comm g σ hσg φ,
    baseChangeSemilinearSelfEquiv_baseChange_assoc f₂ g σ hσg]

end Novikov.LinearAlgebra
