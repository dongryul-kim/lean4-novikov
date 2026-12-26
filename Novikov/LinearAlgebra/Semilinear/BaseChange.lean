module

public import Novikov.LinearAlgebra.BaseChange
public import Novikov.LinearAlgebra.Semilinear
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of semilinear equivalences

`baseChangeSemilinearMapEquiv` extends a semilinear equivalence along a commuting square
of automorphisms. If the automorphism fixes the coefficient ring, the specialization
`baseChangeSemilinearSelfEquiv` acts by `s ⊗ m ↦ σ s ⊗ m`.

See `Semilinear.Coherence` for compatibility with iterated extensions and conjugation.
-/

@[expose] public section

open TensorProduct

namespace Novikov.LinearAlgebra

/-- Extend a semilinear equivalence using the given algebra structure. Tensor congruence
supplies the additive equivalence, leaving only compatibility with the enlarged scalars. -/
noncomputable def baseChangeSemilinearMapEquivOfAlgebra
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σR : R ≃+* R) (σS : S ≃+* S) (hσ : RingEquivIntertwines σR σS (algebraMap R S))
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M ≃ₛₗ[σR.toRingHom] N) : S ⊗[R] M ≃ₛₗ[σS.toRingHom] S ⊗[R] N := by
  let e : S ≃ₛₗ[σR.toRingHom] S :=
    { σS.toAddEquiv with
      map_smul' := fun r s => by
        change σS (r • s) = σR r • σS s
        rw [Algebra.smul_def, map_mul, hσ.apply, Algebra.smul_def] }
  let t := TensorProduct.congr e φ
  exact
    { t.toAddEquiv with
      map_smul' := fun s x => by
        change t (s • x) = σS s • t x
        induction x using TensorProduct.inductionOn with
        | tmul a m =>
            simp only [smul_tmul', smul_eq_mul, t, TensorProduct.congr_tmul]
            exact congrArg (fun b : S => b ⊗ₜ[R] φ m) (map_mul σS s a)
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

/-- Act on the coefficient factor using the supplied algebra structure, which need
not be definitionally equal to the one induced by its ring homomorphism. -/
noncomputable def baseChangeSemilinearSelfEquivOfAlgebra
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S ≃+* S) (hσ : RingEquivFixes σ (algebraMap R S))
    (M : Type*) [AddCommGroup M] [Module R M] :
    (S ⊗[R] M) ≃ₛₗ[σ.toRingHom] (S ⊗[R] M) :=
  baseChangeSemilinearMapEquivOfAlgebra (RingEquiv.refl R) σ ⟨hσ.comp_eq⟩ (LinearEquiv.refl R M)

/-- If `σ` fixes the image of `f`, then `s ⊗ m ↦ σ s ⊗ m` is a `σ`-semilinear
 automorphism of scalar extension along `f`. -/
noncomputable def baseChangeSemilinearSelfEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : S ≃+* S) (hσ : RingEquivFixes σ f)
    (M : Type*) [AddCommGroup M] [Module R M] :
    baseChangeAlong f M ≃ₛₗ[σ.toRingHom] baseChangeAlong f M :=
  letI : Algebra R S := f.toAlgebra
  baseChangeSemilinearSelfEquivOfAlgebra (R := R) σ hσ M

@[simp]
lemma baseChangeSemilinearSelfEquiv_tmul
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : S ≃+* S) (hσ : RingEquivFixes σ f)
    (M : Type*) [AddCommGroup M] [Module R M]
    (s : S) (m : M) :
    baseChangeSemilinearSelfEquiv f σ hσ M
      (letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] m) =
      (letI : Algebra R S := f.toAlgebra; σ s ⊗ₜ[R] m) := rfl

/-- Base change of a semilinear equivalence along a compatible square of
bundled ring automorphisms. It sends `s ⊗ m` to `σS s ⊗ φ m`. -/
noncomputable def baseChangeSemilinearMapEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σR : R ≃+* R) (σS : S ≃+* S)
    (hσ : RingEquivIntertwines σR σS f)
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M ≃ₛₗ[σR.toRingHom] N) :
    baseChangeAlong f M ≃ₛₗ[σS.toRingHom] baseChangeAlong f N :=
  letI := f.toAlgebra
  baseChangeSemilinearMapEquivOfAlgebra σR σS hσ φ

@[simp]
lemma baseChangeSemilinearMapEquiv_tmul
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σR : R ≃+* R) (σS : S ≃+* S)
    (hσ : RingEquivIntertwines σR σS f)
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M ≃ₛₗ[σR.toRingHom] N) (s : S) (m : M) :
    baseChangeSemilinearMapEquiv f σR σS hσ M N φ
      (letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] m) =
      (letI : Algebra R S := f.toAlgebra; σS s ⊗ₜ[R] φ m) :=
  rfl

/-- Base change preserves a commuting square between semilinear equivalences
whose scalar automorphisms are intertwined by the coefficient map. -/
lemma baseChangeSemilinearMapEquiv_baseChangeMap
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σR : R ≃+* R) (σS : S ≃+* S)
    (hσ : RingEquivIntertwines σR σS f)
    {M N M' N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (frobeniusEquiv : M ≃ₛₗ[σR.toRingHom] M')
    (F_N : N ≃ₛₗ[σR.toRingHom] N')
    (φ : M →ₗ[R] N) (ψ : M' →ₗ[R] N')
    (hφ : ∀ m, F_N (φ m) = ψ (frobeniusEquiv m))
    (x : baseChangeAlong f M) :
    baseChangeSemilinearMapEquiv f σR σS hσ N N' F_N
        (baseChangeMap f φ x) =
      baseChangeMap f ψ
        (baseChangeSemilinearMapEquiv f σR σS hσ M M' frobeniusEquiv x) := by
  let : Algebra R S := f.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
      simp only [baseChangeMap_tmul, baseChangeSemilinearMapEquiv_tmul]
      rw [hφ]

/-- Naturality of `baseChangeSemilinearSelfEquiv` in the module variable. -/
lemma baseChangeSemilinearSelfEquiv_baseChangeMap
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : S ≃+* S) (hσ : RingEquivFixes σ f)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (x : baseChangeAlong f M) :
    baseChangeSemilinearSelfEquiv f σ hσ N (baseChangeMap f φ x) =
      baseChangeMap f φ (baseChangeSemilinearSelfEquiv f σ hσ M x) := by
  let : Algebra R S := f.toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul s m => simp only [baseChangeMap_tmul, baseChangeSemilinearSelfEquiv_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A base-changed equivalence commutes with the action on the coefficient factor. -/
lemma baseChangeSemilinearSelfEquiv_baseChange_comm
    {R₂ R₃ : Type*} [CommRing R₂] [CommRing R₃]
    (g : R₂ →+* R₃) (σ : R₃ ≃+* R₃) (hσg : RingEquivFixes σ g)
    {N P : Type*} [AddCommGroup N] [Module R₂ N] [AddCommGroup P] [Module R₂ P]
    (φ : N ≃ₗ[R₂] P)
    (y : letI : Algebra R₂ R₃ := g.toAlgebra; R₃ ⊗[R₂] N) :
    letI : Algebra R₂ R₃ := g.toAlgebra
    (LinearEquiv.baseChange R₂ R₃ N P φ)
        (baseChangeSemilinearSelfEquiv g σ hσg N y) =
      baseChangeSemilinearSelfEquiv g σ hσg P
        (LinearEquiv.baseChange R₂ R₃ N P φ y) :=
  (baseChangeSemilinearSelfEquiv_baseChangeMap g σ hσg φ.toLinearMap y).symm

/-- If `F` represents `σ` as an `R`-linear map, the action is `F ⊗ id`. -/
lemma baseChangeSemilinearSelfEquiv_eq_rTensor
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (σ : S ≃+* S) (hσ : RingEquivFixes σ f)
    (M : Type*) [AddCommGroup M] [Module R M]
    (F : letI := f.toAlgebra; S →ₗ[R] S) (hF : ∀ s, F s = σ s)
    (w : baseChangeAlong f M) :
    baseChangeSemilinearSelfEquiv f σ hσ M w =
      (letI := f.toAlgebra; F.rTensor M w) := by
  let := f.toAlgebra
  induction w using TensorProduct.inductionOn with
  | tmul s m => rw [baseChangeSemilinearSelfEquiv_tmul, LinearMap.rTensor_tmul, hF]
  | add a b ha hb => simp only [map_add, ha, hb]

end Novikov.LinearAlgebra
