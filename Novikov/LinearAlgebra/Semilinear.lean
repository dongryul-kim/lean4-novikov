module

public import Novikov.LinearAlgebra.BaseChange
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Semilinear base change

For a ring homomorphism `f : R →+* S` and a ring automorphism `σ` fixing its image,
`baseChangeSemilinearSelfEquiv` acts by `s ⊗ m ↦ σ s ⊗ m`. More generally,
`baseChangeSemilinearMapEquiv` extends a semilinear equivalence along a commuting
square of ring automorphisms. Both constructions are natural in the module and
compatible with iterated scalar extension.

For compatibility with descent pullbacks, see `Novikov.Descent.Abstract.Semilinear`.
-/

@[expose] public section

open TensorProduct

namespace Novikov.LinearAlgebra

/-- Inverse pair for `toRingHom`, activated by opening `Novikov.LinearAlgebra`. -/
scoped instance ringEquivRingHomInvPair
    {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

/-- The inverse pair in the reverse direction, used for semilinear equivalences. -/
scoped instance ringEquivRingHomInvPairSymm
    {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- The automorphism `σ` fixes the image of the ring homomorphism `f`. -/
structure RingEquivFixes
    {R S : Type*} [Semiring R] [Semiring S]
    (σ : S ≃+* S) (f : R →+* S) : Prop where
  comp_eq : σ.toRingHom.comp f = f

namespace RingEquivFixes

/-- Pointwise form of `RingEquivFixes`. -/
lemma apply
    {R S : Type*} [Semiring R] [Semiring S]
    {σ : S ≃+* S} {f : R →+* S} (h : RingEquivFixes σ f) (r : R) :
    σ (f r) = f r :=
  DFunLike.congr_fun h.comp_eq r

/-- The identity automorphism fixes every ring homomorphism. -/
lemma refl
    {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) : RingEquivFixes (RingEquiv.refl S) f :=
  ⟨rfl⟩

/-- If `σ` fixes the image of `f`, then so does `σ⁻¹`. -/
lemma symm_comp_eq
    {R S : Type*} [Semiring R] [Semiring S]
    {σ : S ≃+* S} {f : R →+* S} (h : RingEquivFixes σ f) :
    σ.symm.toRingHom.comp f = f := by
  apply RingHom.ext
  intro r
  have hr : σ (f r) = f r := congrFun (congrArg DFunLike.coe h.comp_eq) r
  change σ.symm (f r) = f r
  calc
    σ.symm (f r) = σ.symm (σ (f r)) := congrArg σ.symm hr.symm
    _ = f r := σ.symm_apply_apply _

/-- Package inverse compatibility for an automorphism fixing a ring
homomorphism. -/
lemma symm
    {R S : Type*} [Semiring R] [Semiring S]
    {σ : S ≃+* S} {f : R →+* S} (h : RingEquivFixes σ f) :
    RingEquivFixes σ.symm f :=
  ⟨h.symm_comp_eq⟩

/-- An automorphism that fixes `g` also fixes every composite `g.comp f`. -/
lemma comp
    {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    {σ : T ≃+* T} {g : S →+* T} (h : RingEquivFixes σ g) (f : R →+* S) :
    RingEquivFixes σ (g.comp f) := by
  constructor
  apply RingHom.ext
  intro r
  exact congrFun (congrArg DFunLike.coe h.comp_eq) (f r)

/-- A composite of automorphisms fixing a ring homomorphism also fixes it. -/
lemma trans
    {R S : Type*} [Semiring R] [Semiring S]
    {σ τ : S ≃+* S} {f : R →+* S}
    (hσ : RingEquivFixes σ f) (hτ : RingEquivFixes τ f) :
    RingEquivFixes (σ.trans τ) f := by
  constructor
  apply RingHom.ext
  intro r
  change τ (σ (f r)) = f r
  rw [hσ.apply, hτ.apply]

end RingEquivFixes

/-- The ring homomorphism `f` intertwines the automorphisms `σR` and `σS`. -/
structure RingEquivIntertwines
    {R S : Type*} [Semiring R] [Semiring S]
    (σR : R ≃+* R) (σS : S ≃+* S) (f : R →+* S) : Prop where
  comp_eq : σS.toRingHom.comp f = f.comp σR.toRingHom

namespace RingEquivIntertwines

/-- Pointwise form of `RingEquivIntertwines`. -/
lemma apply
    {R S : Type*} [Semiring R] [Semiring S]
    {σR : R ≃+* R} {σS : S ≃+* S} {f : R →+* S}
    (h : RingEquivIntertwines σR σS f) (r : R) :
    σS (f r) = f (σR r) :=
  DFunLike.congr_fun h.comp_eq r

/-- Every ring homomorphism intertwines identity automorphisms. -/
lemma refl
    {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) :
    RingEquivIntertwines (RingEquiv.refl R) (RingEquiv.refl S) f :=
  ⟨rfl⟩

/-- The identity ring homomorphism intertwines an automorphism with itself. -/
lemma id
    {R : Type*} [Semiring R] (σ : R ≃+* R) :
    RingEquivIntertwines σ σ (RingHom.id R) :=
  ⟨rfl⟩

/-- If `f` intertwines `σR` and `σS`, then it intertwines their inverses. -/
lemma symm_comp_eq
    {R S : Type*} [Semiring R] [Semiring S]
    {σR : R ≃+* R} {σS : S ≃+* S} {f : R →+* S}
    (h : RingEquivIntertwines σR σS f) :
    σS.symm.toRingHom.comp f = f.comp σR.symm.toRingHom := by
  apply RingHom.ext
  intro r
  have hr : σS (f (σR.symm r)) = f r := by
    have := congrFun (congrArg DFunLike.coe h.comp_eq) (σR.symm r)
    simpa using this
  change σS.symm (f r) = f (σR.symm r)
  calc
    σS.symm (f r) = σS.symm (σS (f (σR.symm r))) := congrArg σS.symm hr.symm
    _ = f (σR.symm r) := σS.symm_apply_apply _

/-- Package inverse compatibility for intertwined automorphisms. -/
lemma symm
    {R S : Type*} [Semiring R] [Semiring S]
    {σR : R ≃+* R} {σS : S ≃+* S} {f : R →+* S}
    (h : RingEquivIntertwines σR σS f) :
    RingEquivIntertwines σR.symm σS.symm f :=
  ⟨h.symm_comp_eq⟩

/-- Compatible ring homomorphisms remain compatible under composition. -/
lemma comp
    {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    {σR : R ≃+* R} {σS : S ≃+* S} {σT : T ≃+* T}
    {f : R →+* S} {g : S →+* T}
    (hg : RingEquivIntertwines σS σT g)
    (hf : RingEquivIntertwines σR σS f) :
    RingEquivIntertwines σR σT (g.comp f) := by
  constructor
  apply RingHom.ext
  intro r
  change σT (g (f r)) = g (f (σR r))
  rw [hg.apply, hf.apply]

/-- Pointwise composition of compatible automorphism pairs remains
compatible. -/
lemma trans
    {R S : Type*} [Semiring R] [Semiring S]
    {σR τR : R ≃+* R} {σS τS : S ≃+* S} {f : R →+* S}
    (hσ : RingEquivIntertwines σR σS f)
    (hτ : RingEquivIntertwines τR τS f) :
    RingEquivIntertwines (σR.trans τR) (σS.trans τS) f := by
  constructor
  apply RingHom.ext
  intro r
  change τS (σS (f r)) = f (τR (σR r))
  rw [hσ.apply, hτ.apply]

end RingEquivIntertwines

/-- Act on the coefficient factor using the supplied algebra structure, which need
not be definitionally equal to the one induced by its ring homomorphism. -/
noncomputable def baseChangeSemilinearSelfEquivOfAlgebra
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S ≃+* S) (hσ : RingEquivFixes σ (algebraMap R S))
    (M : Type*) [AddCommGroup M] [Module R M] :
    (S ⊗[R] M) ≃ₛₗ[σ.toRingHom] (S ⊗[R] M) := by
  let e : S ≃ₐ[R] S := AlgEquiv.ofCommutes σ hσ.apply
  let cR : (S ⊗[R] M) ≃ₗ[R] (S ⊗[R] M) :=
    TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M)
  exact
    { toFun := cR
      invFun := cR.symm
      map_add' := cR.map_add
      left_inv := cR.left_inv
      right_inv := cR.right_inv
      map_smul' := fun s x => by
        induction x using TensorProduct.inductionOn with
        | tmul a m =>
            simp only [smul_tmul', smul_eq_mul, cR, TensorProduct.congr_tmul,
              AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply, map_mul]
            rfl
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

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
      (letI : Algebra R S := f.toAlgebra; σ s ⊗ₜ[R] m) := by
  let : Algebra R S := f.toAlgebra
  let e : S ≃ₐ[R] S := AlgEquiv.ofCommutes σ hσ.apply
  change (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M)) (s ⊗ₜ[R] m) = _
  rw [TensorProduct.congr_tmul]
  rfl

/-- Base change of a semilinear equivalence along a compatible square of
bundled ring automorphisms. It sends `s ⊗ m` to `σS s ⊗ φ m`. -/
noncomputable def baseChangeSemilinearMapEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σR : R ≃+* R) (σS : S ≃+* S)
    (hσ : RingEquivIntertwines σR σS f)
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M ≃ₛₗ[σR.toRingHom] N) :
    baseChangeAlong f M ≃ₛₗ[σS.toRingHom] baseChangeAlong f N := by
  letI : Algebra R S := f.toAlgebra
  let σS_sl : S →ₛₗ[σR.toRingHom] S :=
    { toFun := σS
      map_add' := σS.map_add
      map_smul' := by
        intro r s
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact congrFun (congrArg DFunLike.coe hσ.comp_eq) r }
  let σSinv_sl : S →ₛₗ[σR.symm.toRingHom] S :=
    { toFun := σS.symm
      map_add' := σS.symm.map_add
      map_smul' := by
        intro r s
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact congrFun (congrArg DFunLike.coe hσ.symm_comp_eq) r }
  let F_fwd : S ⊗[R] M →ₛₗ[σR.toRingHom] S ⊗[R] N :=
    TensorProduct.map σS_sl (φ : M →ₛₗ[σR.toRingHom] N)
  let F_bwd : S ⊗[R] N →ₛₗ[σR.symm.toRingHom] S ⊗[R] M :=
    TensorProduct.map σSinv_sl (φ.symm : N →ₛₗ[σR.symm.toRingHom] M)
  have h_F_tmul (s m) : F_fwd (s ⊗ₜ[R] m) = σS s ⊗ₜ[R] φ m :=
    TensorProduct.map_tmul σS_sl (φ : M →ₛₗ[σR.toRingHom] N) s m
  have h_G_tmul (s n) : F_bwd (s ⊗ₜ[R] n) = σS.symm s ⊗ₜ[R] φ.symm n :=
    TensorProduct.map_tmul σSinv_sl (φ.symm : N →ₛₗ[σR.symm.toRingHom] M) s n
  have h_FG (x : S ⊗[R] M) : F_bwd (F_fwd x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul s m => rw [h_F_tmul, h_G_tmul, φ.symm_apply_apply, σS.symm_apply_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h_GF (x : S ⊗[R] N) : F_fwd (F_bwd x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul s n => rw [h_G_tmul, h_F_tmul, φ.apply_symm_apply, σS.apply_symm_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h_F_semilinear (s : S) (x : S ⊗[R] M) : F_fwd (s • x) = σS s • F_fwd x := by
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      rw [TensorProduct.smul_tmul', h_F_tmul, h_F_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, σS.map_mul]
      rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  exact
    { toFun := F_fwd
      invFun := F_bwd
      left_inv := h_FG
      right_inv := h_GF
      map_add' := map_add _
      map_smul' := h_F_semilinear }

@[simp]
lemma baseChangeSemilinearMapEquiv_tmul
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σR : R ≃+* R) (σS : S ≃+* S)
    (hσ : RingEquivIntertwines σR σS f)
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M ≃ₛₗ[σR.toRingHom] N) (s : S) (m : M) :
    baseChangeSemilinearMapEquiv f σR σS hσ M N φ
      (letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] m) =
      (letI : Algebra R S := f.toAlgebra; σS s ⊗ₜ[R] φ m) := by
  let : Algebra R S := f.toAlgebra
  let σS_sl : S →ₛₗ[σR.toRingHom] S :=
    { toFun := σS
      map_add' := σS.map_add
      map_smul' := by
        intro r s
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact congrFun (congrArg DFunLike.coe hσ.comp_eq) r }
  change (TensorProduct.map σS_sl (φ : M →ₛₗ[σR.toRingHom] N)) (s ⊗ₜ[R] m) = _
  exact TensorProduct.map_tmul σS_sl (φ : M →ₛₗ[σR.toRingHom] N) s m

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

end Novikov.LinearAlgebra
