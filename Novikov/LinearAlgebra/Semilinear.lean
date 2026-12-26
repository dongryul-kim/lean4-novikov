module

public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Equiv
import Mathlib.Logic.Function.Conjugate -- shake: keep (semiconjugacy laws)

/-!
# Ring automorphisms for semilinear maps

`RingEquivFixes` describes an automorphism fixing the image of a ring homomorphism.
`RingEquivIntertwines` describes a homomorphism commuting with two automorphisms.
The compatibility laws and scoped inverse-pair instances do not require tensor products.
For scalar extension of semilinear equivalences see `Semilinear.BaseChange`.
-/

@[expose] public section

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

private lemma semiconj
    {R S : Type*} [Semiring R] [Semiring S]
    {σ : S ≃+* S} {f : R →+* S} (h : RingEquivFixes σ f) :
    Function.Semiconj f id σ :=
  fun r => (h.apply r).symm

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
  have hs : Function.Semiconj f id σ.symm :=
    h.semiconj.inverses_right (fun _ => rfl) σ.symm_apply_apply
  exact RingHom.ext fun r => (hs r).symm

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
  have hf : Function.Semiconj f id id := Function.Semiconj.id_right
  exact ⟨RingHom.ext fun r => (hf.trans h.semiconj r).symm⟩

/-- A composite of automorphisms fixing a ring homomorphism also fixes it. -/
lemma trans
    {R S : Type*} [Semiring R] [Semiring S]
    {σ τ : S ≃+* S} {f : R →+* S}
    (hσ : RingEquivFixes σ f) (hτ : RingEquivFixes τ f) :
    RingEquivFixes (σ.trans τ) f :=
  ⟨RingHom.ext fun r => (hτ.semiconj.comp_right hσ.semiconj r).symm⟩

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

private lemma semiconj
    {R S : Type*} [Semiring R] [Semiring S]
    {σR : R ≃+* R} {σS : S ≃+* S} {f : R →+* S}
    (h : RingEquivIntertwines σR σS f) : Function.Semiconj f σR σS :=
  fun r => (h.apply r).symm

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
  have hs : Function.Semiconj f σR.symm σS.symm :=
    h.semiconj.inverses_right σR.apply_symm_apply σS.symm_apply_apply
  exact RingHom.ext fun r => (hs r).symm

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
    RingEquivIntertwines σR σT (g.comp f) :=
  ⟨RingHom.ext fun r => (hf.semiconj.trans hg.semiconj r).symm⟩

/-- Pointwise composition of compatible automorphism pairs remains
compatible. -/
lemma trans
    {R S : Type*} [Semiring R] [Semiring S]
    {σR τR : R ≃+* R} {σS τS : S ≃+* S} {f : R →+* S}
    (hσ : RingEquivIntertwines σR σS f)
    (hτ : RingEquivIntertwines τR τS f) :
    RingEquivIntertwines (σR.trans τR) (σS.trans τS) f :=
  ⟨RingHom.ext fun r => (hτ.semiconj.comp_right hσ.semiconj r).symm⟩

end RingEquivIntertwines

end Novikov.LinearAlgebra
