module

public import Novikov.Descent.Abstract.Constant.Basic
public import Novikov.Descent.Abstract.Descent.Category
public import Novikov.LinearAlgebra.Semilinear -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Projective.Basic -- shake: keep (coefficient modules)
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Constant descent functor, constancy and the induced semilinear action
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

variable (E : ExtendedCosimplicialRing)

/-- Base-changing a map of `R₀`-modules gives a morphism of the corresponding
constant descent data. -/
noncomputable def constantDescentDatumMap (M N : FiniteProjectiveModule E.R₀)
    (f : M ⟶ N) : constantDescentDatum E M.M ⟶ constantDescentDatum E N.M :=
  DescentDatum.homOfUnit (baseChangeMap E.π₀ f)
    (constantDescentDatum_delta_baseChange E M.M N.M f)

@[simp]
lemma constantDescentDatumMap_toLinearMap (M N : FiniteProjectiveModule E.R₀) (f : M ⟶ N) :
    (constantDescentDatumMap E M N f).toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; LinearMap.baseChange E.R₁ f) :=
  rfl

/-- The constant descent datum construction as a functor from finite projective
`R₀`-modules to descent data. -/
noncomputable def constantDescentDatumFunctor :
    FiniteProjectiveModule E.R₀ ⥤ DescentDatum E.toCosimplicialRing where
  obj M := constantDescentDatum E M.M
  map {M N} f := constantDescentDatumMap E M N f
  map_id M := by
    apply DescentDatum.hom_ext
    let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    change LinearMap.baseChange E.R₁ (LinearMap.id : M.M →ₗ[E.R₀] M.M) = LinearMap.id
    exact LinearMap.baseChange_id (A := E.R₁) (M := M.M)
  map_comp {X Y Z} f g := by
    apply DescentDatum.hom_ext
    let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    change LinearMap.baseChange E.R₁ (g.comp f) =
      (LinearMap.baseChange E.R₁ g).comp (LinearMap.baseChange E.R₁ f)
    exact LinearMap.baseChange_comp (A := E.R₁) f g

/-- Formation of constant descent data is additive on morphisms. -/
noncomputable instance constantDescentDatumFunctorAdditive :
    (constantDescentDatumFunctor E).Additive where
  map_add := by
    intro M N f g
    apply DescentDatum.hom_ext
    let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    exact LinearMap.baseChange_add f g

/-! ### Descent constancy -/

/-- A descent datum for an extended cosimplicial ring is constant when it is
isomorphic to the constant descent datum of a finite projective module over the
level-zero ring. -/
def DescentDatum.IsConstant (E : ExtendedCosimplicialRing)
    (M : DescentDatum E.toCosimplicialRing) : Prop :=
  ∃ P : Novikov.LinearAlgebra.FiniteProjectiveModule E.R₀,
    Nonempty (M ≅ constantDescentDatum E P.M)

/-- Every constant descent datum is constant. -/
lemma DescentDatum.constantDescentDatum_isConstant
    (E : ExtendedCosimplicialRing)
    (P : Novikov.LinearAlgebra.FiniteProjectiveModule E.R₀) :
    DescentDatum.IsConstant E (constantDescentDatum E P.M) :=
  ⟨P, ⟨Iso.refl _⟩⟩

/-- Constantness is preserved by an isomorphism out of the constant datum. -/
lemma DescentDatum.IsConstant.of_iso {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing}
    (hM : DescentDatum.IsConstant E M) (e : M ≅ N) :
    DescentDatum.IsConstant E N := by
  rcases hM with ⟨P, ⟨eP⟩⟩
  exact ⟨P, ⟨e.symm.trans eP⟩⟩

/-- Constantness is preserved by an isomorphism into the constant datum. -/
lemma DescentDatum.IsConstant.of_iso' {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing}
    (hM : DescentDatum.IsConstant E M) (e : N ≅ M) :
    DescentDatum.IsConstant E N :=
  hM.of_iso e.symm

/-- Isomorphic descent data are constant together. -/
lemma DescentDatum.isConstant_iff_of_iso {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing} (e : M ≅ N) :
    DescentDatum.IsConstant E M ↔ DescentDatum.IsConstant E N :=
  ⟨fun hM => hM.of_iso e, fun hN => hN.of_iso e.symm⟩

/-- Transport along equality of descent data, derived from `of_iso`. -/
lemma DescentDatum.IsConstant.of_eq {E : ExtendedCosimplicialRing}
    {M N : DescentDatum E.toCosimplicialRing}
    (hM : DescentDatum.IsConstant E M) (h : M = N) :
    DescentDatum.IsConstant E N := by
  subst h
  exact hM

/-- The existential-spelling bridge: constantness is exactly the existence of a
finite projective module with a nonempty isomorphism to the constant datum. -/
lemma DescentDatum.isConstant_iff_exists {E : ExtendedCosimplicialRing}
    (M : DescentDatum E.toCosimplicialRing) :
    DescentDatum.IsConstant E M ↔
      ∃ P : Novikov.LinearAlgebra.FiniteProjectiveModule E.R₀,
        Nonempty (M ≅ constantDescentDatum E P.M) :=
  Iff.rfl

/-- Bundled generic computation: for a constant descent datum, the conjugated
Frobenius on `π₂^* (R₁ ⊗[R₀] M)` fixes the generator `1 ⊗ (1 ⊗ m)` whenever the
ring equivalence fixes the `π₁`-base. -/
lemma constantDescent_FM2_genericEquiv
    (E : ExtendedCosimplicialRing)
    (σ : E.R₂ ≃+* E.R₂) (hσπ₁ : RingEquivFixes σ E.π₁)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M
    (((Mdd.φ.symm.trans
      (baseChangeSemilinearSelfEquiv E.π₁ σ hσπ₁ Mdd.M)).trans Mdd.φ)
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  intro Mdd
  let m0 : Mdd.M := (1 : E.R₁) ⊗ₜ[E.R₀] m
  let x₂ : (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra; E.R₂ ⊗[E.R₁] Mdd.M) :=
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m0)
  let x₁ : (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; E.R₂ ⊗[E.R₁] Mdd.M) :=
    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m0)
  let T := baseChangeSemilinearSelfEquiv E.π₁ σ hσπ₁ Mdd.M
  change Mdd.φ (T (Mdd.φ.symm x₂)) = x₂
  have hφ : Mdd.φ x₁ = x₂ := by
    subst Mdd
    dsimp [x₁, x₂, m0]
    have h := constantDescentDatum_φ_tmul
      (E := E) (M := M) (r := (1 : E.R₂)) (s := (1 : E.R₁)) (m := m)
    exact h.trans (by rw [map_one, one_mul]; rfl)
  have hφsymm : Mdd.φ.symm x₂ = x₁ := (LinearEquiv.symm_apply_eq _).mpr hφ.symm
  have hT : T x₁ = x₁ := by
    dsimp [T, x₁]
    have ht := baseChangeSemilinearSelfEquiv_tmul E.π₁ σ hσπ₁ Mdd.M
      (1 : E.R₂) m0
    simpa using ht
  rw [hφsymm, hT, hφ]

/-- Compatibility form of `constantDescent_FM2_genericEquiv` for separate
forward and inverse ring homomorphisms. -/
lemma constantDescent_FM2_generic
    (E : ExtendedCosimplicialRing)
    (σ σinv : E.R₂ →+* E.R₂) [RingHomInvPair σ σinv] [RingHomInvPair σinv σ]
    (hσπ₁ : σ.comp E.π₁ = E.π₁) (hσinvπ₁ : σinv.comp E.π₁ = E.π₁)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M
    (((Mdd.φ.symm.trans
      (baseChangeSemilinearSelf E.π₁ σ σinv hσπ₁ hσinvπ₁ Mdd.M)).trans Mdd.φ)
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  let e := RingHomInvPair.toRingEquiv σ σinv
  change letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    let Mdd : DescentDatum E.toCosimplicialRing := constantDescentDatum E M
    (((Mdd.φ.symm.trans
      (baseChangeSemilinearSelfEquiv E.π₁ e ⟨hσπ₁⟩ Mdd.M)).trans Mdd.φ)
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     (1 : E.R₂) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))
  exact constantDescent_FM2_genericEquiv E e ⟨hσπ₁⟩ M m

end Novikov.Descent.Abstract
