module

public import Novikov.Descent.Abstract.BaseChange.FixedSections
public import Novikov.Descent.Abstract.BaseChange.InternalHom
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (fixed sections)
public import Novikov.Descent.Abstract.Basic -- shake: keep (fixed sections)
public import Novikov.Descent.Abstract.InternalHom -- shake: keep (Hom as fixed sections)
public import Novikov.Descent.Basic -- shake: keep (face maps)
public import Novikov.Descent.Exponent.Ring
public import Novikov.Series.Basic -- shake: keep (series and coefficients)
public import Novikov.Series.Exponent -- shake: keep (image of extension by zero)
import Novikov.Descent.Transition
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of exponent extension

A nonzero coefficient of a solution of the scalar transition equation must occur in the
first coordinate of the transition matrix. Thus fixed sections acquire no new exponents.
Applying this to the internal Hom lifts morphisms, and hence isomorphisms, uniquely.
-/

@[expose] public section

open CategoryTheory Novikov.Descent.Abstract Novikov.Descent.Abstract.DescentDatum

namespace Novikov.Descent

variable {S T : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] [SetLike T ℝ] [AddSubmonoidClass T ℝ]
  {Γ : S} {Δ : T} (h : (Γ : Set ℝ) ⊆ Δ) (A : Type*) [CommRing A]

/-- A scalar transition matrix supported in `Γ` forces the same support on each coordinate. -/
lemma hasExponentSupport_of_transition {J : Type*} [Fintype J]
    (a : J → J → NovikovSeries Γ (Fin 2) A) (g : J → NovikovSeries Δ Unit A)
    (hg : ∀ j, (novikovCosimplicialRing Δ A).π₁ (g j) =
      ∑ k, (exponentInclusionCHom h A).f₂ (a j k) * (novikovCosimplicialRing Δ A).π₂ (g k))
    (j : J) : HasExponentSupport Γ (g j) := by
  intro d hd i
  obtain ⟨k, p, _, hp, _, hx, _⟩ := exists_transition_exponent (Γ := Δ) (A := A) g
    (fun k => (exponentInclusionCHom h A).f₂ (a j k)) (hg j) hd
  rw [Subsingleton.elim i (), ← hx]
  exact hasExponentSupport_extendExponents h (a j k) p hp 0

variable (M N : NovikovDescentDatum Γ A)

/-- Extending exponents neither creates nor identifies fixed sections. -/
theorem bijective_baseChangeFixedSections_exponentInclusion :
    Function.Bijective (M.baseChangeFixedSections (exponentInclusionCHom h A)) := by
  refine M.bijective_baseChangeFixedSections_of_transition (exponentInclusionCHom h A)
    (extendExponentsRingHom_injective h) (extendExponentsRingHom_injective h) ?_
  intro n a g hg j
  exact (mem_range_extendExponents_iff h (g j)).mpr (hasExponentSupport_of_transition h A a g hg j)

/-- The fixed-section equivalence induced by extending exponents. -/
noncomputable def exponentFixedSectionsEquiv :
    M.fixedSections ≃+ (M.baseChange (exponentInclusionCHom h A)).fixedSections :=
  AddEquiv.ofBijective _ (bijective_baseChangeFixedSections_exponentInclusion h A M)

@[simp]
lemma exponentFixedSectionsEquiv_apply (x : M.fixedSections) :
    exponentFixedSectionsEquiv h A M x = M.baseChangeFixedSections (exponentInclusionCHom h A) x :=
  rfl

/-- Morphisms can be constructed and compared after extending exponents. -/
noncomputable def exponentBaseChangeFunctor.homEquiv :
    (M ⟶ N) ≃ ((exponentBaseChangeFunctor h A).obj M ⟶ (exponentBaseChangeFunctor h A).obj N) :=
  (homAddEquivFixedSections M N).toEquiv.trans <|
    (exponentFixedSectionsEquiv h A (M.internalHom N)).toEquiv.trans
      ((exponentInclusionCHom h A).fixedSectionsBaseChangeInternalHomEquiv M N).toEquiv

@[simp]
lemma exponentBaseChangeFunctor.homEquiv_apply (f : M ⟶ N) :
    exponentBaseChangeFunctor.homEquiv h A M N f = (exponentBaseChangeFunctor h A).map f :=
  (exponentInclusionCHom h A).fixedSectionsBaseChangeInternalHomEquiv_apply M N f

/-- Extension along any inclusion of additive exponent monoids is fully faithful. -/
noncomputable def exponentBaseChangeFunctor.fullyFaithful :
    (exponentBaseChangeFunctor h A).FullyFaithful where
  preimage {M N} := (exponentBaseChangeFunctor.homEquiv h A M N).symm
  map_preimage {M N} f := by
    rw [← exponentBaseChangeFunctor.homEquiv_apply]
    exact (exponentBaseChangeFunctor.homEquiv h A M N).apply_symm_apply f
  preimage_map {M N} f := by
    rw [← exponentBaseChangeFunctor.homEquiv_apply]
    exact (exponentBaseChangeFunctor.homEquiv h A M N).symm_apply_apply f

instance : (exponentBaseChangeFunctor h A).Full :=
  (exponentBaseChangeFunctor.fullyFaithful h A).full

instance : (exponentBaseChangeFunctor h A).Faithful :=
  (exponentBaseChangeFunctor.fullyFaithful h A).faithful

end Novikov.Descent
