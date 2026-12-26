module

public import Novikov.Descent.Abstract.Constant -- shake: keep (fixed sections as a module)
public import Novikov.Descent.Abstract.FullFaithful -- shake: keep (fixed-section evaluation)
public import Novikov.Descent.Basic -- shake: keep (constant functor)
public import Novikov.Descent.Constant
public import Novikov.Descent.FullFaithful
public import Novikov.Descent.Isocrystal -- shake: keep (associated isocrystal)
public import Novikov.Isocrystal.Constant -- shake: keep (constancy)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (unit of scalar extension)
public import Novikov.LinearAlgebra.Projective -- shake: keep (bundled coefficient module)

/-!
# Recognizing and reconstructing constant Novikov descent data

For constant data the coefficient module can be taken to be the fixed sections, with the
evaluation isomorphism in place of a chosen trivialization. In the real case the fully
faithful associated-isocrystal functor detects constancy.
-/

@[expose] public section

open CategoryTheory Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

universe u

section

variable {S : Type} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}
  {A : Type u} [CommRing A] {M : NovikovDescentDatum.{0, u, u} Γ A}

namespace NovikovDescentDatum.IsConstant

/-- The canonical finite projective coefficient module of a constant datum. -/
noncomputable def fixedSectionsModule (h : NovikovDescentDatum.IsConstant Γ A M) :
    FiniteProjectiveModule.{u, u} A :=
  let E := novikovExtendedCosimplicialRing Γ A
  let hp := h.finite_projective_fixedSections
    (novikovExtendedCosimplicialRing_equalizer_bijective Γ A)
  show FiniteProjectiveModule E.R₀ from
    { M := M.fixedSectionsSubmodule E
      instFinite := hp.1
      instProjective := hp.2 }

/-- Evaluation identifies the constant object on the fixed sections with the given datum. -/
noncomputable def fixedSectionsIso (h : NovikovDescentDatum.IsConstant Γ A M) :
    (vectToNovikovDescent Γ A).obj h.fixedSectionsModule ≅ M := by
  have he := novikovExtendedCosimplicialRing_equalizer_bijective Γ A
  obtain ⟨hf, hp⟩ := h.finite_projective_fixedSections he
  have := (DescentDatum.isConstant_iff_isIso_fixedSectionsEval he).mp h
  exact (asIso (DescentDatum.fixedSectionsEval (novikovExtendedCosimplicialRing Γ A) M) : _)

@[simp]
lemma fixedSectionsIso_hom_unit (h : NovikovDescentDatum.IsConstant Γ A M)
    (x : M.fixedSectionsSubmodule (novikovExtendedCosimplicialRing Γ A)) :
    let E := novikovExtendedCosimplicialRing Γ A
    h.fixedSectionsIso.hom (baseChangeUnit (M := ↥(M.fixedSectionsSubmodule E)) E.π₀ x) =
      x.val := by
  obtain ⟨hf, hp⟩ := h.finite_projective_fixedSections
    (novikovExtendedCosimplicialRing_equalizer_bijective Γ A)
  exact DescentDatum.fixedSectionsEval_unit (novikovExtendedCosimplicialRing Γ A) M x

end NovikovDescentDatum.IsConstant

/-- Full faithfulness is unconditional, so it suffices to prove constancy objectwise. -/
theorem vectToNovikovDescent_isEquivalence_of_isConstant
    (h : ∀ M : NovikovDescentDatum.{0, u, u} Γ A, NovikovDescentDatum.IsConstant Γ A M) :
    (vectToNovikovDescent.{0, u, u} Γ A).IsEquivalence :=
  let ff := vectToNovikovDescentFullyFaithful.{0, u, u} Γ A
  ⟨ff.faithful, ff.full, ⟨h⟩⟩

end

local notation "Γ" => (⊤ : AddSubgroup ℝ)

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]

/-- Associated isocrystals preserve and reflect constancy. -/
theorem isConstant_descentToIsocrystal_obj_iff (M : NovikovDescentDatum.{0, u, u} Γ A) :
    ((descentToIsocrystal.{u, u} (Λ := Λ) A).obj M).IsConstant ↔
      NovikovDescentDatum.IsConstant Γ A M := by
  let α := descentToIsocrystalCompVectToNovikovDescentIso.{u, u} (Λ := Λ) (A := A)
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    exact ⟨P, ⟨(descentToIsocrystalFullyFaithful.{u, u} (Λ := Λ) (A := A)).preimageIso
      (α.app P ≪≫ e)⟩⟩
  · rintro ⟨P, ⟨e⟩⟩
    exact ⟨P, ⟨(α.app P).symm ≪≫ (descentToIsocrystal (Λ := Λ) A).mapIso e⟩⟩

/-- Constancy of every associated isocrystal suffices for the descent equivalence. -/
theorem vectToNovikovDescent_isEquivalence_of_isConstant_descentToIsocrystal
    (h : ∀ M : NovikovDescentDatum.{0, u, u} Γ A,
      ((descentToIsocrystal.{u, u} (Λ := Λ) A).obj M).IsConstant) :
    (vectToNovikovDescent.{0, u, u} Γ A).IsEquivalence :=
  vectToNovikovDescent_isEquivalence_of_isConstant fun M =>
    (isConstant_descentToIsocrystal_obj_iff (Λ := Λ) M).mp (h M)

end Novikov.Descent
