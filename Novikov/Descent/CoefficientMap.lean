module

public import Novikov.Descent.Abstract.BaseChange.Constant
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (composition)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.Descent.Basic
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (coefficient modules)
public import Novikov.Series.Ring -- shake: keep (coefficient maps)
public import Novikov.Series.Substitute -- shake: keep (naturality of face substitutions)

/-!
# Coefficient maps on Novikov descent rings

A coefficient homomorphism acts on all levels, for any additive exponent monoid. The real
specializations are used in the comparison with isocrystals and in deformation arguments.
-/

@[expose] public section

open Novikov.Descent.Abstract Novikov.LinearAlgebra

namespace Novikov.Descent

universe u v

variable {S : Type v} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)
  {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- Apply a homomorphism of coefficient rings at each level. -/
@[simps]
noncomputable def coefficientCHom (f : A →+* B) :
    (novikovCosimplicialRing Γ A).Hom (novikovCosimplicialRing Γ B) where
  f₁ := mapRingHom f
  f₂ := mapRingHom f
  f₃ := mapRingHom f
  comm_π₁ := RingHom.ext (mapRingHom_substitute f _)
  comm_π₂ := RingHom.ext (mapRingHom_substitute f _)
  comm_π₁₂ := RingHom.ext (mapRingHom_substitute f _)
  comm_π₁₃ := RingHom.ext (mapRingHom_substitute f _)
  comm_π₂₃ := RingHom.ext (mapRingHom_substitute f _)

/-- At level zero the coefficient map is `f` itself. -/
@[simps f₀ toCosimplicialRingHom]
noncomputable def coefficientExtendedCHom (f : A →+* B) :
    (novikovExtendedCosimplicialRing Γ A).Hom (novikovExtendedCosimplicialRing Γ B) where
  toCosimplicialRingHom := coefficientCHom Γ f
  f₀ := f
  comm_π₀ := mapRingHom_comp_algebraMapNovikov f

lemma coefficientCHom_comp (f : A →+* B) (g : B →+* C) :
    coefficientCHom Γ (g.comp f) = (coefficientCHom Γ g).comp (coefficientCHom Γ f) :=
  CosimplicialRing.Hom.ext (mapRingHom_comp f g) (mapRingHom_comp f g) (mapRingHom_comp f g)

/-- The coefficient map for real exponents. -/
noncomputable abbrev realCCoeffHom (f : A →+* B) : (realC A).Hom (realC B) :=
  coefficientCHom (⊤ : AddSubgroup ℝ) f

/-- The extended coefficient map for real exponents. -/
noncomputable abbrev realExtendedCoeffHom (f : A →+* B) :=
  coefficientExtendedCHom (⊤ : AddSubgroup ℝ) f

/-- Constant descent commutes with extension of the coefficient ring. -/
noncomputable def vectToNovikovDescentBaseChangeIso {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, u} A) :
    ((vectToNovikovDescent Γ A).obj P).baseChange (coefficientCHom Γ f) ≅
      (vectToNovikovDescent Γ B).obj (P.baseChange f) :=
  DescentDatum.constantBaseChangeIso (coefficientExtendedCHom Γ f) P

/-- Iterated coefficient base change agrees with base change along the composite. -/
noncomputable def novikovDescentBaseChangeCompIso {Γ : S} {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (M : NovikovDescentDatum.{v, u, u} Γ A) :
    (M.baseChange (coefficientCHom Γ f)).baseChange (coefficientCHom Γ g) ≅
      M.baseChange (coefficientCHom Γ (g.comp f)) := by
  rw [coefficientCHom_comp]
  exact M.baseChangeCompIso _ _

end Novikov.Descent
