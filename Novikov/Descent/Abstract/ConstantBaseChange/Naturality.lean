module

public import Novikov.Descent.Abstract.ConstantBaseChange.Comparison
public import Novikov.Descent.Abstract.Constant.Functor
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (scalar extension)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension)
import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (naturality of the square)
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (coefficient functor)

/-!
# Naturality of base change for constant descent
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

universe u

variable {E D : ExtendedCosimplicialRing.{u, u, u, u}}

/-- Naturality of the carrier comparison between base-changed constant descent
and constant descent of a base-changed finite-projective module. -/
lemma constantDescentDatumBaseChangeEquiv_naturality
    (F : ExtendedCosimplicialRingHom E D)
    (P Q : FiniteProjectiveModule.{u, u} E.R₀) (f : P ⟶ Q) :
    (constantDescentDatumBaseChangeEquiv F Q).toLinearMap ∘ₗ
        baseChangeMap F.f₁
          (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
           LinearMap.baseChange E.R₁ f) =
      (letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
       LinearMap.baseChange D.R₁
        (letI : Algebra E.R₀ D.R₀ := F.f₀.toAlgebra
         LinearMap.baseChange D.R₀ f)) ∘ₗ
        (constantDescentDatumBaseChangeEquiv F P).toLinearMap := by
  exact baseChangeSquare_naturality E.π₀ F.f₀ F.f₁ D.π₀ F.comm_π₀ f

/-- Constant descent commutes naturally with base change of the coefficient
ring and the extended cosimplicial ring. -/
noncomputable def constantDescentDatumBaseChangeNatIso
    (F : ExtendedCosimplicialRingHom E D) :
    (constantDescentDatumFunctor E :
        FiniteProjectiveModule.{u, u} E.R₀ ⥤
          DescentDatum.{u, u, u, u} E.toCosimplicialRing) ⋙
        (baseChangeFunctor F.toCosimplicialRingHom :
          DescentDatum.{u, u, u, u} E.toCosimplicialRing ⥤
            DescentDatum.{u, u, u, u} D.toCosimplicialRing) ≅
      (FiniteProjectiveModule.baseChangeFunctor F.f₀ :
        FiniteProjectiveModule.{u, u} E.R₀ ⥤
          FiniteProjectiveModule.{u, u} D.R₀) ⋙
        (constantDescentDatumFunctor D :
          FiniteProjectiveModule.{u, u} D.R₀ ⥤
            DescentDatum.{u, u, u, u} D.toCosimplicialRing) :=
  NatIso.ofComponents
    (fun P => constantDescentDatumBaseChangeIso F P)
    (fun {P Q} f => by
      apply DescentDatum.hom_ext
      change (constantDescentDatumBaseChangeEquiv F Q).toLinearMap ∘ₗ
          baseChangeMap F.f₁
            (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
             LinearMap.baseChange E.R₁ f) =
        (letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
         LinearMap.baseChange D.R₁
          (letI : Algebra E.R₀ D.R₀ := F.f₀.toAlgebra
           LinearMap.baseChange D.R₀ f)) ∘ₗ
          (constantDescentDatumBaseChangeEquiv F P).toLinearMap
      exact constantDescentDatumBaseChangeEquiv_naturality F P Q f)

/-- The forward component of the constant-descent base-change natural
isomorphism is the objectwise comparison. -/
@[simp]
lemma constantDescentDatumBaseChangeNatIso_hom_app
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule.{u, u} E.R₀) :
    (constantDescentDatumBaseChangeNatIso F).hom.app P =
      (constantDescentDatumBaseChangeIso F P).hom :=
  rfl

/-- The inverse component of the constant-descent base-change natural
isomorphism is the inverse objectwise comparison. -/
@[simp]
lemma constantDescentDatumBaseChangeNatIso_inv_app
    (F : ExtendedCosimplicialRingHom E D)
    (P : FiniteProjectiveModule.{u, u} E.R₀) :
    (constantDescentDatumBaseChangeNatIso F).inv.app P =
      (constantDescentDatumBaseChangeIso F P).inv :=
  rfl

end Novikov.Descent.Abstract
