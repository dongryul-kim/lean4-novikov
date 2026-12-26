module

public import Novikov.Descent.Abstract.BaseChange.Constant
public import Novikov.Descent.Basic
public import Novikov.Series.Product
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)

/-!
# Coefficient maps on real Novikov descent rings

A homomorphism of coefficient rings induces a homomorphism between the real
Novikov cosimplicial rings by applying it coefficientwise in every degree.
-/

@[expose] public section

open Novikov.Descent.Abstract

namespace Novikov.Descent

open Novikov.LinearAlgebra

universe u v

/-- The coefficientwise homomorphism between real Novikov cosimplicial rings
induced by a homomorphism of coefficient rings. -/
noncomputable def realCCoeffHom {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    CosimplicialRing.Hom (realC A) (realC B) where
  f₁ := Novikov.mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f
  f₂ := Novikov.mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) f
  f₃ := Novikov.mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 3) f
  comm_π₁ := by
    ext x
    change Novikov.mapRingHom f (Novikov.substitute (fun _ : Unit => (0 : Fin 2)) x) =
      Novikov.substitute (fun _ : Unit => (0 : Fin 2)) (Novikov.mapRingHom f x)
    exact Novikov.mapRingHom_substitute
      (Γ := (⊤ : AddSubgroup ℝ)) f (fun _ : Unit => (0 : Fin 2)) x
  comm_π₂ := by
    ext x
    change Novikov.mapRingHom f (Novikov.substitute (fun _ : Unit => (1 : Fin 2)) x) =
      Novikov.substitute (fun _ : Unit => (1 : Fin 2)) (Novikov.mapRingHom f x)
    exact Novikov.mapRingHom_substitute
      (Γ := (⊤ : AddSubgroup ℝ)) f (fun _ : Unit => (1 : Fin 2)) x
  comm_π₁₂ := by
    ext x
    change Novikov.mapRingHom f (Novikov.substitute Fin.castSucc x) =
      Novikov.substitute Fin.castSucc (Novikov.mapRingHom f x)
    exact Novikov.mapRingHom_substitute (Γ := (⊤ : AddSubgroup ℝ)) f Fin.castSucc x
  comm_π₁₃ := by
    ext x
    change Novikov.mapRingHom f (Novikov.substitute (Fin.succAbove 1) x) =
      Novikov.substitute (Fin.succAbove 1) (Novikov.mapRingHom f x)
    exact Novikov.mapRingHom_substitute
      (Γ := (⊤ : AddSubgroup ℝ)) f (Fin.succAbove 1) x
  comm_π₂₃ := by
    ext x
    change Novikov.mapRingHom f (Novikov.substitute Fin.succ x) =
      Novikov.substitute Fin.succ (Novikov.mapRingHom f x)
    exact Novikov.mapRingHom_substitute (Γ := (⊤ : AddSubgroup ℝ)) f Fin.succ x

/-- The coefficientwise morphism of extended real Novikov cosimplicial rings. -/
noncomputable def realExtendedCoeffHom {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    ExtendedCosimplicialRing.Hom
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A)
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) B) where
  toCosimplicialRingHom := realCCoeffHom f
  f₀ := f
  comm_π₀ := Novikov.mapRingHom_comp_algebraMapNovikov f

@[simp]
lemma realExtendedCoeffHom_f₀ {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realExtendedCoeffHom f).f₀ = f := rfl

@[simp]
lemma realExtendedCoeffHom_toCosimplicialRingHom {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realExtendedCoeffHom f).toCosimplicialRingHom = realCCoeffHom f := rfl

@[simp]
lemma realExtendedCoeffHom_f₁ {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realExtendedCoeffHom f).f₁ = (realCCoeffHom f).f₁ := rfl

@[simp]
lemma realExtendedCoeffHom_f₂ {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realExtendedCoeffHom f).f₂ = (realCCoeffHom f).f₂ := rfl

@[simp]
lemma realExtendedCoeffHom_f₃ {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realExtendedCoeffHom f).f₃ = (realCCoeffHom f).f₃ := rfl

@[simp]
lemma realCCoeffHom_f₁ {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realCCoeffHom f).f₁ =
      Novikov.mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f := rfl

@[simp]
lemma realCCoeffHom_f₂ {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realCCoeffHom f).f₂ =
      Novikov.mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) f := rfl

@[simp]
lemma realCCoeffHom_f₃ {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    (realCCoeffHom f).f₃ =
      Novikov.mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 3) f := rfl

/-- Cosimplicial coefficient maps preserve composition. -/
lemma realCCoeffHom_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    realCCoeffHom (g.comp f) =
      (realCCoeffHom g).comp (realCCoeffHom f) := by
  apply CosimplicialRing.Hom.ext <;>
    simp only [realCCoeffHom_f₁, realCCoeffHom_f₂,
      realCCoeffHom_f₃, CosimplicialRing.Hom.comp_f₁,
      CosimplicialRing.Hom.comp_f₂, CosimplicialRing.Hom.comp_f₃]
  · exact Novikov.mapRingHom_comp f g
  · exact Novikov.mapRingHom_comp f g
  · exact Novikov.mapRingHom_comp f g

/-- Iterated coefficient base change of real Novikov descent data agrees with
base change along the composite coefficient map. -/
noncomputable def novikovDescentBaseChangeCompIso
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) A) :
    (M.baseChange (realCCoeffHom f)).baseChange (realCCoeffHom g) ≅
      M.baseChange (realCCoeffHom (g.comp f)) := by
  rw [realCCoeffHom_comp f g]
  exact M.baseChangeCompIso (realCCoeffHom f) (realCCoeffHom g)

/-- Constant real Novikov descent commutes with coefficient base change. -/
noncomputable def vectToNovikovDescentBaseChangeIso
    {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : FiniteProjectiveModule.{u, u} A) :
    ((vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) A).obj P).baseChange
        (realCCoeffHom f) ≅
      (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) B).obj
        (P.baseChange f) := by
  exact DescentDatum.constantBaseChangeIso (realExtendedCoeffHom f) P

end Novikov.Descent
