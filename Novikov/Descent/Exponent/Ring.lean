module

public import Novikov.Descent.Basic -- shake: keep (Novikov cosimplicial rings)
public import Novikov.Descent.Abstract.ConstantBaseChange.Naturality
public import Novikov.Descent.Abstract.ConstantBaseChange.Comparison -- shake: keep (tensor formula)
public import Novikov.Series.Exponent

/-!
# Inclusion of Novikov exponent rings

This file packages extension by zero from exponents in an additive submonoid
`Γ ⊆ ℝ` to arbitrary real exponents as a homomorphism of the Novikov
cosimplicial rings.  It also defines the resulting base-change functor on
descent data.
-/

@[expose] public section

namespace Novikov.Descent

open CategoryTheory Novikov TensorProduct
open Novikov.Descent.Abstract Novikov.LinearAlgebra

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
variable (Γ : S)

/-- The inclusion of `Γ`-exponent Novikov rings into real-exponent Novikov
rings as a homomorphism of cosimplicial rings. -/
noncomputable def exponentInclusionCHom (A : Type*) [CommRing A] :
    CosimplicialRingHom (novikovCosimplicialRing Γ A)
      (novikovCosimplicialRing (⊤ : AddSubgroup ℝ) A) where
  f₁ := extendExponentsRingHom (exponentsToReal Γ)
  f₂ := extendExponentsRingHom (exponentsToReal Γ)
  f₃ := extendExponentsRingHom (exponentsToReal Γ)
  comm_π₁ := by ext f; exact extendExponents_substitute (exponentsToReal Γ) _ f
  comm_π₂ := by ext f; exact extendExponents_substitute (exponentsToReal Γ) _ f
  comm_π₁₂ := by ext f; exact extendExponents_substitute (exponentsToReal Γ) _ f
  comm_π₁₃ := by ext f; exact extendExponents_substitute (exponentsToReal Γ) _ f
  comm_π₂₃ := by ext f; exact extendExponents_substitute (exponentsToReal Γ) _ f

@[simp]
lemma exponentInclusionCHom_f₁_apply (A : Type*) [CommRing A]
    (f : (novikovCosimplicialRing Γ A).R₁) :
    (exponentInclusionCHom Γ A).f₁ f = extendExponents (exponentsToReal Γ) f := rfl

@[simp]
lemma exponentInclusionCHom_f₂_apply (A : Type*) [CommRing A]
    (f : (novikovCosimplicialRing Γ A).R₂) :
    (exponentInclusionCHom Γ A).f₂ f = extendExponents (exponentsToReal Γ) f := rfl

@[simp]
lemma exponentInclusionCHom_f₃_apply (A : Type*) [CommRing A]
    (f : (novikovCosimplicialRing Γ A).R₃) :
    (exponentInclusionCHom Γ A).f₃ f = extendExponents (exponentsToReal Γ) f := rfl

lemma exponentInclusionCHom_f₁_injective (A : Type*) [CommRing A] :
    Function.Injective (exponentInclusionCHom Γ A).f₁ :=
  extendExponentsRingHom_injective (exponentsToReal Γ)

lemma exponentInclusionCHom_f₂_injective (A : Type*) [CommRing A] :
    Function.Injective (exponentInclusionCHom Γ A).f₂ :=
  extendExponentsRingHom_injective (exponentsToReal Γ)

lemma exponentInclusionCHom_f₃_injective (A : Type*) [CommRing A] :
    Function.Injective (exponentInclusionCHom Γ A).f₃ :=
  extendExponentsRingHom_injective (exponentsToReal Γ)

/-- The exponent inclusion as a homomorphism of extended cosimplicial rings;
its level-zero map is the identity on coefficients. -/
noncomputable def exponentInclusionExtendedCHom (A : Type*) [CommRing A] :
    ExtendedCosimplicialRingHom (novikovExtendedCosimplicialRing Γ A)
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A) where
  toCosimplicialRingHom := exponentInclusionCHom Γ A
  f₀ := RingHom.id A
  comm_π₀ := by
    ext a
    exact extendExponents_algebraMapNovikov (exponentsToReal Γ) a

/-- Base change of Novikov descent data from exponents in `Γ` to arbitrary real
exponents. -/
noncomputable def exponentBaseChangeFunctor (A : Type*) [CommRing A] :
    NovikovDescentDatum Γ A ⥤
      NovikovDescentDatum (⊤ : AddSubgroup ℝ) A :=
  baseChangeFunctor (exponentInclusionCHom Γ A)

/-- Base-changing a constant `Γ`-exponent descent datum to real exponents
recovers the corresponding constant real-exponent descent datum. -/
noncomputable def exponentConstantBaseChangeIso
    (A : Type*) [CommRing A] (P : FiniteProjectiveModule A) :
    ((vectToNovikovDescent Γ A).obj P).baseChange
        (exponentInclusionCHom Γ A) ≅
      (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P := by
  let F := exponentInclusionExtendedCHom Γ A
  exact (constantDescentDatumBaseChangeIso F P).trans
    ((constantDescentDatumFunctor
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A)).mapIso
        ((FiniteProjectiveModule.baseChangeIdIso A).app P))

/-- Naturality of the constant-object exponent-base-change comparison. -/
noncomputable def exponentConstantBaseChangeNatIso
    (A : Type*) [CommRing A] :
    (vectToNovikovDescent Γ A) ⋙ exponentBaseChangeFunctor Γ A ≅
      vectToNovikovDescent (⊤ : AddSubgroup ℝ) A := by
  let F := exponentInclusionExtendedCHom Γ A
  let G := constantDescentDatumFunctor
    (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A)
  let β := FiniteProjectiveModule.baseChangeIdIso A
  let γ :
      (FiniteProjectiveModule.baseChangeFunctor (RingHom.id A) ⋙ G) ≅
        ((𝟭 (FiniteProjectiveModule A)) ⋙ G) :=
    NatIso.ofComponents
      (fun P => G.mapIso (β.app P))
      (fun {P Q} f => by
        have h := congrArg (fun g => G.map g) (β.hom.naturality f)
        change G.map ((FiniteProjectiveModule.baseChangeFunctor (RingHom.id A)).map f) ≫
            G.map (β.hom.app Q) =
          G.map (β.hom.app P) ≫ G.map ((𝟭 (FiniteProjectiveModule A)).map f)
        exact (G.map_comp _ _).symm.trans (h.trans (G.map_comp _ _)))
  exact (constantDescentDatumBaseChangeNatIso F).trans γ

/-- The forward component of the exponent-inclusion natural comparison is the
objectwise comparison. -/
@[simp]
lemma exponentConstantBaseChangeNatIso_hom_app
    (A : Type*) [CommRing A] (P : FiniteProjectiveModule A) :
    (exponentConstantBaseChangeNatIso Γ A).hom.app P =
      (exponentConstantBaseChangeIso Γ A P).hom := by
  rfl

/-- The inverse component of the exponent-inclusion natural comparison is the
objectwise inverse comparison. -/
@[simp]
lemma exponentConstantBaseChangeNatIso_inv_app
    (A : Type*) [CommRing A] (P : FiniteProjectiveModule A) :
    (exponentConstantBaseChangeNatIso Γ A).inv.app P =
      (exponentConstantBaseChangeIso Γ A P).inv := by
  rfl

/-- The forward exponent-inclusion comparison satisfies its named naturality
formula on finite-projective morphisms. -/
lemma exponentConstantBaseChangeNatIso_naturality
    (A : Type*) [CommRing A]
    (P Q : FiniteProjectiveModule A) (f : P ⟶ Q) :
    ((vectToNovikovDescent Γ A) ⋙ exponentBaseChangeFunctor Γ A).map f ≫
        (exponentConstantBaseChangeNatIso Γ A).hom.app Q =
      (exponentConstantBaseChangeNatIso Γ A).hom.app P ≫
        (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).map f :=
  (exponentConstantBaseChangeNatIso Γ A).hom.naturality f

@[simp]
lemma exponentConstantBaseChangeIso_hom_tmul
    (A : Type*) [CommRing A] (P : FiniteProjectiveModule A)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) Unit A)
    (t : NovikovSeries Γ Unit A) (p : P.M) :
    (exponentConstantBaseChangeIso Γ A P).hom.toLinearMap
        (by
          let E := novikovExtendedCosimplicialRing Γ A
          let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
          let F := exponentInclusionExtendedCHom Γ A
          letI : Module E.R₀ P.M := by
            change Module A P.M
            infer_instance
          letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
          letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra
          change D.R₁ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M)
          exact s ⊗ₜ[E.R₁] (t ⊗ₜ[E.R₀] p)) =
      (by
        let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
        letI : Module D.R₀ P.M := by
          change Module A P.M
          infer_instance
        letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
        change D.R₁ ⊗[D.R₀] P.M
        exact (extendExponents (exponentsToReal Γ) t * s) ⊗ₜ[D.R₀] p) := by
  dsimp only [exponentConstantBaseChangeIso, Iso.trans_hom]
  let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
  let : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
  let : Algebra A D.R₁ := by
    change Algebra D.R₀ D.R₁
    infer_instance
  change (LinearMap.baseChange D.R₁
      ((FiniteProjectiveModule.baseChangeIdIso A).app P).hom)
    ((constantDescentDatumBaseChangeEquiv
      (exponentInclusionExtendedCHom Γ A) P) _) = _
  have hbase := constantDescentDatumBaseChangeEquiv_tmul
    (exponentInclusionExtendedCHom Γ A) P s t p
  erw [hbase]
  erw [LinearMap.baseChange_tmul]
  congr 1
  change (TensorProduct.lid A P.M) (1 ⊗ₜ[A] p) = p
  simp

/-- The inverse application formula for the exponent-inclusion constant
base-change comparison. -/
lemma exponentConstantBaseChangeIso_inv_tmul
    (A : Type*) [CommRing A] (P : FiniteProjectiveModule A)
    (s : NovikovSeries (⊤ : AddSubgroup ℝ) Unit A) (p : P.M) :
    (exponentConstantBaseChangeIso Γ A P).inv.toLinearMap
        (by
          let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
          letI : Module D.R₀ P.M := by
            change Module A P.M
            infer_instance
          letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
          change D.R₁ ⊗[D.R₀] P.M
          exact s ⊗ₜ[D.R₀] p) =
      (by
        let E := novikovExtendedCosimplicialRing Γ A
        let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
        let F := exponentInclusionExtendedCHom Γ A
        letI : Module E.R₀ P.M := by
          change Module A P.M
          infer_instance
        letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
        letI : Algebra E.R₁ D.R₁ := F.f₁.toAlgebra
        change D.R₁ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] P.M)
        exact (s ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] p))) := by
  let I := exponentConstantBaseChangeIso Γ A P
  have hinj : Function.Injective I.hom.toLinearMap := by
    intro x y hxy
    have hx := LinearMap.congr_fun
      (congrArg DescentDatum.Hom.toLinearMap I.hom_inv_id) x
    have hy := LinearMap.congr_fun
      (congrArg DescentDatum.Hom.toLinearMap I.hom_inv_id) y
    calc
      x = I.inv.toLinearMap (I.hom.toLinearMap x) := hx.symm
      _ = I.inv.toLinearMap (I.hom.toLinearMap y) := congrArg _ hxy
      _ = y := hy
  apply hinj
  have hleft := LinearMap.congr_fun
    (congrArg DescentDatum.Hom.toLinearMap I.inv_hom_id)
    (by
      let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
      letI : Module D.R₀ P.M := by
        change Module A P.M
        infer_instance
      letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
      change D.R₁ ⊗[D.R₀] P.M
      exact s ⊗ₜ[D.R₀] p)
  change I.hom.toLinearMap (I.inv.toLinearMap _) = _
  have hleft' : I.hom.toLinearMap (I.inv.toLinearMap
      (by
        let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
        letI : Module D.R₀ P.M := by
          change Module A P.M
          infer_instance
        letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
        change D.R₁ ⊗[D.R₀] P.M
        exact s ⊗ₜ[D.R₀] p)) =
      (by
        let D := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
        letI : Module D.R₀ P.M := by
          change Module A P.M
          infer_instance
        letI : Algebra D.R₀ D.R₁ := D.π₀.toAlgebra
        change D.R₁ ⊗[D.R₀] P.M
        exact s ⊗ₜ[D.R₀] p) := by
    simpa only [DescentDatum.comp_toLinearMap, LinearMap.comp_apply,
      DescentDatum.id_toLinearMap, LinearMap.id_apply] using hleft
  rw [hleft']
  erw [exponentConstantBaseChangeIso_hom_tmul Γ A P s 1 p]
  with_reducible erw [extendExponents_one (exponentsToReal Γ)]
  rw [one_mul]

end Novikov.Descent
