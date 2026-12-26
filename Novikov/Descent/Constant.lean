module

public import Novikov.Descent.Basic -- shake: keep (direct API dependency)
public import Novikov.Descent.Isocrystal
public import Novikov.Descent.Isocrystal.DescendedFrobenius -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Basic -- shake: keep (direct API dependency)
public import Novikov.Isocrystal.Constant
public import Novikov.Isocrystal.Equiv
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (ambient algebra action)
public import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
public import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
public import Novikov.Series.Ring -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.ExtendedRightAction -- shake: keep (direct API dependency)
import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear action)
import Novikov.LinearAlgebra.Semilinear.Coherence -- shake: keep (ambient algebra action)
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Constant descent data recover constant isocrystals

The constant descent datum uses the scalar action induced by `algebraMapNovikov`, whereas
`ConstIsocrystal` uses the coefficientwise action. `baseChangeAlongAlgebraMapEquiv` compares
these presentations without transporting a tensor product along an instance equality.
The abstract formula for the descended action on a constant datum shows that this comparison
commutes with Frobenius. Its naturality is the naturality of scalar extension.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]
variable {A : Type*} [CommRing A]

open NovikovIsocrystal

/-- The explicit and coefficientwise algebra structures agree. -/
lemma algebraMapNovikov_toAlgebra_eq :
    (Novikov.algebraMapNovikov
        (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := A)).toAlgebra
      = (Novikov.novikovAlgebra : Algebra A (RealNovikovSeries A)) :=
  toAlgebra_algebraMap

/-- The explicit scalar action used on the constant descent datum. This is not an
instance, so it can be used alongside the coefficientwise action. -/
@[reducible] noncomputable def cmpMod : Module A (RealNovikovSeries A) :=
  (Novikov.algebraMapNovikov
    (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) (A := A)).toAlgebra.toModule

/-- The explicit scalar action agrees with the coefficientwise action. -/
lemma cmpMod_eq :
    (cmpMod : Module A (RealNovikovSeries A)) = Novikov.novikovAlgebra.toModule :=
  congrArg (fun a => @Algebra.toModule A (RealNovikovSeries A) _ _ a)
    algebraMapNovikov_toAlgebra_eq

/-- The `A`-linear identity equivalence for any two equal module structures on the series.
For the comparison of the two constant objects, use the series-linear `cmpEquiv`. -/
noncomputable def idTensorAEquiv (P : FiniteProjectiveModule A)
    (m1 m2 : Module A (RealNovikovSeries A)) (h : m1 = m2) :
    (@TensorProduct A _ (RealNovikovSeries A) P.M _ _ m1 _) ≃ₗ[A]
      (@TensorProduct A _ (RealNovikovSeries A) P.M _ _ m2 _) := by
  subst h
  exact LinearEquiv.refl _ _

@[simp]
lemma idTensorAEquiv_tmul (P : FiniteProjectiveModule A)
    (m1 m2 : Module A (RealNovikovSeries A)) (h : m1 = m2)
    (r : RealNovikovSeries A) (p : P.M) :
    idTensorAEquiv P m1 m2 h
        (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ m1 _ r p) =
      (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ m2 _ r p) := by
  subst h
  rfl

@[simp]
lemma idTensorAEquiv_symm_tmul (P : FiniteProjectiveModule A)
    (m1 m2 : Module A (RealNovikovSeries A)) (h : m1 = m2)
    (r : RealNovikovSeries A) (p : P.M) :
    (idTensorAEquiv P m1 m2 h).symm
        (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ m2 _ r p) =
      (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ m1 _ r p) := by
  subst h
  rfl

/-- Compare the modules of the isocrystal of a constant descent datum and the
constant isocrystal of the same coefficient module. -/
noncomputable def cmpEquiv (P : FiniteProjectiveModule A) :
    ((descentToIsocrystal (Λ := Λ) A).obj
        ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P)).M ≃ₗ[RealNovikovSeries A]
      ((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).obj P).M :=
  baseChangeAlongAlgebraMapEquiv A (RealNovikovSeries A) P.M

@[simp]
lemma cmpEquiv_tmul (P : FiniteProjectiveModule A) (r : RealNovikovSeries A) (p : P.M) :
    cmpEquiv (Λ := Λ) P (@TensorProduct.tmul A _ _ P.M _ _ cmpMod _ r p) = r ⊗ₜ[A] p :=
  baseChangeAlongAlgebraMapEquiv_tmul A (RealNovikovSeries A) P.M r p

@[simp]
lemma cmpEquiv_symm_tmul (P : FiniteProjectiveModule A) (r : RealNovikovSeries A) (p : P.M) :
    (cmpEquiv (Λ := Λ) P).symm (r ⊗ₜ[A] p) =
      @TensorProduct.tmul A _ _ P.M _ _ cmpMod _ r p :=
  baseChangeAlongAlgebraMapEquiv_symm_tmul A (RealNovikovSeries A) P.M r p

private lemma descentFrobeniusToFun_constant (P : FiniteProjectiveModule A)
    (x : ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    descentFrobeniusToFun (Λ := Λ) A ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P) x =
      baseChangeSemilinearSelfEquiv (algebraMap A (RealNovikovSeries A))
        (frobeniusRingEquiv (Λ := Λ)) (realFrobeniusRightAction_σ₁_fixes_π₀ A) P.M x := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) A
  let a := realFrobeniusExtendedRightAction (Λ := Λ) A
  have h := @ExtendedCosimplicialRing.RightAction.descendedAction_constant E a
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    P.M inferInstance P.instModule P.instFinite P.instProjective
  exact DFunLike.congr_fun h x

/-- On a constant datum the descended action acts on the series factor alone. -/
lemma descentFrobeniusToFun_constant_tmul
    (P : FiniteProjectiveModule A) (r : RealNovikovSeries A) (p : P.M) :
    let Mdd := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    descentFrobeniusToFun (Λ := Λ) A Mdd
      ((@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ cmpMod _ r p) : Mdd.M) =
    ((@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ cmpMod _
      (frobeniusRingHom (Λ := Λ) (A := A) r) p) : Mdd.M) :=
  (descentFrobeniusToFun_constant (Λ := Λ) P _).trans
    (baseChangeSemilinearSelfEquiv_tmul (algebraMap A (RealNovikovSeries A))
      (frobeniusRingEquiv (Λ := Λ)) (realFrobeniusRightAction_σ₁_fixes_π₀ A) P.M r p)

/-- The descended Frobenius fixes the generator `1 ⊗ p` of the constant descent datum. -/
lemma descentFrobeniusToFun_constant_one_tmul
    (P : FiniteProjectiveModule A) (p : P.M) :
    let Mdd := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    descentFrobeniusToFun (Λ := Λ) A Mdd
      ((@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ cmpMod _
        (1 : RealNovikovSeries A) p) : Mdd.M) =
    ((@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _ cmpMod _
      (1 : RealNovikovSeries A) p) : Mdd.M) := by
  simpa only [map_one] using descentFrobeniusToFun_constant_tmul (Λ := Λ) P 1 p

lemma ConstIsocrystal_F_tmul
    (P : FiniteProjectiveModule A) (r : RealNovikovSeries A) (p : P.M) :
    ((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).obj P).frobeniusEquiv (r ⊗ₜ[A] p) =
      (frobeniusRingHom (Λ := Λ) (A := A) r) ⊗ₜ[A] p := by
  change TensorProduct.map (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id
      (r ⊗ₜ[A] p) = _
  rw [TensorProduct.map_tmul]
  rfl

lemma cmpEquiv_commute_frobenius (P : FiniteProjectiveModule A)
    (x : ((descentToIsocrystal (Λ := Λ) A).obj
        ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P)).M) :
    ((NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).obj P).frobeniusEquiv
        ((cmpEquiv (Λ := Λ) P).toLinearMap x) =
      (cmpEquiv (Λ := Λ) P).toLinearMap
        (((descentToIsocrystal (Λ := Λ) A).obj
          ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P)).frobeniusEquiv x) := by
  have h := baseChangeAlongAlgebraMapEquiv_semilinear A
    (frobeniusRingEquiv (Λ := Λ) (A := A)) (realFrobeniusRightAction_σ₁_fixes_π₀ A) P.M x
  exact h.trans (congrArg (cmpEquiv (Λ := Λ) P) (descentFrobeniusToFun_constant P x).symm)

/-- Objectwise compatibility iso: `descentToIsocrystal` of the constant descent
datum is the constant isocrystal. -/
noncomputable def descentToIsocrystalVectToNovikovDescentObjIso
    (P : FiniteProjectiveModule A) :
    (descentToIsocrystal (Λ := Λ) A).obj
        ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P) ≅
      (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).obj P :=
  NovikovIsocrystal.isoOfLinearEquiv (cmpEquiv P) (cmpEquiv_commute_frobenius P)

lemma descentToIsocrystal_vectToNovikovDescent_obj_iso_naturality
    (P Q : FiniteProjectiveModule A) (f : P ⟶ Q) :
    (descentToIsocrystalVectToNovikovDescentObjIso (Λ := Λ) P).hom ≫
        (NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A)).map f =
      (((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A) ⋙
          (descentToIsocrystal (Λ := Λ) A)).map f ≫
        (descentToIsocrystalVectToNovikovDescentObjIso (Λ := Λ) Q).hom) := by
  apply NovikovIsocrystal.Hom.ext
  exact baseChangeAlongAlgebraMapEquiv_naturality A (RealNovikovSeries A)
    (show P.M →ₗ[A] Q.M from f)

/-- The isocrystal associated to a constant descent datum is naturally isomorphic to the
constant isocrystal of the same finite projective module. -/
noncomputable def descentToIsocrystalCompVectToNovikovDescentIso :
    (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A) ⋙
        (descentToIsocrystal (Λ := Λ) A) ≅
      NovikovIsocrystal.vectToNovIsoc (Λ := Λ) (A := A) :=
  NatIso.ofComponents
    (fun P => descentToIsocrystalVectToNovikovDescentObjIso (Λ := Λ) P)
    (by
      intro P Q f
      exact (descentToIsocrystal_vectToNovikovDescent_obj_iso_naturality
        (Λ := Λ) P Q f).symm)

end Novikov.Descent
