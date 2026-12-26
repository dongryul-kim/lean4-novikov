module

import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (coefficient maps)
import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (commutative squares)
import Novikov.LinearAlgebra.BaseChange.HomConj -- shake: keep (conjugation)
import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)
import Novikov.LinearAlgebra.BaseChange.Split -- shake: keep (independent descent criteria)
import Novikov.LinearAlgebra.LinearMap -- shake: keep (Hom laws)
import Novikov.LinearAlgebra.Projective -- shake: keep (finite projective modules)
import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (underlying module)
import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (bundled Hom)
import Novikov.LinearAlgebra.Semilinear -- shake: keep (compatible automorphisms)
import Novikov.LinearAlgebra.Semilinear.BaseChange -- shake: keep (semilinear actions)
import Novikov.LinearAlgebra.Semilinear.Coherence -- shake: keep (iterated actions)
import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (ring maps)
import Novikov.Descent.Abstract.InternalHom -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Basic -- shake: keep (generator extensionality)
import Novikov.Descent.Abstract.Category -- shake: keep (underlying equivalence)
import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (scalar extension)
import Novikov.Descent.Abstract.BaseChange.Coherence -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Constant -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.BaseChange.Constant -- shake: keep (comparison)
import Novikov.Descent.Abstract.StructureSheaf -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Semilinear -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Effectiveness -- shake: keep (second-face equalizer)
import Novikov.Descent.Abstract.Recovery -- shake: keep (abstract recovery diagram)
import Novikov.Descent.Abstract.RightAction -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.RightActionBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.ExtendedRightAction -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.BaseChange.InternalHom -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Dual -- shake: keep (reflexivity)
import Novikov.Descent.Abstract.BaseChange.Dual -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Transport -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.FullFaithful -- shake: keep (direct API dependency)
import Novikov.Descent.CoefficientBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Constant -- shake: keep (constant comparison)
import Novikov.Descent.Exponent.Ring -- shake: keep (extension of constants)
import Novikov.Descent.Exponent.FullFaithful
import Novikov.Descent.SquareZero
import Novikov.Series.Module.Compatibility -- shake: keep (coefficient base change)
import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (direct API dependency)
import Novikov.Descent.Isocrystal.DescendedFrobenius -- shake: keep (direct API dependency)
import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (concrete effectiveness)
import Novikov.Descent.Normalization
import Novikov.Descent.Normalization.EndBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Constancy -- shake: keep (canonical fixed-section module)
import Novikov.Descent.Product
import Novikov.Descent.Product.Basic -- shake: keep (fiber functors)
import Novikov.Descent.Product.Field -- shake: keep (detection of constancy)
import Novikov.Descent.Product.FixedSections -- shake: keep (restriction equivalence)
import Novikov.Descent.Product.FullFaithful -- shake: keep (Hom equivalence)
import Novikov.Descent.Product.Support -- shake: keep (single transition)
import Novikov.Descent.CoefficientMap -- shake: keep (coefficient maps)
import Novikov.Series.Product -- shake: keep (coefficientwise image)
import Novikov.Descent.Recovery.Diagram -- shake: keep (recovery maps)
import Novikov.Descent.Recovery.FixedPoints -- shake: keep (fixed points)
import Novikov.Descent.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Ring -- shake: keep (coefficient maps and constant series)
import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)

/-!
# Descent API smoke tests

Compile examples of base change, duality, semilinear actions and Frobenius compatibility.
-/

namespace Novikov

section SplitBaseChange

open LinearAlgebra TensorProduct

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]

example (σ : S →ₗ[R] R) (h : σ 1 = 1) [Module.Finite S (S ⊗[R] M)] : Module.Finite R M :=
  finite_of_split_baseChange σ h

example (σ : S →ₗ[R] R) (h : σ 1 = 1) [Module.Projective S (S ⊗[R] M)] : Module.Projective R M :=
  projective_of_split_baseChange σ h

end SplitBaseChange

section HomConjugation

open LinearAlgebra Descent.Abstract

variable {R S M N : Type*} [CommRing R] [CommRing S]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
  [AddCommGroup N] [Module R N]

-- Conjugation and its pullback also work with arbitrary `N`.
example {T : Type*} [CommRing T] (f₁ f₂ : R →+* S) (g : S →+* T)
    (φM : baseChangeAlong f₁ M ≃ₗ[S] baseChangeAlong f₂ M)
    (φN : baseChangeAlong f₁ N ≃ₗ[S] baseChangeAlong f₂ N)
    (x : baseChangeAlong f₁ (M →ₗ[R] N)) (y : baseChangeAlong (g.comp f₁) (M →ₗ[R] N)) :
    (letI := f₂.toAlgebra
     homBaseChangeEquiv (R := R) (M := M) (N := N) S) (homConj f₁ f₂ M N φM φN x) =
      φN.toLinearMap ∘ₗ
        ((letI := f₁.toAlgebra
          homBaseChangeEquiv (R := R) (M := M) (N := N) S) x) ∘ₗ φM.symm.toLinearMap := by
  have _ := homBaseChangeEquiv_pullbackMap_homConj f₁ f₂ g rfl rfl M N φM φN y
  exact homBaseChangeEquiv_homConj f₁ f₂ M N φM φN x

end HomConjugation

section SemilinearBaseChange

open Descent.Abstract LinearAlgebra

variable {R S T M N : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {f : R →+* S} {g : S →+* T}
variable {σS : S ≃+* S} {σT : T ≃+* T}

example (hS : RingEquivFixes σS f) (φ : M →ₗ[R] N)
    (x : baseChangeAlong f M) :
    baseChangeSemilinearSelfEquiv f σS hS N (LinearAlgebra.baseChangeMap f φ x) =
      LinearAlgebra.baseChangeMap f φ (baseChangeSemilinearSelfEquiv f σS hS M x) :=
  baseChangeSemilinearSelfEquiv_baseChangeMap f σS hS φ x

example (hS : RingEquivFixes σS f) (hT : RingEquivFixes σT (g.comp f))
    (hST : RingEquivIntertwines σS σT g) (x : baseChangeAlong f M) :
    baseChangeAlongHom f g rfl M (baseChangeSemilinearSelfEquiv f σS hS M x) =
      baseChangeSemilinearSelfEquiv (g.comp f) σT hT M (baseChangeAlongHom f g rfl M x) :=
  baseChangeAlongHom_baseChangeSemilinearSelfEquiv f g σS σT rfl hS hT hST M x

example (hG : RingEquivFixes σT g)
    (y : baseChangeAlong g (baseChangeAlong f M)) :
    baseChangeSemilinearSelfEquiv (g.comp f) σT (hG.comp f) M
        (baseChangeAssoc f g M y) =
      baseChangeAssoc f g M
        (baseChangeSemilinearSelfEquiv g σT hG (baseChangeAlong f M) y) :=
  baseChangeSemilinearSelfEquiv_baseChange_assoc f g σT hG M y

example {f₁ f₂ : R →+* S} (hG : RingEquivFixes σT g)
    (φ : baseChangeAlong f₁ M ≃ₗ[S] baseChangeAlong f₂ N)
    (x : baseChangeAlong (g.comp f₁) M) :
    pullbackMap f₁ f₂ g rfl rfl M N φ
        (baseChangeSemilinearSelfEquiv (g.comp f₁) σT (hG.comp f₁) M x) =
      baseChangeSemilinearSelfEquiv (g.comp f₂) σT (hG.comp f₂) N
        (pullbackMap f₁ f₂ g rfl rfl M N φ x) :=
  pullbackMap_baseChangeSemilinearSelfEquiv f₁ f₂ g rfl rfl σT
    hG φ x

example (s : S) (x : baseChangeAlong f M) :
    baseChangeAlongHom f g rfl M (s • x) = g s • baseChangeAlongHom f g rfl M x :=
  map_smulₛₗ _ _ _

example {h : R →+* T} (hh : g.comp f = h) (m : M) :
    baseChangeAlongHom f g hh M (baseChangeUnit f m) = baseChangeUnit h m := by
  simp

example {r : T →+* S} (hr : r.comp g = RingHom.id S) :
    Function.Injective (baseChangeAlongHom f g rfl M) :=
  baseChangeAlongHom_injective_of_comp_eq_id f rfl hr M

example {P : Type*} [AddCommGroup P] [Module T P] {u v : baseChangeAlong f M →ₛₗ[g] P}
    (h : ∀ m, u (baseChangeUnit f m) = v (baseChangeUnit f m)) : u = v :=
  baseChange_ext f h

example (k : T →+* R) (x : baseChangeAlong f M) :
    baseChangeAlongHom (g.comp f) k rfl M (baseChangeAlongHom f g rfl M x) =
      baseChangeAlongHom f (k.comp g) rfl M x :=
  baseChangeAlongHom_comp f g k x

end SemilinearBaseChange

noncomputable section DescentCore

open CategoryTheory Descent.Abstract LinearAlgebra

universe u

variable {C D E H : CosimplicialRing.{u, u, u}}
variable {M N P : DescentDatum.{u, u, u, u} C}

example (F : CosimplicialRing.Hom C D) {m : M.M}
    (h : M.delta m = baseChangeUnit C.π₂ m) :
    (M.baseChange F).delta (baseChangeUnit F.f₁ m) =
      baseChangeUnit D.π₂ (baseChangeUnit F.f₁ m) :=
  DescentDatum.delta_baseChange_unit F M h

example (F : CosimplicialRing.Hom C D) :
    F.comp (CosimplicialRing.Hom.id C) = F ∧
      (CosimplicialRing.Hom.id D).comp F = F := by
  simp

example (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (K : CosimplicialRing.Hom E H) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  simp

variable {E₀ D₀ H₀ K₀ : ExtendedCosimplicialRing}

-- The constant comparison is determined by the original coefficient module.
example (F : ExtendedCosimplicialRing.Hom E₀ D₀) (Q : FiniteProjectiveModule E₀.R₀)
    {T : Type*} [AddCommGroup T] [Module D₀.R₂ T]
    (u v : baseChangeAlong D₀.π₁ (baseChangeAlong F.f₁ (baseChangeAlong E₀.π₀ Q.M)) →ₗ[D₀.R₂] T)
    (h : ∀ q : Q.M, u (baseChangeUnit D₀.π₁ (baseChangeUnit F.f₁ (baseChangeUnit E₀.π₀ q))) =
      v (baseChangeUnit D₀.π₁ (baseChangeUnit F.f₁ (baseChangeUnit E₀.π₀ q)))) : u = v :=
  baseChange_ext₃ E₀.π₀ F.f₁ D₀.π₁ h

example (F : ExtendedCosimplicialRing.Hom E₀ D₀) :
    F.comp (ExtendedCosimplicialRing.Hom.id E₀) = F ∧
      (ExtendedCosimplicialRing.Hom.id D₀).comp F = F := by
  simp

example (F : ExtendedCosimplicialRing.Hom E₀ D₀)
    (G : ExtendedCosimplicialRing.Hom D₀ H₀)
    (K : ExtendedCosimplicialRing.Hom H₀ K₀) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  simp

example {E₀ D₀ H₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (F : ExtendedCosimplicialRing.Hom E₀ D₀)
    (G : ExtendedCosimplicialRing.Hom D₀ H₀)
    (Q : FiniteProjectiveModule.{u, u} E₀.R₀) : True := by
  have _ := DescentDatum.constantBaseChangeNatIso_id E₀ Q
  have _ := DescentDatum.constantBaseChangeNatIso_comp F G Q
  have _ := DescentDatum.constantSelfIso_naturality F
  have _ := CosimplicialRing.Hom.structureSheafBaseChangeIso_id E₀.toCosimplicialRing
  have _ := CosimplicialRing.Hom.structureSheafBaseChangeIso_comp
    F.toCosimplicialRingHom G.toCosimplicialRingHom
  have _ := DescentDatum.constant_delta_unit E₀ Q.M
  have _ := DescentDatum.constantBaseChangeEquiv_commute F Q
  have _ := DescentDatum.constantBaseChangeEquiv_naturality F Q Q (𝟙 Q)
  have _ := DescentDatum.constantBaseChangeNatIso_hom_app F Q
  have _ := DescentDatum.constantBaseChangeNatIso_inv_app F Q
  trivial

/-- Carrier maps and pure-tensor formulas for the comparison isomorphisms. -/
example {E₀ D₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (F : ExtendedCosimplicialRing.Hom E₀ D₀)
    (Q : FiniteProjectiveModule.{u, u} E₀.R₀)
    (M N : Type u) [AddCommGroup M] [Module E₀.R₀ M]
    [Module.Finite E₀.R₀ M] [Module.Projective E₀.R₀ M]
    [AddCommGroup N] [Module E₀.R₀ N]
    [Module.Finite E₀.R₀ N] [Module.Projective E₀.R₀ N]
    (G : CosimplicialRing.Hom C D)
    (s : D₀.R₁) (t : E₀.R₁) (p : Q.M) (r : E₀.R₁) (a : E₀.R₀)
    (f : M →ₗ[E₀.R₀] N) (d : D.R₁) (c : C.R₁) : True := by
  have _ := DescentDatum.constantInternalHomIso_hom_toLinearMap E₀ M N
  have _ := DescentDatum.constantInternalHomIso_inv_toLinearMap E₀ M N
  have _ := DescentDatum.constantInternalHomIso_hom_tmul E₀ M N r f
  have _ := DescentDatum.constantInternalHomIso_inv_smul_baseChangeMap E₀ M N r f
  have _ := DescentDatum.constantBaseChangeIso_hom_toLinearMap F Q
  have _ := DescentDatum.constantBaseChangeIso_inv_toLinearMap F Q
  have _ := DescentDatum.constantBaseChangeIso_hom_tmul F Q s t p
  have _ := DescentDatum.constantBaseChangeIso_inv_tmul F Q s t p
  have _ := CosimplicialRing.Hom.structureSheafBaseChangeIso_hom_toLinearMap (F := G)
  have _ := CosimplicialRing.Hom.structureSheafBaseChangeIso_inv_toLinearMap (F := G)
  have _ := CosimplicialRing.Hom.structureSheafBaseChangeIso_hom_tmul (F := G) d c
  have _ := CosimplicialRing.Hom.structureSheafBaseChangeIso_inv_apply (F := G) d
  have _ := DescentDatum.constantSelfIso_hom_toLinearMap E₀
  have _ := DescentDatum.constantSelfIso_inv_toLinearMap E₀
  have _ := DescentDatum.constantSelfIso_hom_tmul E₀ t a
  have _ := DescentDatum.constantSelfIso_inv_apply E₀ t
  trivial

/-- Bifunctorial internal Hom and its base-change equivalence. -/
example (F : CosimplicialRing.Hom C D) {A A' B B' : DescentDatum.{u, u, u, u} C}
    (f : A' ⟶ A) (g : B ⟶ B') (i : A ≅ B) (j : B ≅ B')
    (h : A.M →ₗ[C.R₁] B.M) (x : A'.M) : True := by
  have : (DescentDatum.Hom.internalHomPostcomp A B B' g).toLinearMap =
      LinearMap.llcomp C.R₁ A.M B.M B'.M g.toLinearMap := by
    rw [DescentDatum.Hom.internalHomPostcomp_toLinearMap]
  have _ := DescentDatum.Hom.internalHomPrecomp_toLinearMap A A' B f
  have _ := DescentDatum.Hom.internalHomMap_toLinearMap f g
  have _ := DescentDatum.Hom.internalHomMap_apply f g h x
  have _ : (DescentDatum.internalHomFunctor C).obj (Opposite.op A, B) =
      DescentDatum.internalHom A B := rfl
  have _ := DescentDatum.internalHomCongr i j
  have _ := F.baseChangeInternalHomIso_naturality f g
  have _ := F.baseChangeInternalHomNatIso.hom.app (Opposite.op A, B)
  have _ : (F.baseChangeInternalHomIso A B).hom.toLinearMap =
      (F.baseChangeInternalHomLinearEquiv A B).toLinearMap := by simp
  have _ : (F.baseChangeInternalHomIso A B).inv.toLinearMap =
      (F.baseChangeInternalHomLinearEquiv A B).symm.toLinearMap := by simp
  have _ := F.baseChangeDualHom_naturality f
  have _ := F.baseChangeDualHom_naturality_hom f
  have _ := DescentDatum.baseChangeInternalHomLinearEquiv_naturality F A A' B B' f g
  have _ := Novikov.LinearAlgebra.lcomp_id (R := C.R₁) A.M B.M
  have _ := Novikov.LinearAlgebra.llcomp_id (R := C.R₁) A.M B.M
  trivial

/-- Constancy is stable under isomorphism, base change, internal Hom and duality. -/
example {E D : ExtendedCosimplicialRing.{u, u, u, u}} (F : ExtendedCosimplicialRing.Hom E D)
    (P : FiniteProjectiveModule.{u, u} E.R₀) (h : Function.Bijective (equalizerRingHom E)) :
    True := by
  let M := DescentDatum.constant E P.M
  have hM := DescentDatum.constant_isConstant E P
  have _ := DescentDatum.isConstant_iff_exists (E := E) M
  have _ := DescentDatum.isConstant_iff_of_iso (E := E) (Iso.refl M)
  have _ := hM.of_iso (Iso.refl M)
  have _ := hM.baseChange F
  have _ := hM.internalHom hM
  have _ := hM.dual
  have _ := DescentDatum.isConstant_dual_iff (E := E) (M := M)
  obtain ⟨hfin, hproj⟩ := hM.finite_projective_fixedSections h
  have _ : IsIso (DescentDatum.fixedSectionsEval E M) :=
    (DescentDatum.isConstant_iff_isIso_fixedSectionsEval h).mp hM
  trivial

example (M : DescentDatum C) {X : Type*} [AddCommGroup X] [Module C.R₁ X]
    (e : M.M ≃ₗ[C.R₁] X) : (M.transport e).M = X := by simp

/-- Transport and scalar extension. -/
example (F : CosimplicialRing.Hom C D) (M K : DescentDatum.{u} C)
    (e0 : M.M ≃ₗ[C.R₁] K.M) (i : M.baseChange F ≅ K.baseChange F)
    (hi : baseChangeLinearEquiv F.f₁ e0 = DescentDatum.isoToLinearEquiv i) : True := by
  have _ := DescentDatum.transport_φ_apply (M := M) (e := e0)
    ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] (0 : K.M)))
  have _ := DescentDatum.transport_M (M := M) (e := e0)
  have _ := DescentDatum.transport_φ (M := M) (e := e0)
  have _ := DescentDatum.transportφ (M := M) (e := e0)
  have _ : DescentDatum.{u, u, u, u} C := DescentDatum.transport (M := M) (e := e0)
  have _ : M ≅ DescentDatum.transport (M := M) (e := e0) :=
    DescentDatum.transportIso (M := M) (e := e0)
  have _ := DescentDatum.transportIso_hom_toLinearMap (M := M) (e := e0)
  have _ := DescentDatum.transportIso_inv_toLinearMap (M := M) (e := e0)
  have _ := DescentDatum.baseChange_transport_φ F M K e0 i hi
  have _ := DescentDatum.baseChangeMap_transport_φ_eq F M K e0 i hi
  trivial

/-- Duality, double dual, and constant-dual comparison formulas. -/
example (F : CosimplicialRing.Hom C D) (M : DescentDatum.{u, u, u, u} C) : True := by
  have _ := F.baseChangeDualHom_toLinearMap_comp_inv M
  have _ := F.baseChangeDualInvHom_toLinearMap_comp_hom M
  have _ := F.baseChangeDualIso_hom_toLinearMap M
  have _ := F.baseChangeDualIso_inv_toLinearMap M
  have _ := DescentDatum.dualFunctor_obj C (Opposite.op M)
  have _ := DescentDatum.dualFunctor_map C (𝟙 (Opposite.op M))
  have _ : DescentDatum.{u, u, u, u} C ⥤ DescentDatum.{u, u, u, u} C :=
    DescentDatum.doubleDualFunctor C
  have _ : 𝟭 (DescentDatum.{u, u, u, u} C) ≅
      (DescentDatum.doubleDualFunctor C :
        DescentDatum.{u, u, u, u} C ⥤ DescentDatum.{u, u, u, u} C) :=
    DescentDatum.doubleDualNatIso C
  have _ := M.doubleDualHom_toLinearMap
  have _ := M.doubleDualIso_inv_toLinearMap
  have _ := F.baseChangeDualNatIso.hom.app (Opposite.op M)
  have _ : (DescentDatum.{u} C)ᵒᵖ ≌ DescentDatum.{u} C := DescentDatum.dualEquivalence C
  have _ := DescentDatum.doubleDualNatIso_hom_app C M
  have _ := DescentDatum.doubleDualNatIso_inv_app C M
  trivial

example {E₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (Q : FiniteProjectiveModule.{u, u} E₀.R₀) : True := by
  have _ := Novikov.Descent.Abstract.DescentDatum.constantDualIso_hom_toLinearMap E₀ Q.M
  have _ := Novikov.Descent.Abstract.DescentDatum.constantDualIso_inv_toLinearMap E₀ Q.M
  have _ := Novikov.Descent.Abstract.DescentDatum.constantDualIso_hom_apply E₀ Q.M
    (1 : E₀.R₁) (1 : E₀.R₁) (0 : Q.M →ₗ[E₀.R₀] E₀.R₀) (0 : Q.M)
  trivial

/-- Linear Hom laws: composition, interchange, and application. -/
example {C : CosimplicialRing.{u, u, u}} {A B C₀ : DescentDatum.{u, u, u, u} C}
    (f : A.M →ₗ[C.R₁] B.M) (g : B.M →ₗ[C.R₁] C₀.M) (m : A.M) (r : C.R₂) : True := by
  have _ := Novikov.LinearAlgebra.lcomp_comp (R := C.R₁) (M := A.M) (M₂ := B.M)
    (M₃ := C₀.M) (N := A.M) f g
  have _ := Novikov.LinearAlgebra.llcomp_comp (R := C.R₁) (M := A.M) (N := A.M)
    (P := B.M) (Q := C₀.M) f g
  have _ := Novikov.LinearAlgebra.llcomp_comp_lcomp_comm (R := C.R₁) (M₂ := C₀.M)
    (M₃ := B.M) (N := A.M) (P := B.M) f g
  let : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
  have _ := Novikov.LinearAlgebra.homBaseChangeEquiv_apply_tmul (R := C.R₁) (S := C.R₂)
    (M := A.M) (N := B.M) r f r m
  have _ := Novikov.LinearAlgebra.homBaseChangeEquiv_lcomp (R := C.R₁) (S := C.R₂)
    (M := B.M) (M' := A.M) (N := B.M) f (r ⊗ₜ[C.R₁] (LinearMap.id : B.M →ₗ[C.R₁] B.M))
  have _ := Novikov.LinearAlgebra.homBaseChangeEquiv_llcomp (R := C.R₁) (S := C.R₂)
    (M := A.M) (N := B.M) (N' := C₀.M) g (r ⊗ₜ[C.R₁] f)
  trivial

example {E₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (hEq : Function.Bijective (equalizerRingHom E₀)) (a : E₀.R₀) : True := by
  have _ := equalizerRingHom_apply E₀ a
  have _ := equalizerRingEquiv_apply E₀ hEq a
  have _ : (DescentDatum.constantFunctor E₀ :
      FiniteProjectiveModule.{u, u} E₀.R₀ ⥤
        DescentDatum.{u, u, u, u} E₀.toCosimplicialRing).FullyFaithful :=
    DescentDatum.constantFunctor.fullyFaithful E₀ hEq
  trivial

example (E : ExtendedCosimplicialRing) (X : DescentDatum E.toCosimplicialRing) :
    (X.fixedSectionsSubmodule E).toAddSubgroup = X.fixedSections := by simp

example (E : ExtendedCosimplicialRing) (h : Function.Bijective (equalizerRingHom E))
    (P : FiniteProjectiveModule E.R₀) (p : P.M) :
    (DescentDatum.constantFixedSectionsEquiv E h P.M p).val = baseChangeUnit E.π₀ p := by
  simp
  rfl

example (E : ExtendedCosimplicialRing) (h : Function.Bijective (equalizerRingHom E))
    {P Q : FiniteProjectiveModule E.R₀} (f : P ⟶ Q) :
    DescentDatum.constantHomEquiv E h P Q f = (DescentDatum.constantFunctor E).map f := by
  simp
  rfl

example (E : ExtendedCosimplicialRing.{u, u, u, u}) (P : FiniteProjectiveModule.{u, u} E.R₀)
    (X : DescentDatum.{u} E.toCosimplicialRing) (f : P.M →ₗ[E.R₀] X.fixedSectionsSubmodule E)
    (p : P.M) : (DescentDatum.homEquivFixedSections E P X).symm f (baseChangeUnit E.π₀ p) =
      (f p).val := by simp

example : Preadditive (DescentDatum C) := inferInstance
example : LinearMapClass (M ⟶ N) C.R₁ M.M N.M := inferInstance
example : (DescentDatum.forgetDescent C).Faithful := inferInstance
example : (DescentDatum.forgetDescent C).Additive := inferInstance
example : (DescentDatum.fixedSectionsFunctor C).Additive := inferInstance
example : (DescentDatum.forgetDescent C).ReflectsIsomorphisms := inferInstance
example (f : M ⟶ N) : IsIso f ↔ Function.Bijective f := DescentDatum.isIso_iff_bijective f
example (F : C.Hom D) (hi : Function.Injective F.f₁) : (baseChangeFunctor F).Faithful :=
  baseChangeFunctor_faithful F hi
example (E : ExtendedCosimplicialRing) (hi : Function.Injective E.π₀) :
    (DescentDatum.constantFunctor E).Faithful := DescentDatum.constantFunctor.faithful E hi
example (E : ExtendedCosimplicialRing) : (DescentDatum.fixedSectionsModuleFunctor E).Additive :=
  inferInstance

example (E : ExtendedCosimplicialRing.{u, u, u, u})
    (X Y : DescentDatum.{u} E.toCosimplicialRing) (P Q : FiniteProjectiveModule.{u, u} E.R₀)
    (f : P ⟶ Q) (g : DescentDatum.constant E Q.M ⟶ X) (k : X ⟶ Y) :
    DescentDatum.homEquivFixedSections E P Y ((DescentDatum.constantFunctor E).map f ≫ g ≫ k) =
      ((k.mapFixedSectionsLinear E).comp (DescentDatum.homEquivFixedSections E Q X g)).comp f := by
  refine (DescentDatum.homEquivFixedSections_naturality_left E P Y Q f (g ≫ k)).trans ?_
  rw [DescentDatum.homEquivFixedSections_naturality_right]

example (m : M.fixedSections) (r : C.R₁) :
    M.homStructureSheafEquivFixedSections.symm m r = r • m.val := by simp

example (f : structureSheaf C ⟶ M) (g : M ⟶ N) :
    N.homStructureSheafEquivFixedSections (f ≫ g) =
      g.mapFixedSections (M.homStructureSheafEquivFixedSections f) :=
  M.homStructureSheafEquivFixedSections_naturality f g

example (C : CosimplicialRing.{u, u, u}) (r : C.R₂ →+* C.R₁)
    (hr : r.comp C.π₂ = RingHom.id _)
    (heq : ∀ x, C.π₁₃ x = C.π₂₃ x → ∃ y, x = C.π₂ y) :
    C.EffectiveSecondFaceEqualizer (CosimplicialRing.EffectiveSecondFace.of_retraction hr) :=
  .of_ringEqualizer _ heq

example (a : C.RightAction) (h : C.EffectiveSecondFace.{u}) (hEq : C.EffectiveSecondFaceEqualizer h)
    (hr : ∀ (N : DescentDatum.{u} C) x, a.action₂ N x = x → ∃ n, N.delta n = x)
    (hi : ∀ N : DescentDatum.{u} C, Function.Injective N.recoverBottomMap) :
    (a.descendedActionFunctor h hEq).FullyFaithful := a.fullyFaithful h hEq hr hi

example (a : C.RightAction) (h : C.EffectiveSecondFace.{u}) (hEq : C.EffectiveSecondFaceEqualizer h)
    (m : M.fixedSections) : a.descendedAction h hEq M m.val = m.val :=
  a.descendedAction_of_mem_fixedSections h hEq M m.property

example (f g : M ⟶ N) (x : M.M) (r : C.R₁) :
    ((𝟙 M ≫ f) + g) (r • x) = r • f x + r • g x := by simp
example (f g : M ⟶ N) : (f + g).dual = f.dual + g.dual := by simp
example (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).dual = g.dual ≫ f.dual := by simp

example (M : DescentDatum C) : M.toFiniteProjectiveModule.M = M.M := rfl

example : (pullbackMap₁₂ C M.M M.φ).trans (pullbackMap₂₃ C M.M M.φ) =
    pullbackMap₁₃ C M.M M.φ := M.cocycle

example : (pullbackMap₂₃ C M.M M.φ).symm.trans (pullbackMap₁₂ C M.M M.φ).symm =
    (pullbackMap₁₃ C M.M M.φ).symm := M.cocycle_symm

example : DescentDatum.mk M.toFiniteProjectiveModule M.φ M.cocycle = M := rfl

example (F : CosimplicialRing.Hom C D) : (M.baseChange F).toFiniteProjectiveModule =
    M.toFiniteProjectiveModule.baseChange F.f₁ := M.baseChange_toFiniteProjectiveModule F

example : (M.internalHom N).toFiniteProjectiveModule =
    M.toFiniteProjectiveModule.homModule N.toFiniteProjectiveModule := rfl

example (m : M.M) : m ∈ M.fixedSections ↔ M.delta m = baseChangeUnit C.π₂ m := by simp

example (f : M ⟶ N) (x : M.fixedSections) : (f.mapFixedSections x : N.M) = f x := by simp

example (f : M ⟶ N) :
    (DescentDatum.homAddEquivFixedSections M N f).val = f.toLinearMap := by
  simp
  rfl

example (x : (M.internalHom N).fixedSections) :
    ((DescentDatum.homAddEquivFixedSections M N).symm x).toLinearMap = x.val := by
  simp
  rfl

example (f g : M ⟶ N) (h : ∀ x, f x = g x) : f = g :=
  DescentDatum.Hom.ext h

example : baseChangeHomEquiv C.π₁ M.delta = M.φ.toLinearMap := by simp

example {P : Type*} [AddCommGroup P] [Module C.R₂ P] {f g : π₂s C M.M →ₗ[C.R₂] P}
    (h : ∀ m, f (M.delta m) = g (M.delta m)) : f = g := M.ext_of_delta h

example (f : M ⟶ N) :
    f.dual = DescentDatum.Hom.internalHomPrecomp N M (structureSheaf C) f := rfl

example (f : M ⟶ N) (m : M.M) :
    N.delta (f m) = LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap (M.delta m) := by simp

example (u : M.M →ₗ[C.R₁] N.M)
    (h : ∀ m, N.delta (u m) = LinearAlgebra.baseChangeMap C.π₂ u (M.delta m)) (m : M.M) :
    (DescentDatum.homOfUnit u h : M ⟶ N) m = u m := by simp

example (f : M ⟶ N) : DescentDatum.homOfUnit f.toLinearMap f.commute_delta = f := by
  apply DescentDatum.hom_ext
  simp

example (f : M ⟶ N) (m : M.M) (h : M.delta m = baseChangeUnit C.π₂ m) :
    N.delta (f m) = baseChangeUnit C.π₂ (f m) := f.map_fixed h

example (f : M ⟶ N) :
    N.φ.toLinearMap ∘ₗ LinearAlgebra.baseChangeMap C.π₁ f.toLinearMap =
      LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap ∘ₗ M.φ.toLinearMap := f.commute_φ

example (f : M ⟶ N) (x : π₁s C M.M) :
    N.φ (LinearAlgebra.baseChangeMap C.π₁ f.toLinearMap x) =
      LinearAlgebra.baseChangeMap C.π₂ f.toLinearMap (M.φ x) := by simp

example (f : M ⟶ N) :
    (M.internalHom N).delta f.toLinearMap = baseChangeUnit C.π₂ f.toLinearMap :=
  (DescentDatum.commute_φ_iff_internalHom_delta_eq f.toLinearMap).mp f.commute_φ

example (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := by
  simp

example (f g : M ⟶ N) (h : N ⟶ P) :
    (f + g) ≫ h = f ≫ h + g ≫ h := by
  simp

example (f : M ⟶ N) (g h : N ⟶ P) :
    f ≫ (g + h) = f ≫ g + f ≫ h := by
  rw [Preadditive.comp_add]

example (f g : M ⟶ N) (x : M.M) : (f + g) x = f x + g x :=
  rfl

example (F : CosimplicialRing.Hom C D) :
    (Descent.Abstract.baseChangeFunctor F).Additive :=
  inferInstance
example (F : CosimplicialRing.Hom C D) :
    F.baseChangeφ M =
      baseChangeEquivOfCommSquare F.f₁ C.π₁ C.π₂ D.π₁ D.π₂ F.f₂
        F.comm_π₁ F.comm_π₂ M.M M.M M.φ :=
  F.baseChangeφ_eq_baseChangeEquivOfCommSquare M
example (F : CosimplicialRing.Hom C D) :
    F.pullbackBaseChangeπ₁ M.M =
      baseChangeSquare F.f₁ C.π₁ D.π₁ F.f₂ F.comm_π₁.symm M.M :=
  F.pullbackBaseChangeπ₁_eq_baseChangeSquare M.M
example (f : M ⟶ N) : True := by
  have _ := pullbackMap_naturality C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
    M.M M.M N.M N.M M.φ N.φ f.toLinearMap f.toLinearMap f.commute_φ
  trivial
example (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (K : CosimplicialRing.Hom E H) (f g : M ⟶ N) (c : C.R₁) (d : D.R₁)
    (m : M.M) : True := by
  have _ := DescentDatum.baseChangeIdLinearEquiv_tmul M c m
  have _ := baseChangeIdIso_hom_toLinearMap C M
  have _ := baseChangeIdIso_inv_toLinearMap C M
  have _ := baseChangeCompIso_hom_app F G M
  have _ := baseChangeCompIso_inv_app F G M
  have _ := baseChangeCompIso_right_unit F M
  have _ := baseChangeCompIso_left_unit F M
  have _ := baseChangeCompIso_assoc F G K M
  have _ := DescentDatum.baseChange_M F M
  have _ := DescentDatum.baseChange_φ F M
  have _ := DescentDatum.Hom.baseChange_toLinearMap F f
  have _ := DescentDatum.Hom.baseChange_tmul F f d m
  have _ := DescentDatum.Hom.baseChange_zero F M N
  have _ := DescentDatum.Hom.baseChange_add F f g
  have _ := baseChangeFunctor_obj F M
  have _ := baseChangeFunctor_map F f
  have _ := pullbackMap_baseChangeEquivOfCommSquare
    F.f₁ F.f₂ F.f₃ C.π₁ C.π₂ D.π₁ D.π₂ C.π₁₂ D.π₁₂
    F.comm_π₁ F.comm_π₂ F.comm_π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
    D.ρ₁_eq_π₁₂_π₁.symm D.ρ₂_eq_π₁₂_π₂.symm
    F.comm_ρ₁ F.comm_ρ₂ M.M M.M M.φ
  trivial
example (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E) :
    (M.baseChangeCompIso F G).hom.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap := by
  simp
  rfl
example (E : ExtendedCosimplicialRing) :
    (DescentDatum.constantFunctor E).Additive :=
  inferInstance
example (C : CosimplicialRing) : (DescentDatum.dualFunctor C).Additive :=
  inferInstance
example (i : M ≅ N) (x : M.M) :
    DescentDatum.isoToLinearEquiv i x = i.hom x := by
  simp
example (e : M.M ≃ₗ[C.R₁] N.M)
    (h : N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ e.toLinearMap =
      baseChangeMap C.π₂ e.toLinearMap ∘ₗ M.φ.toLinearMap) :
    DescentDatum.isoToLinearEquiv (DescentDatum.isoOfLinearEquiv (M := M) (N := N) e h) = e := by
  simp
example (i : M ≅ N) (x : M.fixedSections) :
    (DescentDatum.fixedSectionsCongr i x : N.M) = i.hom x := by simp
example (i : M ≅ N) :
    DescentDatum.isoOfLinearEquiv
      (DescentDatum.isoToLinearEquiv i)
      (DescentDatum.isoToLinearEquiv_commute_φ i) = i := by
  simp
end DescentCore

noncomputable section MixedUniverses

open CategoryTheory Descent.Abstract

universe u₁ u₂ u₃ w₁ w₂ w₃ v t

example {C : CosimplicialRing.{u₁, u₂, u₃}} {D : CosimplicialRing.{w₁, w₂, w₃}}
    (F : CosimplicialRing.Hom C D) :
    DescentDatum.internalHomFunctor.{u₁, u₂, u₃, v, t} C ⋙ baseChangeFunctor F ≅
      (baseChangeFunctor F).op.prod (baseChangeFunctor F) ⋙ DescentDatum.internalHomFunctor D :=
  F.baseChangeInternalHomNatIso

example {C : CosimplicialRing.{u₁, u₂, u₃}} {D : CosimplicialRing.{max u₁ w₁, w₂, w₃}}
    (F : CosimplicialRing.Hom C D) :
    DescentDatum.dualFunctor.{u₁, u₂, u₃, v} C ⋙ baseChangeFunctor F ≅
      (baseChangeFunctor F).op ⋙ DescentDatum.dualFunctor D :=
  F.baseChangeDualNatIso

example {C : CosimplicialRing.{u₁, u₂, u₃}} {D : CosimplicialRing.{w₁, w₂, w₃}}
    {H : CosimplicialRing} (F : C.Hom D) (G : D.Hom H) (M : DescentDatum.{max w₁ v} C) :
    (M.baseChange F).baseChange G ≅ M.baseChange (G.comp F) :=
  (baseChangeCompIso F G).app M

example (C : CosimplicialRing.{u₁, u₂, u₃}) :
    baseChangeFunctor (CosimplicialRing.Hom.id C) ≅ 𝟭 (DescentDatum.{max u₁ v} C) :=
  baseChangeIdIso C

open LinearAlgebra

example (E : ExtendedCosimplicialRing.{u₁, u₃, u₂, w₁}) :
    FiniteProjectiveModule.internalHomFunctor.{u₁, v, t} E.R₀ ⋙ DescentDatum.constantFunctor E ≅
      (DescentDatum.constantFunctor E).op.prod (DescentDatum.constantFunctor E) ⋙
        DescentDatum.internalHomFunctor E.toCosimplicialRing :=
  DescentDatum.constantInternalHomNatIso E

example (E : ExtendedCosimplicialRing.{u₁, u₃, u₂, max u₁ w₁}) :
    FiniteProjectiveModule.dualFunctor.{u₁, v} E.R₀ ⋙ DescentDatum.constantFunctor E ≅
      (DescentDatum.constantFunctor E).op ⋙ DescentDatum.dualFunctor E.toCosimplicialRing :=
  DescentDatum.constantDualNatIso E

end MixedUniverses

section Normalization

open Descent LinearAlgebra

example {A : Type*} [CommRing A] (P : FiniteProjectiveModule A) :
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    let ψ := normalizedPhi P K.φ
    π₂₃End P ψ ∘ₗ π₁₂End P ψ = π₁₃End P ψ := by
  intro K ψ
  exact normalizedPhi_cocycle P K.φ K.cocycle

example {A B : Type*} [CommRing A] [CommRing B] (q : A →+* B) (P : FiniteProjectiveModule A)
    (δ : NormalizedEnd P (Fin 2)) (hδ : π₁₃End P δ = π₂₃End P δ + π₁₂End P δ)
    (hq : coefficientEndBaseChange q P δ = 0) :
    ∃ η : NormalizedEnd P Unit, δ = π₁End P η - π₂End P η ∧ coefficientEndBaseChange q P η = 0 := by
  refine ⟨firstAxisEnd P δ, eq_sub_firstAxisEnd_of_is_add_cocycle P δ hδ, ?_⟩
  rw [coefficientEndBaseChange_firstAxisEnd, hq, map_zero]

end Normalization

section ConstantComparison

open Descent LinearAlgebra TensorProduct

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)

example (r : RealNovikovSeries A) (p : P.M) :
    (descentToIsocrystalVectToNovikovDescentObjIso (Λ := Λ) P).hom
        (@TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
          (algebraMap A (RealNovikovSeries A)).toAlgebra.toModule _ r p) = r ⊗ₜ[A] p :=
  baseChangeAlongAlgebraMapEquiv_tmul A (RealNovikovSeries A) P.M r p

example (r : RealNovikovSeries A) (p : P.M) :
    (descentToIsocrystalVectToNovikovDescentObjIso (Λ := Λ) P).inv (r ⊗ₜ[A] p) =
      @TensorProduct.tmul A _ (RealNovikovSeries A) P.M _ _
        (algebraMap A (RealNovikovSeries A)).toAlgebra.toModule _ r p :=
  baseChangeAlongAlgebraMapEquiv_symm_tmul A (RealNovikovSeries A) P.M r p

example (x : ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    (descentToIsocrystalVectToNovikovDescentObjIso (Λ := Λ) P).hom x =
      (realConstantModuleEquiv P).toFun x := rfl

end ConstantComparison

noncomputable section CoefficientBaseChange

open CategoryTheory Descent LinearAlgebra

universe uA

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)
  {A B C : Type uA} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)

example (P : FiniteProjectiveModule.{uA, uA} A) :
    ((vectToNovikovDescent Γ A).obj P).baseChange (coefficientCHom Γ f) ≅
      (vectToNovikovDescent Γ B).obj (P.baseChange f) :=
  vectToNovikovDescentBaseChangeIso Γ f P

example (M : NovikovDescentDatum.{_, uA, uA} Γ A) :
    (M.baseChange (coefficientCHom Γ f)).baseChange (coefficientCHom Γ g) ≅
      M.baseChange (coefficientCHom Γ (g.comp f)) :=
  novikovDescentBaseChangeCompIso f g M

end CoefficientBaseChange

section ExponentBaseChange

open CategoryTheory Descent LinearAlgebra

variable {S T : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] [SetLike T ℝ] [AddSubmonoidClass T ℝ]
  {Γ : S} {Δ : T} (h : (Γ : Set ℝ) ⊆ Δ) {A : Type*} [CommRing A]

example (P Q : FiniteProjectiveModule A) (f : P ⟶ Q) :
    (exponentBaseChangeFunctor h A).map ((vectToNovikovDescent Γ A).map f) ≫
        (exponentConstantBaseChangeIso h A Q).hom =
      (exponentConstantBaseChangeIso h A P).hom ≫ (vectToNovikovDescent Δ A).map f :=
  (exponentConstantBaseChangeNatIso h A).hom.naturality f

example (P : FiniteProjectiveModule A) (p : P.M) :
    (exponentConstantBaseChangeIso h A P).hom
      (baseChangeUnit (exponentInclusionCHom h A).f₁
        (baseChangeUnit (algebraMapNovikov (Γ := Γ) (ι := Unit)) p)) =
      baseChangeUnit (algebraMapNovikov (Γ := Δ) (ι := Unit)) p := by
  rw [exponentConstantBaseChangeIso_hom_unit]

example (M N : NovikovDescentDatum Γ A)
    (e : (exponentBaseChangeFunctor h A).obj M ≅ (exponentBaseChangeFunctor h A).obj N) :
    ∃ i : M ≅ N, (exponentBaseChangeFunctor h A).map i.hom = e.hom := by
  let ff := exponentBaseChangeFunctor.fullyFaithful h A
  exact ⟨ff.preimageIso e, ff.map_preimage e.hom⟩

end ExponentBaseChange

section RightAction

open CategoryTheory
universe u
variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type*} [CommRing A]

/-- The second-face equalizer needs neither real exponents nor flatness. -/
example {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)
    (M : Type*) [AddCommGroup M] [Module (Descent.novikovCosimplicialRing Γ A).R₁ M]
    (x : Descent.Abstract.π₂s (Descent.novikovCosimplicialRing Γ A) M) :
    let C := Descent.novikovCosimplicialRing Γ A
    C.π₁₃Star M x = C.π₂₃Star M x ↔ ∃! m, C.secondFaceUnit M m = x := by
  intro C
  let D := Descent.novikovSplitSecondFace Γ A
  exact (Descent.mem_range_secondFaceUnit_iff Γ A M x).symm.trans
    (D.effectiveSecondFace.oneTmul_injective M).existsUnique_iff_exists.symm

/-- The derived `ρ` laws hold and the two triple-overlap actions agree. -/
example (M : Novikov.Descent.NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) : True := by
  let a := Novikov.Descent.realFrobeniusRightAction (Λ := Λ) A
  have _ := Novikov.Descent.Abstract.CosimplicialRing.RightAction.σ₃_fixes_ρ₁ a
  have _ := Novikov.Descent.Abstract.CosimplicialRing.RightAction.σ₃_fixes_ρ₂ a
  have _ := Novikov.Descent.Abstract.CosimplicialRing.RightAction.σ₃_intertwines_ρ₃ a
  have _ := a.action₂ M
  have _ := a.action₃₁₃ M
  have _ := a.action₃₂₃ M
  have _ := a.action₃₁₃_eq_action₃₂₃ M
  have _ := a.action₃ M
  have _ : a.action₂ M = Descent.FM2 (Λ := Λ) A M := rfl
  have _ : a.action₃ M = Descent.FM3 (Λ := Λ) A M := rfl
  have _ := Descent.FM3_apply (Λ := Λ) A M
  have _ := Novikov.Descent.realFrobeniusRightAction_σ₁_fixes_π₀ (Λ := Λ) A
  have _ := Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) A
  have _ := a.π₁₃Star_action₂ M
  have _ := a.π₂₃Star_action₂ M
  trivial

/-- Naturality of the actions. -/
example {M N : Novikov.Descent.NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) : True := by
  let a := Novikov.Descent.realFrobeniusRightAction (Λ := Λ) A
  have _ := a.action₂_naturality f
  have _ := a.action₃_naturality f
  trivial

/-- An effective second face gives a conservative additive functor to semilinear modules. -/
example {C : Novikov.Descent.Abstract.CosimplicialRing}
    (a : Novikov.Descent.Abstract.CosimplicialRing.RightAction C)
    (h : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} C)
    (hEq : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : Novikov.Descent.Abstract.DescentDatum.{u, _, _, _} C) : True := by
  have _ := C.secondFaceUnit M.M
  have _ := C.secondFaceUnit_apply M.M
  have _ := C.secondFaceUnit_eq_faces M.M
  have _ := a.action₂_delta M
  have _ := a.action₂_mem_equalizer_iff M
  have _ := a.action₂_symm_mem_equalizer_iff M
  have _ : (a.descendedActionFunctor h hEq).Faithful := inferInstance
  have _ : (a.descendedActionFunctor h hEq).Additive := inferInstance
  have _ : (a.descendedActionFunctor h hEq).ReflectsIsomorphisms := inferInstance
  have _ := hEq.equiv M.M
  have _ := a.descendedAction_spec h hEq M
  have _ := a.descendedAction_symm_spec h hEq M
  have _ := a.descendedAction h hEq M
  have _ := a.toRingWithAut
  have _ := a.descendedActionFunctor h hEq
  trivial

/-- Naturality of the descended action. -/
example {C : Novikov.Descent.Abstract.CosimplicialRing}
    (a : Novikov.Descent.Abstract.CosimplicialRing.RightAction C)
    (h : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} C)
    (hEq : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    {M N : Novikov.Descent.Abstract.DescentDatum.{u, _, _, _} C} (f : M ⟶ N) : True := by
  have _ := C.secondFaceUnit_baseChangeMap f.toLinearMap
  have _ := a.descendedAction_naturality h hEq f
  trivial

/-- The descended action after base change computes
directly on a nontrivial pure tensor. -/
example {C D : Novikov.Descent.Abstract.CosimplicialRing.{u, u, u}}
    (a : Novikov.Descent.Abstract.CosimplicialRing.RightAction C)
    (b : Novikov.Descent.Abstract.CosimplicialRing.RightAction D)
    (F : Novikov.Descent.Abstract.CosimplicialRing.Hom C D)
    (hσ₁ : Novikov.LinearAlgebra.RingEquivIntertwines a.σ₁ b.σ₁ F.f₁)
    (hσ₂ : Novikov.LinearAlgebra.RingEquivIntertwines a.σ₂ b.σ₂ F.f₂)
    (hC : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} C)
    (hEqC : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer C hC)
    (hD : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} D)
    (hEqD : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer D hD)
    (M : Novikov.Descent.Abstract.DescentDatum.{u, u, u, u} C)
    (s : D.R₁) (m : M.M) :
    letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    b.descendedAction hD hEqD (M.baseChange F) (TensorProduct.tmul C.R₁ s m) =
      TensorProduct.tmul C.R₁ (b.σ₁ s) (a.descendedAction hC hEqC M m) := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let x : (M.baseChange F).M := TensorProduct.tmul C.R₁ s m
  refine (Novikov.Descent.Abstract.CosimplicialRing.RightAction.descendedAction_baseChange
    a b F hσ₁ hσ₂ hC hEqC hD hEqD M x).trans ?_
  exact Novikov.LinearAlgebra.baseChangeSemilinearMapEquiv_tmul F.f₁ a.σ₁ b.σ₁ hσ₁ M.M M.M
    (a.descendedAction hC hEqC M) s m

/-- The concrete real Novikov ring satisfies the effectiveness
interface, and the descended action at `realFrobeniusRightAction` exists. -/
example (M : Novikov.Descent.NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) : True := by
  let a := Novikov.Descent.realFrobeniusRightAction (Λ := Λ) A
  let h := Novikov.Descent.realEffectiveSecondFace A
  let hEq := Novikov.Descent.realEffectiveSecondFaceEqualizer A
  have _ := a.descendedAction h hEq M
  have _ := a.descendedAction_spec h hEq M
  have _ := Descent.descentFrobenius_spec (Λ := Λ) A M
  have _ := Descent.descentFrobenius_symm_spec (Λ := Λ) A M
  have _ : a.descendedAction h hEq M = Descent.descentFrobenius (Λ := Λ) A M := rfl
  trivial

/-- An extended right action packages into an `ExtendedRingWithAut`,
the descended action on constant data is the canonical constant action, and
the constant natural isomorphism exists. -/
example {E : Novikov.Descent.Abstract.ExtendedCosimplicialRing.{u, u, u, u}}
    (a : Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction E)
    (h : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} E.toCosimplicialRing)
    (hEq : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer
      E.toCosimplicialRing h)
    (P : Novikov.LinearAlgebra.FiniteProjectiveModule.{u, u} E.R₀) : True := by
  have _ := a.toExtendedRingWithAut
  have _ := a.toRingWithAut_eq
  have _ := a.descendedAction_constant E h hEq P.M
  have _ :=
    Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.constantDescent_action₂_tmul
      E a.toRightAction P.M
  have _ := a.constantDescentSemilinearIso E h hEq P
  have _ := a.constantDescentSemilinearNatIso E h hEq
  have _ := a.constantDescentSemilinearIso_hom_apply E h hEq P
  have _ := a.constantDescentSemilinearIso_inv_apply E h hEq P
  let g : P ⟶ P := 𝟙 P
  have _ := a.constantDescentSemilinearNatIso_hom_naturality E h hEq g
  have _ := a.constantDescentSemilinearNatIso_inv_naturality E h hEq g
  trivial

/-- Action-preserving extended morphisms induce compatible ring maps and
are closed under identity and composition. -/
example {E : Novikov.Descent.Abstract.ExtendedCosimplicialRing.{u, u, u, u}}
    (a : Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction E) : True := by
  let F := Novikov.Descent.Abstract.ExtendedCosimplicialRing.Hom.id E
  let h := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.Hom.id a
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.toRingWithAutHom
    a a F h
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.toExtendedRingWithAutHom
    a a F h
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.Hom.comp h h
  trivial

/-- Coefficient maps preserve the Frobenius action and induce a natural comparison. -/
example {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (M : Novikov.Descent.NovikovDescentDatum.{0, u, u}
      (⊤ : AddSubgroup ℝ) A)
    (x : (M.baseChange (Novikov.Descent.realCCoeffHom f)).M) : True := by
  have h := Novikov.Descent.realFrobeniusExtendedRightActionHom (Λ := Λ) f
  have _ := h.σ₂_intertwines_f₂
  have _ := h.σ₃_intertwines_f₃.symm_comp_eq
  have _ := (h.descendedActionBaseChangeNatIso
    (Novikov.Descent.realEffectiveSecondFace A) (Novikov.Descent.realEffectiveSecondFaceEqualizer A)
    (Novikov.Descent.realEffectiveSecondFace B)
    (Novikov.Descent.realEffectiveSecondFaceEqualizer B)).hom.naturality (𝟙 M)
  have _ := (Novikov.Descent.descentToIsocrystalBaseChangeNatIso (Λ := Λ) f).app M
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.toRingWithAutHom
    (Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) A)
    (Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) B)
    (Novikov.Descent.realExtendedCoeffHom f) h
  have _ := Novikov.Descent.descentFrobenius_baseChange (Λ := Λ) f M x
  have _ := h.descendedAction_baseChange (Descent.realEffectiveSecondFace A)
    (Descent.realEffectiveSecondFaceEqualizer A) (Descent.realEffectiveSecondFace B)
    (Descent.realEffectiveSecondFaceEqualizer B) M x
  trivial

end RightAction

section Recovery

open Descent Descent.Abstract

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]
variable (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)

example (m : M.M) : FM2 (Λ := Λ) A M (M.delta m) = M.delta m :=
  (recoveryDiagram (Λ := Λ) A M).topMem m

example (r : (realC A).R₁) (m : M.M) : M.delta (r • m) = (realC A).π₁ r • M.delta m :=
  map_smulₛₗ M.delta r m

example (C : CosimplicialRing) (N : DescentDatum C) (r : C.R₂) (x : π₂s C N.M) :
    N.recoverBottomMap (r • x) = C.π₁₂ r • N.recoverBottomMap x :=
  map_smulₛₗ N.recoverBottomMap r x

example (C : CosimplicialRing) (N : DescentDatum C) (m : N.M) :
    C.π₁₃Star N.M (N.delta m) = N.recoverBottomMap (N.delta m) :=
  N.π₁₃Star_delta m

example (C : CosimplicialRing) (N : DescentDatum C)
    {f g : π₂s C N.M →ₛₗ[C.π₁₂] ρ₃s C N.M} (h : ∀ m, f (N.delta m) = g (N.delta m)) :
    f = g := N.ext_of_delta h

example : Function.Injective M.recoverBottomMap := recoverBottomMap_injective A M

example (m : M.M) : (recoverTopAddEquiv (Λ := Λ) A M m).val = M.delta m := by simp

example (x : FM3FixedPoints (Λ := Λ) A M) :
    M.recoverBottomMap ((recoverBottomAddEquiv (Λ := Λ) A M).symm x) = x.val := by simp

example (x : FM2FixedPoints (Λ := Λ) A M) :
    (realC A).π₁₃Star M.M x.val ∈ FM3FixedPoints (Λ := Λ) A M :=
  π₁₃Star_mem_FM3FixedPoints A M x

end Recovery

noncomputable section Product

open CategoryTheory Descent Descent.Abstract

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)
  {I : Type*} (K : I → Type*) [∀ i, CommRing (K i)]
  (M N : NovikovDescentDatum Γ (∀ i, K i))

example {J : Type*} [Fintype J]
    (a : J → J → NovikovSeries Γ (Fin 2) (∀ i, K i))
    (g : ∀ i, J → NovikovSeries Γ Unit (K i))
    (h : ∀ i j, (novikovCosimplicialRing Γ (K i)).π₁ (g i j) =
      ∑ k, (coefficientCHom Γ (Pi.evalRingHom K i)).f₂ (a j k) *
        (novikovCosimplicialRing Γ (K i)).π₂ (g i k))
    (j : J) : (fun i => g i j) ∈ (coeffwisePiRingHom K).rangeS :=
  mem_range_coeffwisePiRingHom_of_transition K a g h j

example (x : M.fixedSections) (i : I) :
    (fixedSectionsPiEquiv K M x i).val =
      LinearAlgebra.baseChangeUnit (coefficientCHom Γ (Pi.evalRingHom K i)).f₁ x.val := by
  simp only [fixedSectionsPiEquiv_apply, DescentDatum.coe_baseChangeFixedSections]
  rfl

example (f : M ⟶ N) (x : M.fixedSections) (i : I) :
    ((fiberFunctor Γ K i).map f).mapFixedSections (fixedSectionsPiEquiv K M x i) =
      fixedSectionsPiEquiv K N (f.mapFixedSections x) i :=
  f.mapFixedSections_baseChangeFixedSections (coefficientCHom Γ (Pi.evalRingHom K i)) x

example : (piFiberFunctor Γ K).FullyFaithful := piFiberFunctor.fullyFaithful Γ K

example (f : ∀ i, (fiberFunctor Γ K i).obj M ⟶ (fiberFunctor Γ K i).obj N) (i : I) :
    (fiberFunctor Γ K i).map ((piFiberFunctor.homEquiv K M N).symm f) = f i := by
  have h := (piFiberFunctor.homEquiv K M N).apply_symm_apply f
  rw [piFiberFunctor.homEquiv_apply] at h
  exact congrFun h i

end Product

noncomputable section ProductFields

open CategoryTheory Descent

universe u

variable {S : Type} [SetLike S ℝ] [AddSubmonoidClass S ℝ] (Γ : S)
  {I : Type u} (K : I → Type u) [∀ i, Field (K i)]
  (M : NovikovDescentDatum.{0, u, u} Γ (∀ i, K i))

example (h : ∀ i, NovikovDescentDatum.IsConstant Γ (K i) ((fiberFunctor Γ K i).obj M)) :
    NovikovDescentDatum.IsConstant Γ (∀ i, K i) M :=
  (isConstant_iff_forall_fiber K M).mpr h

example (h : NovikovDescentDatum.IsConstant Γ (∀ i, K i) M) :
    (vectToNovikovDescent Γ (∀ i, K i)).obj h.fixedSectionsModule ≅ M :=
  h.fixedSectionsIso

example [∀ i, IsAlgClosed (K i)] :
    (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).IsEquivalence :=
  vectToNovikovDescent_isEquivalence_pi K

end ProductFields

end Novikov
