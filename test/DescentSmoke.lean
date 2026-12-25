module

import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
import Novikov.LinearAlgebra.Semilinear -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Descent -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Descent.Basic -- shake: keep (generator extensionality)
import Novikov.Descent.Abstract.Descent.Pullback -- shake: keep (Hom conjugation)
import Novikov.Descent.Abstract.PullbackBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.BaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.BaseChangeCoherence -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Constant -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.ConstantBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.StructureSheaf -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.ConstantBaseChangeCoherence -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Semilinear -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.RightAction -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.RightActionBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.ExtendedRightAction -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Descent.InternalHomFunctor -- shake: keep (functoriality)
import Novikov.Descent.Abstract.InternalHomBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.DoubleDual -- shake: keep (reflexivity)
import Novikov.Descent.Abstract.Dual -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.DualBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.Transport -- shake: keep (direct API dependency)
import Novikov.Descent.Abstract.FullFaithful -- shake: keep (direct API dependency)
import Novikov.Descent.CoefficientBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Constant
import Novikov.Descent.Exponent.Ring -- shake: keep (direct API dependency)
import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (direct API dependency)
import Novikov.Descent.Isocrystal.DescendedFrobenius -- shake: keep (direct API dependency)
import Novikov.Descent.Normalization
import Novikov.Descent.Normalization.EndBaseChange -- shake: keep (direct API dependency)
import Novikov.Descent.Product.SupportCombinatorics
import Novikov.Descent.Recovery
import Novikov.Descent.Recovery.Diagram -- shake: keep (recovery maps)
import Novikov.Descent.Recovery.FixedPoints -- shake: keep (fixed-point equivalences)
import Novikov.Descent.Recovery.Semilinear -- shake: keep (inclusions)
import Novikov.Descent.Basic -- shake: keep (direct API dependency)
import Novikov.Series.Basic -- shake: keep (direct API dependency)
import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)

/-!
# Descent API smoke tests

Compile examples of base change, duality, semilinear actions and Frobenius compatibility.
-/

namespace Novikov

section HomBaseChangeCompatibility

open TensorProduct

variable {R S M N P : Type*} [CommRing R] [CommRing S]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

example [Algebra R S] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (x : S ⊗[R] (N →ₗ[R] P)) :
    Descent.Abstract.homBaseChangeEquiv_precomp f x =
      Miscellany.homBaseChangeEquiv_precomp f x :=
  Subsingleton.elim _ _

example [Algebra R S] (f : N →ₗ[R] P) (x : S ⊗[R] (M →ₗ[R] N)) :
    Descent.Abstract.homBaseChangeEquiv_postcomp f x =
      Miscellany.homBaseChangeEquiv_postcomp f x :=
  Subsingleton.elim _ _

open Miscellany Descent.Abstract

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
  have _ := conj_lemma f₁ f₂ g rfl rfl M N φM φN y
  exact homBaseChangeEquiv_homConj f₁ f₂ M N φM φN x

end HomBaseChangeCompatibility

section SemilinearProofConsolidation

open Descent Descent.Abstract Miscellany

variable {R S T M N : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {f : R →+* S} {g : S →+* T}
variable {σS : S ≃+* S} {σT : T ≃+* T}

example (hS : RingEquivFixes σS f) (φ : M →ₗ[R] N)
    (x : baseChangeAlong f M) :
    baseChangeSemilinearSelfEquiv f σS hS N (Miscellany.baseChangeMap f φ x) =
      Miscellany.baseChangeMap f φ (baseChangeSemilinearSelfEquiv f σS hS M x) :=
  baseChangeSemilinearSelfEquiv_baseChangeMap f σS hS φ x
example (hS : RingEquivFixes σS f) (φ : M →ₗ[R] N)
    (x : baseChangeAlong f M) :
    baseChangeSemilinearSelf f σS.toRingHom σS.symm.toRingHom
        hS.comp_eq hS.symm_comp_eq N (Miscellany.baseChangeMap f φ x) =
      Miscellany.baseChangeMap f φ
        (baseChangeSemilinearSelf f σS.toRingHom σS.symm.toRingHom
          hS.comp_eq hS.symm_comp_eq M x) := by
  let : RingHomInvPair σS.toRingHom σS.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv σS
  let : RingHomInvPair σS.symm.toRingHom σS.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm σS
  exact baseChangeSemilinearSelf_baseChangeMap f σS.toRingHom σS.symm.toRingHom
    hS.comp_eq hS.symm_comp_eq φ x
example (hS : RingEquivFixes σS f)
    (hT : RingEquivFixes σT (g.comp f))
    (hST : RingEquivIntertwines σS σT g)
    (x : baseChangeAlong f M) :
    natExt f g rfl M (baseChangeSemilinearSelfEquiv f σS hS M x) =
      baseChangeSemilinearSelfEquiv (g.comp f) σT hT M
        (natExt f g rfl M x) :=
  natExt_baseChangeSemilinearSelfEquiv
    f g σS σT rfl hS hT hST M x
example (hS : RingEquivFixes σS f)
    (hT : RingEquivFixes σT (g.comp f))
    (hST : RingEquivIntertwines σS σT g)
    (x : baseChangeAlong f M) :
    natExt f g rfl M
        (baseChangeSemilinearSelf f σS.toRingHom σS.symm.toRingHom
          hS.comp_eq hS.symm_comp_eq M x) =
      baseChangeSemilinearSelf (g.comp f) σT.toRingHom σT.symm.toRingHom
        hT.comp_eq hT.symm_comp_eq M (natExt f g rfl M x) := by
  let : RingHomInvPair σS.toRingHom σS.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv σS
  let : RingHomInvPair σS.symm.toRingHom σS.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm σS
  let : RingHomInvPair σT.toRingHom σT.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv σT
  let : RingHomInvPair σT.symm.toRingHom σT.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm σT
  exact natExt_baseChangeSemilinearSelf f g
    σS.toRingHom σS.symm.toRingHom σT.toRingHom σT.symm.toRingHom rfl
    hS.comp_eq hS.symm_comp_eq hT.comp_eq hT.symm_comp_eq hST.comp_eq M x
example (hG : RingEquivFixes σT g)
    (y : baseChangeAlong g (baseChangeAlong f M)) :
    baseChangeSemilinearSelfEquiv (g.comp f) σT (hG.comp f) M
        (baseChangeAssoc f g M y) =
      baseChangeAssoc f g M
        (baseChangeSemilinearSelfEquiv g σT hG (baseChangeAlong f M) y) :=
  baseChangeSemilinearSelfEquiv_baseChange_assoc f g σT hG M y
example (hG : RingEquivFixes σT g)
    (y : baseChangeAlong g (baseChangeAlong f M)) :
    baseChangeSemilinearSelf (g.comp f) σT.toRingHom σT.symm.toRingHom
        (hG.comp f).comp_eq (hG.comp f).symm_comp_eq M (baseChangeAssoc f g M y) =
      baseChangeAssoc f g M
        (baseChangeSemilinearSelf g σT.toRingHom σT.symm.toRingHom
          hG.comp_eq hG.symm_comp_eq (baseChangeAlong f M) y) := by
  let : RingHomInvPair σT.toRingHom σT.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv σT
  let : RingHomInvPair σT.symm.toRingHom σT.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm σT
  exact baseChangeSemilinearSelf_baseChange_assoc f g
    σT.toRingHom σT.symm.toRingHom hG.comp_eq hG.symm_comp_eq
    (hG.comp f).comp_eq (hG.comp f).symm_comp_eq M y
example {f₁ f₂ : R →+* S} (hG : RingEquivFixes σT g)
    (φ : baseChangeAlong f₁ M ≃ₗ[S] baseChangeAlong f₂ N)
    (x : baseChangeAlong (g.comp f₁) M) :
    pullbackMap f₁ f₂ g rfl rfl M N φ
        (baseChangeSemilinearSelfEquiv (g.comp f₁) σT (hG.comp f₁) M x) =
      baseChangeSemilinearSelfEquiv (g.comp f₂) σT (hG.comp f₂) N
        (pullbackMap f₁ f₂ g rfl rfl M N φ x) :=
  pullbackMap_baseChangeSemilinearSelfEquiv f₁ f₂ g rfl rfl σT
    hG (hG.comp f₁) (hG.comp f₂) M N φ x
end SemilinearProofConsolidation

noncomputable section DescentCore

open CategoryTheory Descent.Abstract Miscellany

variable {C D E H : CosimplicialRing.{u, u, u}}
variable {M N P : DescentDatum.{u, u, u, u} C}

example (F : CosimplicialRingHom C D) {m : M.M}
    (h : M.delta m = baseChangeUnit C.π₂ m) :
    (M.baseChange F).delta (baseChangeUnit F.f₁ m) =
      baseChangeUnit D.π₂ (baseChangeUnit F.f₁ m) :=
  DescentDatum.delta_baseChange_unit F M h

example (F : CosimplicialRingHom C D) :
    F.comp (CosimplicialRingHom.id C) = F ∧
      (CosimplicialRingHom.id D).comp F = F := by
  simp

example (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (K : CosimplicialRingHom E H) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  simp

variable {E₀ D₀ H₀ K₀ : ExtendedCosimplicialRing}

-- The constant comparison is determined by the original coefficient module.
example (F : ExtendedCosimplicialRingHom E₀ D₀) (Q : FiniteProjectiveModule E₀.R₀)
    {T : Type*} [AddCommGroup T] [Module D₀.R₂ T]
    (u v : baseChangeAlong D₀.π₁ (baseChangeAlong F.f₁ (baseChangeAlong E₀.π₀ Q.M)) →ₗ[D₀.R₂] T)
    (h : ∀ q : Q.M, u (baseChangeUnit D₀.π₁ (baseChangeUnit F.f₁ (baseChangeUnit E₀.π₀ q))) =
      v (baseChangeUnit D₀.π₁ (baseChangeUnit F.f₁ (baseChangeUnit E₀.π₀ q)))) : u = v :=
  baseChange_ext₃ E₀.π₀ F.f₁ D₀.π₁ h

example (F : ExtendedCosimplicialRingHom E₀ D₀) :
    F.comp (ExtendedCosimplicialRingHom.id E₀) = F ∧
      (ExtendedCosimplicialRingHom.id D₀).comp F = F := by
  simp

example (F : ExtendedCosimplicialRingHom E₀ D₀)
    (G : ExtendedCosimplicialRingHom D₀ H₀)
    (K : ExtendedCosimplicialRingHom H₀ K₀) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  simp

example {E₀ D₀ H₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (F : ExtendedCosimplicialRingHom E₀ D₀)
    (G : ExtendedCosimplicialRingHom D₀ H₀)
    (Q : FiniteProjectiveModule.{u, u} E₀.R₀) : True := by
  have _ := constantDescentDatumBaseChangeNatIso_id E₀ Q
  have _ := constantDescentDatumBaseChangeNatIso_comp F G Q
  have _ := constantDescentDatumUnitIso_naturality F
  have _ := CosimplicialRingHom.structureSheafBaseChangeIso_id E₀.toCosimplicialRing
  have _ := CosimplicialRingHom.structureSheafBaseChangeIso_comp
    F.toCosimplicialRingHom G.toCosimplicialRingHom
  have _ := constantDescentDatum_delta_unit E₀ Q.M
  have _ := constantDescentDatumBaseChangeEquiv_commute F Q
  have _ := constantDescentDatumBaseChangeEquiv_naturality F Q Q (𝟙 Q)
  have _ := constantDescentDatumBaseChangeNatIso_hom_app F Q
  have _ := constantDescentDatumBaseChangeNatIso_inv_app F Q
  trivial

/-- AD3.1 computation suite: carrier maps and pure-tensor formulas for the
four final comparison isomorphisms. -/
example {E₀ D₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (F : ExtendedCosimplicialRingHom E₀ D₀)
    (Q : FiniteProjectiveModule.{u, u} E₀.R₀)
    (M N : Type u) [AddCommGroup M] [Module E₀.R₀ M]
    [Module.Finite E₀.R₀ M] [Module.Projective E₀.R₀ M]
    [AddCommGroup N] [Module E₀.R₀ N]
    [Module.Finite E₀.R₀ N] [Module.Projective E₀.R₀ N]
    (G : CosimplicialRingHom C D)
    (s : D₀.R₁) (t : E₀.R₁) (p : Q.M) (r : E₀.R₁) (a : E₀.R₀)
    (f : M →ₗ[E₀.R₀] N) (d : D.R₁) (c : C.R₁) : True := by
  have _ := constantDescentDatum_internalHom_hom_toLinearMap E₀ M N
  have _ := constantDescentDatum_internalHom_inv_toLinearMap E₀ M N
  have _ := constantDescentDatum_internalHom_hom_tmul E₀ M N r f
  have _ := constantDescentDatum_internalHom_inv_smul_baseChange E₀ M N r f
  have _ := constantDescentDatum_baseChangeIso_hom_toLinearMap F Q
  have _ := constantDescentDatum_baseChangeIso_inv_toLinearMap F Q
  have _ := constantDescentDatum_baseChangeIso_hom_tmul F Q s t p
  have _ := constantDescentDatum_baseChangeIso_inv_tmul F Q s t p
  have _ := CosimplicialRingHom.structureSheafBaseChangeIso_hom_toLinearMap (F := G)
  have _ := CosimplicialRingHom.structureSheafBaseChangeIso_inv_toLinearMap (F := G)
  have _ := CosimplicialRingHom.structureSheafBaseChangeIso_hom_tmul (F := G) d c
  have _ := CosimplicialRingHom.structureSheafBaseChangeIso_inv_apply (F := G) d
  have _ := constantDescentDatumUnitIso_hom_toLinearMap E₀
  have _ := constantDescentDatumUnitIso_inv_toLinearMap E₀
  have _ := constantDescentDatumUnitIso_hom_tmul E₀ t a
  have _ := constantDescentDatumUnitIso_inv_apply E₀ t
  trivial

/-- AD4: bifunctorial internal Hom and its base-change equivalence. -/
example (F : CosimplicialRingHom C D) {A A' B B' : DescentDatum.{u, u, u, u} C}
    (f : A' ⟶ A) (g : B ⟶ B') (i : A ≅ B) (j : B ≅ B')
    (h : A.M →ₗ[C.R₁] B.M) (x : A'.M) : True := by
  have _ := DescentDatum.internalHomPostcompMap_toLinearMap A B B' g
  have : (DescentDatum.internalHomCongrRightHom A B B' g).toLinearMap =
      LinearMap.llcomp C.R₁ A.M B.M B'.M g.toLinearMap := by
    rw [DescentDatum.internalHomCongrRightHom_toLinearMap]
  have _ := DescentDatum.internalHomPrecompMap_toLinearMap A A' B f
  have _ := DescentDatum.internalHomMap_toLinearMap f g
  have _ := DescentDatum.internalHomMap_apply f g h x
  have _ : (DescentDatum.internalHomFunctor C).obj (Opposite.op A, B) =
      DescentDatum.internalHom A B := rfl
  have _ := DescentDatum.internalHomCongrRight A B B' j
  have _ := DescentDatum.internalHomCongrLeft A B A' i
  have _ := F.baseChangeInternalHomLinearEquiv_toLinearMap A B
  have _ := F.baseChangeInternalHomInvHom A B
  have _ := F.baseChangeDualHom_naturality f
  have _ := F.baseChangeDualHom_naturality_hom f
  have _ := F.baseChangeInternalHomIso A B
  have _ := DescentDatum.baseChangeInternalHomLinearEquiv_naturality F A A' B B' f g
  have _ := Novikov.Miscellany.lcomp_id (R := C.R₁) A.M B.M
  have _ := Novikov.Miscellany.llcomp_id (R := C.R₁) A.M B.M
  trivial

/-- CD1: the descent constancy predicate, its witness, the existential bridge,
and the Iso/equality invariance. -/
example (E : Novikov.Descent.Abstract.ExtendedCosimplicialRing.{u, u, u, u})
    (P : Novikov.Miscellany.FiniteProjectiveModule.{u, max u u} E.R₀) : True := by
  let M := Novikov.Descent.Abstract.constantDescentDatum E P.M
  have _ := Novikov.Descent.Abstract.DescentDatum.IsConstant E M
  have _ := Novikov.Descent.Abstract.DescentDatum.constantDescentDatum_isConstant E P
  have _ := Novikov.Descent.Abstract.DescentDatum.isConstant_iff_exists M
  have _ := Novikov.Descent.Abstract.DescentDatum.isConstant_iff_of_iso (Iso.refl M)
  have _ := (Novikov.Descent.Abstract.DescentDatum.constantDescentDatum_isConstant E P).of_iso
    (Iso.refl (Novikov.Descent.Abstract.constantDescentDatum E P.M))
  have _ := (Novikov.Descent.Abstract.DescentDatum.constantDescentDatum_isConstant E P).of_eq
    (rfl : Novikov.Descent.Abstract.constantDescentDatum E P.M = M)
  trivial

/-- AD7.1: canonical scalar extension (`baseChangeAlongHom`) and the
forwarding `natExt` compatibility API. -/
example {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃) (M N : Type*)
    [AddCommGroup M] [Module R₁ M] [AddCommGroup N] [Module R₁ N]
    (φ : M →ₗ[R₁] N) (s : R₂) (m : M)
    (w : Novikov.Miscellany.baseChangeAlong f M) : True := by
  let hh : g.comp f = g.comp f := rfl
  have _ := Novikov.Miscellany.baseChangeAlongHom f g hh M
  have _ := Novikov.Miscellany.baseChangeAlongHom_tmul f g hh M s m
  have _ := Novikov.Miscellany.baseChangeAlongHom_baseChangeMap f g hh φ w
  have _ := Novikov.Miscellany.baseChangeAlongHom_id f M
  have _ := Novikov.Miscellany.baseChangeAlongHom_comp f g (RingHom.id R₃) (M := M) w
  have _ := Novikov.Miscellany.baseChangeAlongHom_comp_map f g (RingHom.id R₃) M
  have _ := Novikov.Miscellany.baseChangeAlongHom_eq_assoc f g M w
  have _ := Novikov.Miscellany.baseChangeAlongHom_eq_map f g hh M
    (letI : Algebra R₁ R₂ := f.toAlgebra
     letI : Algebra R₁ R₃ := (g.comp f).toAlgebra
     ({ g with commutes' := fun _ => rfl } : R₂ →ₐ[R₁] R₃))
    (fun _ => rfl)
  have _ := Novikov.Miscellany.baseChangeAlongHom_baseChangeSemilinearSelfEquiv
    f g (RingEquiv.refl R₂) (RingEquiv.refl R₃) hh
    ⟨by ext x; rfl⟩ ⟨by ext x; rfl⟩ ⟨by ext x; rfl⟩ M w
  have _ := Novikov.Miscellany.baseChangeAlongHom_baseChangeSemilinearSelf f g
    (RingEquiv.refl R₂).toRingHom (RingEquiv.refl R₂).symm.toRingHom
    (RingEquiv.refl R₃).toRingHom (RingEquiv.refl R₃).symm.toRingHom
    (hh := hh)
    (hτ := by ext x; rfl) (hτinv := by ext x; rfl)
    (hσ := by ext x; rfl) (hσinv := by ext x; rfl)
    (hcompat := by ext x; rfl) M w
  have _ := Novikov.Descent.natExt f g hh M
  have _ := Novikov.Descent.natExt_tmul f g hh M s m
  have _ := Novikov.Descent.natExt_eq_rTensor f g hh M
    (letI : Algebra R₁ R₂ := f.toAlgebra
     letI : Algebra R₁ R₃ := (g.comp f).toAlgebra
     ({ g with commutes' := fun _ => rfl } : R₂ →ₐ[R₁] R₃).toLinearMap)
    (fun _ => rfl) w
  have _ := Novikov.Descent.natExt_eq_assoc f g M w
  have _ := Novikov.Descent.natExt_baseChangeSemilinearSelfEquiv
    f g (RingEquiv.refl R₂) (RingEquiv.refl R₃) hh
    ⟨by ext x; rfl⟩ ⟨by ext x; rfl⟩ ⟨by ext x; rfl⟩ M w
  have _ := Novikov.Descent.natExt_baseChangeSemilinearSelf f g
    (RingEquiv.refl R₂).toRingHom (RingEquiv.refl R₂).symm.toRingHom
    (RingEquiv.refl R₃).toRingHom (RingEquiv.refl R₃).symm.toRingHom
    (hh := hh)
    (hτ := by ext x; rfl) (hτinv := by ext x; rfl)
    (hσ := by ext x; rfl) (hσinv := by ext x; rfl)
    (hcompat := by ext x; rfl) M w
  trivial

/-- AD6: transport API normalization: composition/inverse transport laws and
the transported-φ scalar-extension comparison. -/
example (F : CosimplicialRingHom C D) (M K : DescentDatum.{u, u, u, u} C)
    (b e : M.M ≃ₗ[C.R₁] M.M) (e0 : M.M ≃ₗ[C.R₁] K.M)
    (i : M.baseChange F ≅ K.baseChange F)
    (hi :
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       LinearEquiv.baseChange C.R₁ D.R₁ M.M K.M e0) =
        DescentDatum.isoLinearEquiv i) : True := by
  have _ := DescentDatum.transportπ₁Equiv_trans (M := M) (e₁ := b) (e₂ := e)
  have _ := DescentDatum.transportπ₁Equiv_symm (M := M) (e := b)
  have _ := DescentDatum.transportπ₂Equiv_trans (M := M) (e₁ := b) (e₂ := e)
  have _ := DescentDatum.transportπ₂Equiv_symm (M := M) (e := b)
  have _ := DescentDatum.transport_φ_apply (M := M) (e := e0)
    ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; (1 : C.R₂) ⊗ₜ[C.R₁] (0 : K.M)))
  have _ := DescentDatum.transport_M (M := M) (e := e0)
  have _ := DescentDatum.transport_φ (M := M) (e := e0)
  have _ := DescentDatum.transportPhi (M := M) (e := e0)
  have _ : DescentDatum.{u, u, u, u} C := DescentDatum.transport (M := M) (e := e0)
  have _ : M ≅ DescentDatum.transport (M := M) (e := e0) :=
    DescentDatum.transportIso (M := M) (e := e0)
  have _ := DescentDatum.transportIso_hom_toLinearMap (M := M) (e := e0)
  have _ := DescentDatum.transportIso_inv_toLinearMap (M := M) (e := e0)
  have _ := DescentDatum.baseChange_transport_φ F M K e0 i hi
  have _ := DescentDatum.baseChangeMap_transport_φ_eq F M K e0 i hi
  trivial

/-- AD5: duality facade, double dual, and constant-dual comparison formulas. -/
example (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) : True := by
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
  have _ := DescentDatum.doubleDualIso_hom_toLinearMap C M
  have _ := DescentDatum.doubleDualIso_inv_toLinearMap C M
  have _ := DescentDatum.doubleDualNatIso_hom_app C M
  have _ := DescentDatum.doubleDualNatIso_inv_app C M
  trivial

example {E₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (Q : FiniteProjectiveModule.{u, u} E₀.R₀) : True := by
  have _ := Novikov.Descent.Abstract.constantDescentDatum_dual_hom_toLinearMap E₀ Q.M
  have _ := Novikov.Descent.Abstract.constantDescentDatum_dual_inv_toLinearMap E₀ Q.M
  have _ := Novikov.Descent.Abstract.constantDescentDatum_dual_hom_apply E₀ Q.M
    (1 : E₀.R₁) (1 : E₀.R₁) (0 : Q.M →ₗ[E₀.R₀] E₀.R₀) (0 : Q.M)
  trivial

/-- AD4.1 Miscellany Hom laws: composition, interchange, and application. -/
example {C : CosimplicialRing.{u, u, u}} {A B C₀ : DescentDatum.{u, u, u, u} C}
    (f : A.M →ₗ[C.R₁] B.M) (g : B.M →ₗ[C.R₁] C₀.M) (m : A.M) (r : C.R₂) : True := by
  have _ := Novikov.Miscellany.lcomp_comp (R := C.R₁) (M := A.M) (M₂ := B.M)
    (M₃ := C₀.M) (N := A.M) f g
  have _ := Novikov.Miscellany.llcomp_comp (R := C.R₁) (M := A.M) (N := A.M)
    (P := B.M) (Q := C₀.M) f g
  have _ := Novikov.Miscellany.llcomp_comp_lcomp_comm (R := C.R₁) (M₂ := C₀.M)
    (M₃ := B.M) (N := A.M) (P := B.M) f g
  let : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
  have _ := Novikov.Miscellany.homBaseChangeEquiv_apply_tmul (R := C.R₁) (S := C.R₂)
    (M := A.M) (N := B.M) r f r m
  have _ := Novikov.Miscellany.homBaseChangeEquiv_precomp_id (R := C.R₁) (S := C.R₂)
    (M := A.M) (N := B.M) (r ⊗ₜ[C.R₁] f)
  have _ := Novikov.Miscellany.homBaseChangeEquiv_postcomp_id (R := C.R₁) (S := C.R₂)
    (M := A.M) (N := B.M) (r ⊗ₜ[C.R₁] f)
  have _ := Novikov.Miscellany.homBaseChangeEquiv_lcomp (R := C.R₁) (S := C.R₂)
    (M := B.M) (M' := A.M) (N := B.M) f (r ⊗ₜ[C.R₁] (LinearMap.id : B.M →ₗ[C.R₁] B.M))
  have _ := Novikov.Miscellany.homBaseChangeEquiv_llcomp (R := C.R₁) (S := C.R₂)
    (M := A.M) (N := B.M) (N' := C₀.M) g (r ⊗ₜ[C.R₁] f)
  trivial

example {E₀ : ExtendedCosimplicialRing.{u, u, u, u}}
    (hEq : Function.Bijective (equalizerMap E₀)) (a : E₀.R₀) : True := by
  have _ := equalizerRingHom_apply E₀ a
  have _ := equalizerMap_eq_equalizerRingHom E₀
  have _ := equalizerRingEquiv_apply E₀ hEq a
  have _ : (constantDescentDatumFunctor E₀ :
      FiniteProjectiveModule.{u, u} E₀.R₀ ⥤
        DescentDatum.{u, u, u, u} E₀.toCosimplicialRing).FullyFaithful :=
    constantDescentDatumFunctorFullyFaithful E₀ hEq
  trivial

example : Preadditive (DescentDatum C) := inferInstance

example (M : DescentDatum C) : M.toFiniteProjectiveModule.M = M.M := by
  simp

example (f g : M ⟶ N) (h : ∀ x, f x = g x) : f = g :=
  DescentDatum.Hom.ext h

example : baseChangeHomEquiv C.π₁ M.delta = M.φ.toLinearMap := by simp

example {P : Type*} [AddCommGroup P] [Module C.R₂ P] {f g : π₂s C M.M →ₗ[C.R₂] P}
    (h : ∀ m, f (M.delta m) = g (M.delta m)) : f = g := M.ext_of_delta h

example (f : M ⟶ N) :
    f.dual = DescentDatum.internalHomPrecompMap N M (structureSheaf C) f := rfl

example (f : M ⟶ N) (m : M.M) :
    N.delta (f m) = Miscellany.baseChangeMap C.π₂ f.toLinearMap (M.delta m) := by simp

example (u : M.M →ₗ[C.R₁] N.M)
    (h : ∀ m, N.delta (u m) = Miscellany.baseChangeMap C.π₂ u (M.delta m)) (m : M.M) :
    (DescentDatum.homOfUnit u h : M ⟶ N) m = u m := by simp

example (f : M ⟶ N) : DescentDatum.homOfUnit f.toLinearMap f.commute_delta = f := by
  apply DescentDatum.hom_ext
  simp

example (f : M ⟶ N) (m : M.M) (h : M.delta m = baseChangeUnit C.π₂ m) :
    N.delta (f m) = baseChangeUnit C.π₂ (f m) := f.map_fixed h

example (f : M ⟶ N) (x : π₁s C M.M) :
    N.φ
        ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
          LinearMap.baseChange C.R₂ f.toLinearMap) x) =
      (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
       LinearMap.baseChange C.R₂ f.toLinearMap) (M.φ x) := by
  simp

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

example (F : CosimplicialRingHom C D) :
    (Descent.Abstract.baseChangeFunctor F).Additive :=
  inferInstance
example (F : CosimplicialRingHom C D) :
    F.baseChangePhi M =
      baseChangeEquivOfCommSquare F.f₁ C.π₁ C.π₂ D.π₁ D.π₂ F.f₂
        F.comm_π₁ F.comm_π₂ M.M M.M M.φ :=
  F.baseChangePhi_eq_baseChangeEquivOfCommSquare M
example (F : CosimplicialRingHom C D) :
    F.pullbackBaseChangeπ₁ M.M =
      baseChangeSquare F.f₁ C.π₁ D.π₁ F.f₂ F.comm_π₁.symm M.M :=
  F.pullbackBaseChangeπ₁_eq_baseChangeSquare M.M
example (f : M ⟶ N) : True := by
  have _ := pullbackMap_naturality C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
    M.M M.M N.M N.M M.φ N.φ f.toLinearMap f.toLinearMap f.commute_φ
  trivial
example (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (K : CosimplicialRingHom E H) (f g : M ⟶ N) (c : C.R₁) (d : D.R₁)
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
example (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E) :
    (M.baseChangeCompIso F G).hom.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap := by
  simp
  rfl
example (E : ExtendedCosimplicialRing) :
    (constantDescentDatumFunctor E).Additive :=
  inferInstance
example (C : CosimplicialRing) : (DescentDatum.dualFunctor C).Additive :=
  inferInstance
example (i : M ≅ N) (x : M.M) :
    DescentDatum.isoToLinearEquiv i x = i.hom x := by
  simp
example (f : M ⟶ N) (e : M.M ≃ₗ[C.R₁] N.M)
    (h : f.toLinearMap = e.toLinearMap) :
    DescentDatum.isoToLinearEquiv (DescentDatum.isoOfLinearEquiv f e h) = e := by
  simp
example (i : M ≅ N) :
    DescentDatum.isoLinearEquiv i = DescentDatum.isoToLinearEquiv i :=
  rfl
example (i : M ≅ N) :
    DescentDatum.isoOfLinearEquivWithCommute
      (DescentDatum.isoToLinearEquiv i)
      (DescentDatum.isoToLinearEquiv_commute_φ i) = i := by
  simp
end DescentCore

section Normalization

open Descent Miscellany

example {A : Type*} [CommRing A] (P : FiniteProjectiveModule A) :
    let K := (vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P
    let ψ := normalizedPhi P K.φ
    π₂₃End P ψ ∘ₗ π₁₂End P ψ = π₁₃End P ψ := by
  intro K ψ
  exact normalizedPhi_cocycle P K.φ K.cocycle

end Normalization

section ConstantComparison

open Descent Miscellany TensorProduct

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type*} [CommRing A] (P : FiniteProjectiveModule A)

example (r : RealNovikovSeries A) (p : P.M) :
    cmpEquiv (Λ := Λ) P (@TensorProduct.tmul A _ _ P.M _ _ cmpMod _ r p) = r ⊗ₜ[A] p :=
  cmpEquiv_tmul P r p

example (r : RealNovikovSeries A) (p : P.M) :
    (cmpEquiv (Λ := Λ) P).symm (r ⊗ₜ[A] p) = @TensorProduct.tmul A _ _ P.M _ _ cmpMod _ r p :=
  cmpEquiv_symm_tmul P r p

example (x : ((vectToNovikovDescent (⊤ : AddSubgroup ℝ) A).obj P).M) :
    cmpEquiv (Λ := Λ) P x = (realConstantModuleEquiv P).toFun x := rfl

end ConstantComparison

section ExponentBaseChange

open CategoryTheory

universe uA

example {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ]
    {A : Type uA} [CommRing A] (Γ : S)
    (P Q : Novikov.Miscellany.FiniteProjectiveModule.{uA, uA} A)
    (f : P ⟶ Q) : True := by
  have _ := Novikov.Descent.exponentConstantBaseChangeNatIso Γ A
  have _ := Novikov.Descent.exponentConstantBaseChangeNatIso_hom_app Γ A P
  have _ := Novikov.Descent.exponentConstantBaseChangeNatIso_inv_app Γ A P
  have _ := Novikov.Descent.exponentConstantBaseChangeNatIso_naturality Γ A P Q f
  have _ := Novikov.Descent.exponentConstantBaseChangeIso_hom_tmul Γ A P
  have _ := Novikov.Descent.exponentConstantBaseChangeIso_inv_tmul Γ A P
  trivial

end ExponentBaseChange

section RightAction

open CategoryTheory
universe u
variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type*} [CommRing A]

/-- AD7.4: the coordinate Frobenius automorphisms form one right action, the
derived `ρ` laws hold, the generic actions exist and agree, and the bridges
recover `FM2`/`fm3Face13`/`fm3Face23`/`FM3`. -/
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
  have _ := Novikov.Descent.action₂_eq_FM2 (Λ := Λ) A M
  have _ := Novikov.Descent.action₃₁₃_eq_FM3_13 (Λ := Λ) A M
  have _ := Novikov.Descent.action₃₂₃_eq_FM3_23 (Λ := Λ) A M
  have _ := Novikov.Descent.action₃_eq_FM3 (Λ := Λ) A M
  have _ := Novikov.Descent.realFrobeniusRightAction_σ₁_fixes_π₀ (Λ := Λ) A
  have _ := Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) A
  have _ := a.face13_action₂ M
  have _ := a.face23_action₂ M
  have _ := a.face13_action₂_common M
  have _ := a.face23_action₂_common M
  trivial

/-- AD7.4: morphism naturality of the actions. -/
example {M N : Novikov.Descent.NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M ⟶ N) : True := by
  let a := Novikov.Descent.realFrobeniusRightAction (Λ := Λ) A
  have _ := a.action₂_naturality f
  have _ := a.action₃₁₃_naturality f
  have _ := a.action₃₂₃_naturality f
  have _ := a.action₃_naturality f
  trivial

/-- AD7.5: under an abstract effectiveness interface, the level-two action
descends to a `σ₁`-semilinear equivalence with its characterizing equations,
naturality, and the functor to the SM1 semilinear-module category. -/
example {C : Novikov.Descent.Abstract.CosimplicialRing}
    (a : Novikov.Descent.Abstract.CosimplicialRing.RightAction C)
    (h : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} C)
    (hEq : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    (M : Novikov.Descent.Abstract.DescentDatum.{u, _, _, _} C) : True := by
  have _ := C.secondFaceUnit M.M
  have _ := C.secondFaceUnit_apply M.M
  have _ := C.secondFaceUnit_eq_faces M.M
  have _ := h.oneTmul M.M
  have _ := h.oneTmul_eq_faces M.M
  have _ := a.action₂_mem_equalizer h M
  have _ := a.action₂_symm_mem_equalizer h M
  have _ := a.descendedActionToFun_spec h hEq M
  have _ := a.descendedActionInvFun_spec h hEq M
  have _ := a.descendedAction_spec h hEq M
  have _ := a.descendedAction_symm_spec h hEq M
  have _ := a.descendedAction h hEq M
  have _ := a.toRingWithAut
  have _ := a.descendedActionFunctor h hEq
  trivial

/-- AD7.5: naturality of the descended action. -/
example {C : Novikov.Descent.Abstract.CosimplicialRing}
    (a : Novikov.Descent.Abstract.CosimplicialRing.RightAction C)
    (h : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} C)
    (hEq : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer C h)
    {M N : Novikov.Descent.Abstract.DescentDatum.{u, _, _, _} C} (f : M ⟶ N) : True := by
  have _ := C.secondFaceUnit_baseChangeMap f.toLinearMap
  have _ := h.oneTmul_baseChangeMap f.toLinearMap
  have _ := a.descendedAction_naturality h hEq f
  trivial

/-- AD7.6: generic right-action descended/base-change coherence computes
on a nontrivial pure tensor through the tensor-carrier comparison. -/
example {C D : Novikov.Descent.Abstract.CosimplicialRing.{u, u, u}}
    (a : Novikov.Descent.Abstract.CosimplicialRing.RightAction C)
    (b : Novikov.Descent.Abstract.CosimplicialRing.RightAction D)
    (F : Novikov.Descent.Abstract.CosimplicialRingHom C D)
    (hσ₁ : Novikov.Miscellany.RingEquivIntertwines a.σ₁ b.σ₁ F.f₁)
    (hσ₂ : Novikov.Miscellany.RingEquivIntertwines a.σ₂ b.σ₂ F.f₂)
    (hC : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} C)
    (hEqC : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer C hC)
    (hD : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} D)
    (hEqD : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer D hD)
    (M : Novikov.Descent.Abstract.DescentDatum.{u, u, u, u} C)
    (s : D.R₁) (m : M.M) :
    letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    Novikov.Descent.Abstract.DescentDatum.baseChangeCarrierEquiv F M
        (b.descendedAction hD hEqD (M.baseChange F)
          (TensorProduct.tmul C.R₁ s m)) =
      TensorProduct.tmul C.R₁ (b.σ₁ s) (a.descendedAction hC hEqC M m) := by
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let x : (M.baseChange F).M := TensorProduct.tmul C.R₁ s m
  refine (Novikov.Descent.Abstract.CosimplicialRing.RightAction.descendedAction_baseChange
    a b F hσ₁ hσ₂ hC hEqC hD hEqD M x).trans ?_
  simp only [Novikov.Descent.Abstract.DescentDatum.baseChangeCarrierEquiv_apply]
  exact Novikov.Miscellany.baseChangeSemilinearMapEquiv_tmul F.f₁ a.σ₁ b.σ₁ hσ₁ M.M M.M
    (a.descendedAction hC hEqC M) s m

/-- AD7.5: the concrete real Novikov ring satisfies the effectiveness
interface, and the descended action at `realFrobeniusRightAction` exists. -/
example (M : Novikov.Descent.NovikovDescentDatum (⊤ : AddSubgroup ℝ) A) : True := by
  let a := Novikov.Descent.realFrobeniusRightAction (Λ := Λ) A
  let h := Novikov.Descent.realEffectiveSecondFace A
  let hEq := Novikov.Descent.realEffectiveSecondFaceEqualizer A
  have _ := a.descendedAction h hEq M
  have _ := a.descendedActionToFun_spec h hEq M
  have _ := Novikov.Descent.descendedAction_apply_eq_descentFrobeniusToFun (Λ := Λ) A M
  have _ := Novikov.Descent.descendedAction_symm_apply_eq_descentFrobeniusInvFun (Λ := Λ) A M
  have _ := Novikov.Descent.descendedAction_eq_descentFrobenius (Λ := Λ) A M
  trivial

/-- AD7.6: an extended right action packages into an `ExtendedRingWithAut`,
the descended action on constant data is the canonical constant action, and
the constant natural isomorphism exists. -/
example {E : Novikov.Descent.Abstract.ExtendedCosimplicialRing.{u, u, u, u}}
    (a : Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction E)
    (h : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u} E.toCosimplicialRing)
    (hEq : Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer
      E.toCosimplicialRing h)
    (P : Novikov.Miscellany.FiniteProjectiveModule.{u, u} E.R₀) : True := by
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

/-- AD7.6: action-preserving extended morphisms induce compatible ring maps and
are closed under identity and composition. -/
example {E : Novikov.Descent.Abstract.ExtendedCosimplicialRing.{u, u, u, u}}
    (a : Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction E) : True := by
  let F := Novikov.Descent.Abstract.ExtendedCosimplicialRingHom.id E
  let h := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.Hom.id a
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.toRingWithAutHom
    a a F h
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.toExtendedRingWithAutHom
    a a F h
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.Hom.comp h h
  trivial

/-- AD7.6: coefficient maps preserve the concrete extended Frobenius action and
its descended/base-changed Frobenius facade. -/
example {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (M : Novikov.Descent.NovikovDescentDatum.{0, u, u}
      (⊤ : AddSubgroup ℝ) A)
    (x : (M.baseChange (Novikov.Descent.realCCoeffHom f)).M) : True := by
  have _ := Novikov.Descent.F3_comp_realCCoeffHom_f₃ (Λ := Λ) f
  have _ := Novikov.Descent.F3Equiv_intertwines_realCCoeffHom_f₃ (Λ := Λ) f
  have _ := Novikov.Descent.F3Inv_comp_realCCoeffHom_f₃ (Λ := Λ) f
  have h := Novikov.Descent.realFrobeniusExtendedRightActionHom (Λ := Λ) f
  have _ := Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.toRingWithAutHom
    (Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) A)
    (Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) B)
    (Novikov.Descent.realExtendedCoeffHom f) h
  have _ :
      ∃ _h : Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.Hom
          (Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) A)
          (Novikov.Descent.realFrobeniusExtendedRightAction (Λ := Λ) B)
          (Novikov.Descent.realExtendedCoeffHom f),
        Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFace.{u}
            (Novikov.Descent.realC B) ∧
          Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer.{u}
            (Novikov.Descent.realC B)
            (Novikov.Descent.realEffectiveSecondFace B) :=
    Novikov.Descent.realFrobeniusExtendedRightActionHom_preserves_effectiveness
      (Λ := Λ) f
  have _ := Novikov.Descent.descendedAction_baseChange (Λ := Λ) f M
  obtain ⟨hh, hB, hBEq⟩ :=
    Novikov.Descent.realFrobeniusExtendedRightActionHom_preserves_effectiveness
      (Λ := Λ) f
  have _ :=
    Novikov.Descent.Abstract.ExtendedCosimplicialRing.RightAction.Hom.descendedAction_baseChange
      hh (Novikov.Descent.realEffectiveSecondFace A)
      (Novikov.Descent.realEffectiveSecondFaceEqualizer A) hB hBEq M x
  trivial

end RightAction

section Recovery

open Descent Descent.Abstract

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]
variable (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)

example : RecoveryDiagram (Λ := Λ) A M := recoverDDFromIsoc_equalizerLemma A M

example : RecoverDDFromIsocData (Λ := Λ) A M := recoveryDiagram A M

example (h : RecoverDDFromIsocData (Λ := Λ) A M) (m : M.M) :
    FM2 (Λ := Λ) A M (recoverTopMap A M m) = recoverTopMap A M m := h.topMem m

example : recoverTopSemilinearMap A M = M.delta := rfl

example (m : M.M) : recoverTopMap A M m = M.delta m := rfl

example (r : (realC A).R₁) (m : M.M) :
    recoverTopSemilinearMap A M (r • m) = (realC A).π₁ r • recoverTopSemilinearMap A M m :=
  map_smulₛₗ (recoverTopSemilinearMap A M) r m

example (C : CosimplicialRing) (N : DescentDatum C) (r : C.R₂) (x : π₂s C N.M) :
    recoverBottomSemilinearMapGeneric C N (r • x) =
      C.π₁₂ r • recoverBottomSemilinearMapGeneric C N x :=
  map_smulₛₗ (recoverBottomSemilinearMapGeneric C N) r x

example : Function.Injective (recoverBottomSemilinearMap A M) :=
  recoverBottomSemilinearMap_injective A M

example (m : M.M) : (recoverTopAddEquiv (Λ := Λ) A M m).val = recoverTopMap A M m :=
  coe_recoverTopAddEquiv_apply A M m

example (x : FM3FixedPoints (Λ := Λ) A M) :
    recoverBottomMap A M ((recoverBottomAddEquiv (Λ := Λ) A M).symm x) = x.val :=
  recoverBottomMap_recoverBottomAddEquiv_symm A M x

example (x : FM2FixedPoints (Λ := Λ) A M) :
    π₁₃star A M.M x.val ∈ FM3FixedPoints (Λ := Λ) A M :=
  π₁₃star_mem_FM3FixedPoints A M x

end Recovery

example {S : Type*} [SetLike S ℝ] {Γ : S} {J A : Type*} [AddCommGroup A]
    (a : J → NovikovSeries Γ (Fin 2) A) : Set (ℝ × ℝ) :=
  Descent.twoVarSupportRealUnion a

end Novikov
