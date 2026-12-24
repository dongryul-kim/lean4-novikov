import Novikov.Descent.Abstract.BaseChange

/-!
# Functorial coherence for descent base change

This file packages identity and composition base change of descent data as
natural isomorphisms.  Their unit and associativity laws are proved from the
standard scalar-extension identity, associativity, and tetrahedron coherence.
No pseudofunctor structure is installed.
-/

open CategoryTheory TensorProduct

namespace Novikov.Descent.Abstract

open Novikov.Miscellany

universe u

namespace DescentDatum

variable {C : CosimplicialRing.{u, u, u}}

/-- The underlying linear equivalence from identity base change back to the
original descent datum. -/
noncomputable def baseChangeIdLinearEquiv
    (M : DescentDatum.{u, u, u, u} C) :
    (M.baseChange (CosimplicialRingHom.id C)).M ≃ₗ[C.R₁] M.M :=
  baseChangeIdLinearEquivOfEq rfl M.M

/-- The identity-base-change linear equivalence on a pure tensor. -/
@[simp]
lemma baseChangeIdLinearEquiv_tmul
    (M : DescentDatum.{u, u, u, u} C) (c : C.R₁) (m : M.M) :
    baseChangeIdLinearEquiv M
        (letI : Algebra C.R₁ C.R₁ := (RingHom.id C.R₁).toAlgebra
         c ⊗ₜ[C.R₁] m) = c • m :=
  baseChangeIdLinearEquivOfEq_tmul rfl M.M c m

private lemma baseChangeId_pullbackBaseChangeπ₂
    (M : DescentDatum.{u, u, u, u} C) :
    (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
     baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap) ∘ₗ
        ((CosimplicialRingHom.id C).pullbackBaseChangeπ₂ M.M).symm.toLinearMap =
      (baseChangeIdLinearEquivOfEq rfl (π₂s C M.M)).toLinearMap := by
  let L := (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap) ∘ₗ
      ((CosimplicialRingHom.id C).pullbackBaseChangeπ₂ M.M).symm.toLinearMap
  let R := (baseChangeIdLinearEquivOfEq (R := C.R₂) rfl (π₂s C M.M)).toLinearMap
  change L = R
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [L.map_add, hx, hy]
      exact (R.map_add x y).symm
  | tmul r y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz =>
          simp only [TensorProduct.tmul_add, L.map_add, hy, hz]
          exact (R.map_add _ _).symm
      | tmul c m =>
          change (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
              baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
                (((CosimplicialRingHom.id C).pullbackBaseChangeπ₂ M.M).symm
                  (letI : Algebra C.R₂ C.R₂ := (RingHom.id C.R₂).toAlgebra
                   r ⊗ₜ[C.R₂]
                    (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
                     c ⊗ₜ[C.R₁] m)))) =
            baseChangeIdLinearEquivOfEq rfl (π₂s C M.M)
              (letI : Algebra C.R₂ C.R₂ := (RingHom.id C.R₂).toAlgebra
               r ⊗ₜ[C.R₂]
                (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
                 c ⊗ₜ[C.R₁] m))
          rw [CosimplicialRingHom.pullbackBaseChangeπ₂_symm_tmul']
          change (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
              baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
                ((c • r) ⊗ₜ[C.R₁]
                  (show baseChange_along (RingHom.id C.R₁) M.M from
                    letI : Algebra C.R₁ C.R₁ := (RingHom.id C.R₁).toAlgebra
                    (1 : C.R₁) ⊗ₜ[C.R₁] m))) =
            baseChangeIdLinearEquivOfEq rfl (π₂s C M.M)
              (letI : Algebra C.R₂ C.R₂ := (RingHom.id C.R₂).toAlgebra
               r ⊗ₜ[C.R₂]
                (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
                 c ⊗ₜ[C.R₁] m))
          rw [baseChangeMap_tmul]
          rw [baseChangeIdLinearEquivOfEq_tmul]
          have he :
              (baseChangeIdLinearEquivOfEq rfl M.M)
                (show baseChange_along (RingHom.id C.R₁) M.M from
                  letI : Algebra C.R₁ C.R₁ := (RingHom.id C.R₁).toAlgebra
                  (1 : C.R₁) ⊗ₜ[C.R₁] m) = m := by
            rw [baseChangeIdLinearEquivOfEq_tmul, one_smul]
          letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
          rw [TensorProduct.smul_tmul', Algebra.smul_def]
          congr 1
          change c * r = r * c
          rw [mul_comm]

private lemma baseChangeId_commute (M : DescentDatum.{u, u, u, u} C) :
    M.φ.toLinearMap ∘ₗ
        baseChangeMap C.π₁ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap =
      baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap ∘ₗ
        ((CosimplicialRingHom.id C).baseChangePhi M).toLinearMap := by
  let L := M.φ.toLinearMap ∘ₗ
    baseChangeMap C.π₁ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
  let R := baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap ∘ₗ
    ((CosimplicialRingHom.id C).baseChangePhi M).toLinearMap
  change L = R
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [L.map_add, hx, hy]
      exact (R.map_add x y).symm
  | tmul r y =>
      let e : baseChange_along (RingHom.id C.R₁) M.M ≃ₗ[C.R₁] M.M :=
        baseChangeIdLinearEquivOfEq rfl M.M
      let m := e y
      have hy : y = e.symm m := by simp [m]
      rw [hy]
      dsimp only [L, R]
      simp only [LinearMap.comp_apply]
      rw [baseChangeIdLinearEquivOfEq_symm_apply]
      rw [baseChangeMap_tmul]
      have he :
          (baseChangeIdLinearEquivOfEq rfl M.M)
            (show baseChange_along (RingHom.id C.R₁) M.M from
              letI : Algebra C.R₁ C.R₁ := (RingHom.id C.R₁).toAlgebra
              (1 : C.R₁) ⊗ₜ[C.R₁] m) = m := by
        rw [baseChangeIdLinearEquivOfEq_tmul, one_smul]
      have hinput :
          (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
           r ⊗ₜ[C.R₁]
            (baseChangeIdLinearEquivOfEq rfl M.M
              (show baseChange_along (RingHom.id C.R₁) M.M from
                letI : Algebra C.R₁ C.R₁ := (RingHom.id C.R₁).toAlgebra
                (1 : C.R₁) ⊗ₜ[C.R₁] m))) =
            (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
             r ⊗ₜ[C.R₁] m) :=
        congrArg (fun z : M.M =>
          letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
          r ⊗ₜ[C.R₁] z) he
      calc
        _ = M.φ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
              r ⊗ₜ[C.R₁] m) := congrArg M.φ hinput
        _ = _ := by
          change M.φ
              (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
               r ⊗ₜ[C.R₁] m) =
            (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
             baseChangeMap C.π₂ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
              ((CosimplicialRingHom.id C).baseChangePhi M
                (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                 r ⊗ₜ[C.R₁]
                  (letI : Algebra C.R₁ C.R₁ := (RingHom.id C.R₁).toAlgebra
                   (1 : C.R₁) ⊗ₜ[C.R₁] m))))
          rw [CosimplicialRingHom.baseChangePhi_tmul]
          have htri := LinearMap.congr_fun
            (baseChangeId_pullbackBaseChangeπ₂ M)
            (letI : Algebra C.R₂ C.R₂ := (RingHom.id C.R₂).toAlgebra
             (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
              (1 : C.R₁) • r) ⊗ₜ[C.R₂]
                (M.φ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                  (1 : C.R₂) ⊗ₜ[C.R₁] m)))
          have hlid :
              (baseChangeIdLinearEquivOfEq rfl (π₂s C M.M))
                (letI : Algebra C.R₂ C.R₂ := (RingHom.id C.R₂).toAlgebra
                 (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                  (1 : C.R₁) • r) ⊗ₜ[C.R₂]
                    (M.φ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                      (1 : C.R₂) ⊗ₜ[C.R₁] m))) =
                (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                 (1 : C.R₁) • r) •
                    (M.φ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                      (1 : C.R₂) ⊗ₜ[C.R₁] m)) :=
            baseChangeIdLinearEquivOfEq_tmul rfl (π₂s C M.M)
              (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
               (1 : C.R₁) • r)
              (M.φ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                (1 : C.R₂) ⊗ₜ[C.R₁] m))
          have htri' := htri.trans hlid
          erw [LinearMap.comp_apply] at htri'
          calc
            _ = (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
                  ((1 : C.R₁) • r : C.R₂)) •
                (M.φ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                  (1 : C.R₂) ⊗ₜ[C.R₁] m)) := by
              rw [← map_smul]
              congr 1
              letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
              rw [TensorProduct.smul_tmul', Algebra.smul_def]
              congr 1
              simp [Algebra.smul_def]
            _ = _ := htri'.symm

private noncomputable def baseChangeIdIsoApp
    (M : DescentDatum.{u, u, u, u} C) :
    M.baseChange (CosimplicialRingHom.id C) ≅ M := by
  let f : M.baseChange (CosimplicialRingHom.id C) ⟶ M :=
    { toLinearMap := (baseChangeIdLinearEquiv M).toLinearMap
      commute_φ := by
        change M.φ.toLinearMap ∘ₗ
              baseChangeMap C.π₁
                (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap =
            baseChangeMap C.π₂
                (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap ∘ₗ
              ((CosimplicialRingHom.id C).baseChangePhi M).toLinearMap
        exact baseChangeId_commute M }
  exact isoOfLinearEquiv f (baseChangeIdLinearEquiv M) rfl

end DescentDatum

/-- Base change along the identity cosimplicial-ring homomorphism is naturally
isomorphic to the identity functor. -/
noncomputable def baseChangeIdIso (C : CosimplicialRing.{u, u, u}) :
    baseChangeFunctor (CosimplicialRingHom.id C) ≅
      𝟭 (DescentDatum.{u, u, u, u} C) :=
  NatIso.ofComponents
    (fun M => DescentDatum.baseChangeIdIsoApp M)
    (fun {M N} f => by
      apply DescentDatum.hom_ext
      change (baseChangeIdLinearEquivOfEq rfl N.M).toLinearMap.comp
          (baseChangeMap (RingHom.id C.R₁) f.toLinearMap) =
        f.toLinearMap.comp
          (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
      apply DFunLike.ext _ _
      intro x
      exact baseChangeIdLinearEquivOfEq_naturality rfl f.toLinearMap x)

/-- Iterated descent base change is naturally isomorphic to base change along
the composite cosimplicial-ring homomorphism. -/
noncomputable def baseChangeCompIso
    {C D E : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E) :
    (baseChangeFunctor F : DescentDatum.{u, u, u, u} C ⥤ DescentDatum.{u, u, u, u} D) ⋙
        baseChangeFunctor G ≅
      (baseChangeFunctor (G.comp F) :
        DescentDatum.{u, u, u, u} C ⥤ DescentDatum.{u, u, u, u} E) :=
  NatIso.ofComponents
    (fun M => M.baseChangeCompIso F G)
    (fun {M N} f => by
      apply DescentDatum.hom_ext
      change (baseChange_assoc F.f₁ G.f₁ N.M).toLinearMap.comp
          (baseChangeMap G.f₁ (baseChangeMap F.f₁ f.toLinearMap)) =
        (baseChangeMap (G.f₁.comp F.f₁) f.toLinearMap).comp
          (baseChange_assoc F.f₁ G.f₁ M.M).toLinearMap
      exact baseChange_assoc_baseChangeMap_naturality F.f₁ G.f₁ f.toLinearMap)

/-- The forward component of the composition natural isomorphism is the
existing objectwise descent comparison. -/
@[simp]
lemma baseChangeCompIso_hom_app
    {C D E : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (baseChangeCompIso F G).hom.app M = (M.baseChangeCompIso F G).hom :=
  rfl

/-- The inverse component of the composition natural isomorphism is the
inverse of the existing objectwise descent comparison. -/
@[simp]
lemma baseChangeCompIso_inv_app
    {C D E : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (baseChangeCompIso F G).inv.app M = (M.baseChangeCompIso F G).inv :=
  rfl

/-- The forward identity-base-change component has the canonical identity
scalar-extension map. -/
@[simp]
lemma baseChangeIdIso_hom_toLinearMap
    (C : CosimplicialRing.{u, u, u}) (M : DescentDatum.{u, u, u, u} C) :
    ((baseChangeIdIso C).hom.app M).toLinearMap =
      (DescentDatum.baseChangeIdLinearEquiv M).toLinearMap :=
  rfl

/-- The inverse identity-base-change component has the inverse canonical
identity scalar-extension map. -/
@[simp]
lemma baseChangeIdIso_inv_toLinearMap
    (C : CosimplicialRing.{u, u, u}) (M : DescentDatum.{u, u, u, u} C) :
    ((baseChangeIdIso C).inv.app M).toLinearMap =
      (DescentDatum.baseChangeIdLinearEquiv M).symm.toLinearMap :=
  rfl

/-- Right-unit coherence for composition base change.  The `eqToHom` transports
along `(id D).comp F = F`. -/
lemma baseChangeCompIso_right_unit
    {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    (baseChangeCompIso F (CosimplicialRingHom.id D)).hom.app M ≫
        eqToHom (congrArg (fun K => M.baseChange K)
          (CosimplicialRingHom.id_comp F)) =
      (baseChangeIdIso D).hom.app (M.baseChange F) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, baseChangeCompIso_hom_app,
    DescentDatum.baseChangeCompIso_hom_toLinearMap,
    baseChangeIdIso_hom_toLinearMap]
  let h : (RingHom.id D.R₁).comp F.f₁ = F.f₁ := by ext; rfl
  change (baseChange_assoc_eq F.f₁ (RingHom.id D.R₁) h M.M).toLinearMap =
    (baseChangeIdLinearEquivOfEq rfl (baseChange_along F.f₁ M.M)).toLinearMap
  exact baseChange_assoc_eq_right_id F.f₁ h M.M

/-- Left-unit coherence for composition base change.  The `eqToHom` transports
along `F.comp (id C) = F`. -/
lemma baseChangeCompIso_left_unit
    {C D : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (M : DescentDatum.{u, u, u, u} C) :
    (baseChangeCompIso (CosimplicialRingHom.id C) F).hom.app M ≫
        eqToHom (congrArg (fun K => M.baseChange K)
          (CosimplicialRingHom.comp_id F)) =
      (baseChangeFunctor F).map ((baseChangeIdIso C).hom.app M) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, baseChangeCompIso_hom_app,
    DescentDatum.baseChangeCompIso_hom_toLinearMap,
    baseChangeFunctor_map, DescentDatum.Hom.baseChange_toLinearMap,
    baseChangeIdIso_hom_toLinearMap]
  let h : F.f₁.comp (RingHom.id C.R₁) = F.f₁ := by ext; rfl
  change (baseChange_assoc_eq (RingHom.id C.R₁) F.f₁ h M.M).toLinearMap =
    baseChangeMap F.f₁ (baseChangeIdLinearEquivOfEq rfl M.M).toLinearMap
  exact baseChange_assoc_eq_left_id F.f₁ h M.M

/-- Associativity coherence for three successive descent base changes.  It is
the categorical specialization of `baseChange_assoc_tetrahedron`. -/
lemma baseChangeCompIso_assoc
    {C D E H : CosimplicialRing.{u, u, u}}
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (K : CosimplicialRingHom E H) (M : DescentDatum.{u, u, u, u} C) :
    (baseChangeFunctor K).map ((baseChangeCompIso F G).hom.app M) ≫
        (baseChangeCompIso (G.comp F) K).hom.app M =
      ((baseChangeCompIso G K).hom.app (M.baseChange F) ≫
          (baseChangeCompIso F (K.comp G)).hom.app M) ≫
        eqToHom (congrArg (fun L => M.baseChange L)
          (CosimplicialRingHom.comp_assoc F G K)) := by
  apply DescentDatum.hom_ext
  simp only [DescentDatum.comp_toLinearMap, baseChangeFunctor_map,
    DescentDatum.Hom.baseChange_toLinearMap, baseChangeCompIso_hom_app,
    DescentDatum.baseChangeCompIso_hom_toLinearMap]
  exact baseChange_assoc_tetrahedron F.f₁ G.f₁ K.f₁

end Novikov.Descent.Abstract
