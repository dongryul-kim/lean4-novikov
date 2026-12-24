import Novikov.Descent.Abstract.BaseChange
import Novikov.Descent.Abstract.Constant

open TensorProduct CategoryTheory

/-!
# The structure sheaf in abstract descent

This file defines the canonical self-base-change equivalence, the unit or
structure-sheaf descent datum, its compatibility with base change, and its
identification with constant descent of the rank-one free module.
-/

namespace Novikov.Descent.Abstract
open Novikov.Miscellany

section Self

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of the ring along a ring homomorphism, identified with the target ring. -/
noncomputable def baseChangeSelfEquiv (f : R →+* S) :
    baseChange_along f R ≃ₗ[S] S := by
  letI : Algebra R S := f.toAlgebra
  exact TensorProduct.AlgebraTensorModule.rid R S S

@[simp]
lemma baseChangeSelfEquiv_tmul (f : R →+* S) (s : S) (r : R) :
    baseChangeSelfEquiv f ((letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] r)) =
      f r * s := by
  letI : Algebra R S := f.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid R S S) (s ⊗ₜ[R] r) = f r * s
  rw [TensorProduct.AlgebraTensorModule.rid_tmul]
  rfl

@[simp]
lemma baseChangeSelfEquiv_symm_apply (f : R →+* S) (s : S) :
    (baseChangeSelfEquiv f).symm s =
      (letI : Algebra R S := f.toAlgebra; s ⊗ₜ[R] (1 : R)) := by
  letI : Algebra R S := f.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid R S S).symm s = s ⊗ₜ[R] (1 : R)
  rw [TensorProduct.AlgebraTensorModule.rid_symm_apply]

/-- The self-base-change identification along a composite ring homomorphism
factors through the associativity comparison and the individual
identifications. -/
lemma baseChangeSelfEquiv_comp {T : Type*} [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    (baseChangeSelfEquiv (g.comp f)).toLinearMap =
      (baseChangeSelfEquiv g).toLinearMap ∘ₗ
        (baseChangeMap g (baseChangeSelfEquiv f).toLinearMap ∘ₗ
          (baseChange_assoc f g R).symm.toLinearMap) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t r =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        baseChange_assoc_symm_tmul, baseChangeMap_tmul,
        baseChangeSelfEquiv_tmul, RingHom.comp_apply, mul_one]

/-- The commutative-square comparison for a commuting cube of scalar
extensions intertwines the self-base-change identification with the canonical
tensor-unit identifications. -/
lemma baseChangeSquare_baseChangeSelfEquiv_comp_rid
    {A B C T : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    (π₀ : A →+* B) (f₀ : A →+* C) (f₁ : B →+* T) (π : C →+* T)
    (h : f₁.comp π₀ = π.comp f₀) :
    (baseChangeSelfEquiv f₁).toLinearMap ∘ₗ
        baseChangeMap f₁
          (letI : Algebra A B := π₀.toAlgebra
           (TensorProduct.AlgebraTensorModule.rid A B B).toLinearMap) =
      (letI : Algebra C T := π.toAlgebra
       (TensorProduct.AlgebraTensorModule.rid C T T).toLinearMap) ∘ₗ
        (baseChangeMap π (baseChangeSelfEquiv f₀).toLinearMap ∘ₗ
          (baseChangeSquare π₀ f₀ f₁ π h A).toLinearMap) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t y =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
      | tmul s a =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
            baseChangeMap_tmul, baseChangeSquare_tmul, baseChangeSelfEquiv_tmul,
            TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def,
            RingHom.algebraMap_toAlgebra, map_mul, mul_one]
          have ha : f₁ (π₀ a) = π (f₀ a) := RingHom.congr_fun h a
          rw [ha]
          ring

/-- Pulling back the canonical self-base-change equivalence remains canonical. -/
lemma pullbackMap_baseChangeSelfEquiv
    {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f₁ f₂ : R₁ →+* R₂) (g : R₂ →+* R₃)
    {h₁ h₂ : R₁ →+* R₃} (hh₁ : g.comp f₁ = h₁) (hh₂ : g.comp f₂ = h₂) :
    pullbackMap f₁ f₂ g hh₁ hh₂ R₁ R₁
      ((baseChangeSelfEquiv f₁).trans (baseChangeSelfEquiv f₂).symm) =
    (baseChangeSelfEquiv h₁).trans (baseChangeSelfEquiv h₂).symm := by
  subst hh₁
  subst hh₂
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | tmul r a =>
      rw [pullbackMap_tmul_apply]
      simp [baseChangeSelfEquiv_tmul, baseChangeSelfEquiv_symm_apply, Algebra.smul_def,
        RingHom.algebraMap_toAlgebra, mul_comm]

end Self

/-- The unit/structure-sheaf descent datum over a cosimplicial ring. -/
noncomputable def structureSheaf (C : CosimplicialRing) : DescentDatum C := by
  refine
    { M := C.R₁
      instAddCommGroup := inferInstance
      instModule := inferInstance
      instFinite := inferInstance
      instProjective := inferInstance
      φ := (baseChangeSelfEquiv C.π₁).trans (baseChangeSelfEquiv C.π₂).symm
      cocycle := ?_ }
  have h12 := pullbackMap_baseChangeSelfEquiv C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
  have h23 := pullbackMap_baseChangeSelfEquiv C.π₁ C.π₂ C.π₂₃ rfl rfl
  have h13 := pullbackMap_baseChangeSelfEquiv C.π₁ C.π₂ C.π₁₃
    C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
  unfold pullbackMap_12 pullbackMap_23 pullbackMap_13
  simp only [h12, h23, h13]
  ext x
  change (baseChangeSelfEquiv C.ρ₃).symm
      ((baseChangeSelfEquiv C.ρ₂)
        ((baseChangeSelfEquiv C.ρ₂).symm ((baseChangeSelfEquiv C.ρ₁) x))) =
    (baseChangeSelfEquiv C.ρ₃).symm ((baseChangeSelfEquiv C.ρ₁) x)
  rw [LinearEquiv.apply_symm_apply]

@[simp]
private lemma structureSheaf_φ_tmul (C : CosimplicialRing) (r : C.R₂) (a : C.R₁) :
    (structureSheaf C).φ
      (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; r ⊗ₜ[C.R₁] a) =
    (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; (C.π₁ a * r) ⊗ₜ[C.R₁] (1 : C.R₁)) := by
  change (baseChangeSelfEquiv C.π₂).symm
      (baseChangeSelfEquiv C.π₁ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; r ⊗ₜ[C.R₁] a)) = _
  rw [baseChangeSelfEquiv_tmul, baseChangeSelfEquiv_symm_apply]

namespace CosimplicialRingHom

variable {C D : CosimplicialRing} (F : CosimplicialRingHom C D)

/-- The structure-sheaf base-change comparison is a morphism of descent data. -/
private lemma structureSheafBaseChangeIso_hom_commute :
    (structureSheaf D).φ.toLinearMap ∘ₗ
        (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
         LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap) ∘ₗ
        (F.baseChangePhi (structureSheaf C)).toLinearMap := by
  let e := baseChangeSelfEquiv F.f₁
  let L := (structureSheaf D).φ.toLinearMap ∘ₗ
    (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
     LinearMap.baseChange D.R₂ e.toLinearMap)
  let R := (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
    LinearMap.baseChange D.R₂ e.toLinearMap) ∘ₗ (F.baseChangePhi (structureSheaf C)).toLinearMap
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
      | tmul s a =>
          letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
          let same : (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra; D.R₂ ⊗[D.R₁] D.R₁) :=
            (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
             (D.π₁ ((baseChangeSelfEquiv F.f₁) (s ⊗ₜ[C.R₁] a)) * r) ⊗ₜ[D.R₁] (1 : D.R₁))
          have hbc1 :
              (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
               LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap
                (r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] a))) =
              (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
               r ⊗ₜ[D.R₁] ((baseChangeSelfEquiv F.f₁) (s ⊗ₜ[C.R₁] a))) := by
            letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
            rw [LinearMap.baseChange_tmul]
            rfl
          have hL :
              (structureSheaf D).φ
                ((letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
                  LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap
                    (r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] a)))) = same := by
            refine (congrArg (fun z => (structureSheaf D).φ z) hbc1).trans ?_
            exact structureSheaf_φ_tmul D r (e (s ⊗ₜ[C.R₁] a))
          have hphi := F.baseChangePhi_tmul (structureSheaf C) r s a
          have hR :
              (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
               LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap)
                  (F.baseChangePhi (structureSheaf C)
                    (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
                     r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] a))) = same := by
            calc
              (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
               LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap)
                  (F.baseChangePhi (structureSheaf C)
                    (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra;
                     r ⊗ₜ[D.R₁] (s ⊗ₜ[C.R₁] a))) =
                (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                 LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap)
                  ((F.pullbackBaseChangeπ₂ (structureSheaf C).M).symm
                    ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
                      letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
                      (s • r) ⊗ₜ[C.R₂]
                        ((structureSheaf C).φ ((letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra;
                          (1 : C.R₂) ⊗ₜ[C.R₁] a)))))) := by
                    rw [hphi]
              _ = same := by
                    rw [structureSheaf_φ_tmul]
                    let u : D.R₂ := (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra; s • r)
                    have hpb := F.pullbackBaseChangeπ₂_symm_tmul' (structureSheaf C).M
                      u (C.π₁ a * 1) (1 : C.R₁)
                    have hbc2 (v : D.R₂) :
                        (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                         LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap
                          (v ⊗ₜ[D.R₁] ((1 : D.R₁) ⊗ₜ[C.R₁] (1 : C.R₁)))) =
                        (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                         v ⊗ₜ[D.R₁] ((baseChangeSelfEquiv F.f₁)
                          ((1 : D.R₁) ⊗ₜ[C.R₁] (1 : C.R₁)))) := by
                      letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                      rw [LinearMap.baseChange_tmul]
                      rfl
                    calc
                      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                       LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap)
                          ((F.pullbackBaseChangeπ₂ (structureSheaf C).M).symm
                            ((letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
                              u ⊗ₜ[C.R₂]
                                (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
                                 (C.π₁ a * 1) ⊗ₜ[C.R₁] (1 : C.R₁)))) ) =
                        (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                         LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap)
                          ((letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                            letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
                            ((C.π₁ a * 1) • u) ⊗ₜ[D.R₁]
                              ((1 : D.R₁) ⊗ₜ[C.R₁] (1 : C.R₁)))) := by
                            exact congrArg (fun z =>
                              (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
                               LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).toLinearMap) z) hpb
                      _ = same := by
                        rw [hbc2]
                        dsimp [same, u]
                        rw [baseChangeSelfEquiv_tmul, baseChangeSelfEquiv_tmul]
                        simp only [CosimplicialRingHom.map_π₁_apply, Algebra.smul_def,
                          RingHom.algebraMap_toAlgebra, map_mul, map_one, mul_one]
                        ring_nf
          exact hL.trans hR.symm

/-- The inverse structure-sheaf base-change comparison is a morphism of descent data. -/
private lemma structureSheafBaseChangeIso_inv_commute :
    (F.baseChangePhi (structureSheaf C)).toLinearMap ∘ₗ
        (letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
         LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).symm.toLinearMap) =
      (letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
       LinearMap.baseChange D.R₂ (baseChangeSelfEquiv F.f₁).symm.toLinearMap) ∘ₗ
        (structureSheaf D).φ.toLinearMap := by
  let e := baseChangeSelfEquiv F.f₁
  let B := letI : Algebra D.R₁ D.R₂ := D.π₁.toAlgebra
    LinearEquiv.baseChange D.R₁ D.R₂ _ _ e
  let G := letI : Algebra D.R₁ D.R₂ := D.π₂.toAlgebra
    LinearEquiv.baseChange D.R₁ D.R₂ _ _ e
  exact Novikov.Miscellany.linearMap_comp_symm_of_comp (B := B) (C := G)
    (structureSheafBaseChangeIso_hom_commute F)

/-- Base change carries the structure sheaf to the structure sheaf. -/
noncomputable def structureSheafBaseChangeIso :
    (structureSheaf C).baseChange F ≅ structureSheaf D := by
  let e := baseChangeSelfEquiv F.f₁
  refine
    { hom := { toLinearMap := e.toLinearMap
               commute_φ := structureSheafBaseChangeIso_hom_commute F }
      inv := { toLinearMap := e.symm.toLinearMap
               commute_φ := structureSheafBaseChangeIso_inv_commute F }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro x
    exact e.left_inv x
  · apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro x
    exact e.right_inv x

/-- The forward carrier map of the structure-sheaf base-change comparison is
the canonical self-base-change equivalence. -/
@[simp]
lemma structureSheafBaseChangeIso_hom_toLinearMap :
    (F.structureSheafBaseChangeIso).hom.toLinearMap =
      (baseChangeSelfEquiv F.f₁).toLinearMap :=
  rfl

/-- The inverse carrier map of the structure-sheaf base-change comparison is
the inverse canonical self-base-change equivalence. -/
@[simp]
lemma structureSheafBaseChangeIso_inv_toLinearMap :
    (F.structureSheafBaseChangeIso).inv.toLinearMap =
      (baseChangeSelfEquiv F.f₁).symm.toLinearMap :=
  rfl

/-- The forward structure-sheaf base-change comparison on a pure tensor. -/
lemma structureSheafBaseChangeIso_hom_tmul (s : D.R₁) (r : C.R₁) :
    (F.structureSheafBaseChangeIso).hom.toLinearMap
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       s ⊗ₜ[C.R₁] r) = F.f₁ r * s :=
  baseChangeSelfEquiv_tmul F.f₁ s r

/-- The inverse structure-sheaf base-change comparison sends an element to its
canonical pure-tensor representative. -/
lemma structureSheafBaseChangeIso_inv_apply (s : D.R₁) :
    (F.structureSheafBaseChangeIso).inv.toLinearMap s =
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       s ⊗ₜ[C.R₁] (1 : C.R₁)) :=
  baseChangeSelfEquiv_symm_apply F.f₁ s

end CosimplicialRingHom

/-- The constant descent datum attached to the rank-one free module is the structure sheaf:
the forward comparison commutes with descent isomorphisms. -/
private lemma constantDescentDatumUnitIso_hom_commute (E : ExtendedCosimplicialRing) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    (structureSheaf E.toCosimplicialRing).φ.toLinearMap ∘ₗ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         LinearMap.baseChange E.R₂
          (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).toLinearMap) =
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       LinearMap.baseChange E.R₂
        (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).toLinearMap) ∘ₗ
        (constantDescentDatum E E.R₀).φ.toLinearMap := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let e := TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁
  let L := (structureSheaf E.toCosimplicialRing).φ.toLinearMap ∘ₗ
    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
     LinearMap.baseChange E.R₂ e.toLinearMap)
  let R := (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
    LinearMap.baseChange E.R₂ e.toLinearMap) ∘ₗ (constantDescentDatum E E.R₀).φ.toLinearMap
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
      | tmul s a =>
          let same : (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra; E.R₂ ⊗[E.R₁] E.R₁) :=
            (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
             (E.π₁ (e (s ⊗ₜ[E.R₀] a)) * r) ⊗ₜ[E.R₁] (1 : E.R₁))
          have hbc1 :
              (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
               LinearMap.baseChange E.R₂ e.toLinearMap
                (r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] a))) =
              (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
               r ⊗ₜ[E.R₁] (e (s ⊗ₜ[E.R₀] a))) := by
            letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
            rw [LinearMap.baseChange_tmul]
            rfl
          have hL :
              (structureSheaf E.toCosimplicialRing).φ
                ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
                  LinearMap.baseChange E.R₂ e.toLinearMap
                    (r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] a)))) = same := by
            refine (congrArg (fun z => (structureSheaf E.toCosimplicialRing).φ z) hbc1).trans ?_
            exact structureSheaf_φ_tmul E.toCosimplicialRing r (e (s ⊗ₜ[E.R₀] a))
          have hbc2 (u : E.R₂) :
              (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
               LinearMap.baseChange E.R₂ e.toLinearMap
                (u ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] a))) =
              (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
               u ⊗ₜ[E.R₁] (e ((1 : E.R₁) ⊗ₜ[E.R₀] a))) := by
            letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
            rw [LinearMap.baseChange_tmul]
            rfl
          have hR :
              (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
               LinearMap.baseChange E.R₂ e.toLinearMap)
                  ((constantDescentDatum E E.R₀).φ
                    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
                     r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] a))) = same := by
            calc
              (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
               LinearMap.baseChange E.R₂ e.toLinearMap)
                  ((constantDescentDatum E E.R₀).φ
                    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
                     r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] a))) =
                (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
                 LinearMap.baseChange E.R₂ e.toLinearMap)
                  ((letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
                    (E.π₁ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] a))) := by
                    rw [constantDescentDatum_φ_tmul]
              _ = same := by
                    rw [hbc2]
                    dsimp [same, e]
                    letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
                    change (E.π₁ s * r) ⊗ₜ[E.R₁] ((E.π₀ a) • (1 : E.R₁)) =
                      (E.π₁ (E.π₀ a * s) * r) ⊗ₜ[E.R₁] (1 : E.R₁)
                    rw [TensorProduct.tmul_smul]
                    change (E.π₂ (E.π₀ a) * (E.π₁ s * r)) ⊗ₜ[E.R₁] (1 : E.R₁) =
                      (E.π₁ (E.π₀ a * s) * r) ⊗ₜ[E.R₁] (1 : E.R₁)
                    have ha : E.π₂ (E.π₀ a) = E.π₁ (E.π₀ a) :=
                      (RingHom.congr_fun E.π₁_π₀_eq_π₂_π₀ a).symm
                    rw [ha]
                    simp only [map_mul]
                    ring_nf
          exact hL.trans hR.symm

/-- The constant descent datum attached to the rank-one free module is the structure sheaf:
the inverse comparison commutes with descent isomorphisms. -/
private lemma constantDescentDatumUnitIso_inv_commute (E : ExtendedCosimplicialRing) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    (constantDescentDatum E E.R₀).φ.toLinearMap ∘ₗ
        (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
         LinearMap.baseChange E.R₂
          (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).symm.toLinearMap) =
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       LinearMap.baseChange E.R₂
        (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).symm.toLinearMap) ∘ₗ
        (structureSheaf E.toCosimplicialRing).φ.toLinearMap := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let e := TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁
  let B := letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
    LinearEquiv.baseChange E.R₁ E.R₂ _ _ e
  let G := letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
    LinearEquiv.baseChange E.R₁ E.R₂ _ _ e
  exact Novikov.Miscellany.linearMap_comp_symm_of_comp (B := B) (C := G)
    (constantDescentDatumUnitIso_hom_commute E)

/-- The constant descent datum associated to `R₀` is the structure sheaf. -/
noncomputable def constantDescentDatumUnitIso (E : ExtendedCosimplicialRing) :
    constantDescentDatum E E.R₀ ≅ structureSheaf E.toCosimplicialRing := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let e := TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁
  refine
    { hom := { toLinearMap := e.toLinearMap
               commute_φ := constantDescentDatumUnitIso_hom_commute E }
      inv := { toLinearMap := e.symm.toLinearMap
               commute_φ := constantDescentDatumUnitIso_inv_commute E }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro x
    exact e.left_inv x
  · apply DescentDatum.hom_ext
    apply LinearMap.ext
    intro x
    exact e.right_inv x

/-- The forward carrier map of the constant-unit comparison is the canonical
right tensor-unit equivalence. -/
@[simp]
lemma constantDescentDatumUnitIso_hom_toLinearMap (E : ExtendedCosimplicialRing) :
    (constantDescentDatumUnitIso E).hom.toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).toLinearMap) :=
  rfl

/-- The inverse carrier map of the constant-unit comparison is the inverse
right tensor-unit equivalence. -/
@[simp]
lemma constantDescentDatumUnitIso_inv_toLinearMap (E : ExtendedCosimplicialRing) :
    (constantDescentDatumUnitIso E).inv.toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).symm.toLinearMap) :=
  rfl

/-- The forward constant-unit comparison on a pure tensor. -/
lemma constantDescentDatumUnitIso_hom_tmul (E : ExtendedCosimplicialRing)
    (s : E.R₁) (r : E.R₀) :
    (constantDescentDatumUnitIso E).hom.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       s ⊗ₜ[E.R₀] r) = E.π₀ r * s := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁)
    (s ⊗ₜ[E.R₀] r) = E.π₀ r * s
  rw [TensorProduct.AlgebraTensorModule.rid_tmul]
  rfl

/-- The inverse constant-unit comparison sends an element to its canonical
pure-tensor representative. -/
lemma constantDescentDatumUnitIso_inv_apply (E : ExtendedCosimplicialRing)
    (s : E.R₁) :
    (constantDescentDatumUnitIso E).inv.toLinearMap s =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       s ⊗ₜ[E.R₀] (1 : E.R₀)) := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact TensorProduct.AlgebraTensorModule.rid_symm_apply E.R₀ E.R₁ s

end Novikov.Descent.Abstract
