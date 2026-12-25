module

public import Novikov.Descent.Abstract.BaseChange.Pullback
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.Ring

/-!
# The scalar extension functor on descent data and its composition isomorphism
-/

@[expose] public section

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra TensorProduct

/-- Base change preserves invariant elements. -/
lemma DescentDatum.delta_baseChange_unit {C D : CosimplicialRing}
    (F : CosimplicialRingHom C D) (M : DescentDatum C) {m : M.M}
    (h : M.delta m = baseChangeUnit C.π₂ m) :
    (M.baseChange F).delta (baseChangeUnit F.f₁ m) =
      baseChangeUnit D.π₂ (baseChangeUnit F.f₁ m) := by
  refine (F.baseChangePhi_tmul M 1 1 m).trans ?_
  let := D.π₁.toAlgebra
  rw [one_smul]
  exact (congrArg (fun x => (F.pullbackBaseChangeπ₂ M.M).symm (baseChangeUnit F.f₂ x)) h).trans
    (F.pullbackBaseChangeπ₂_symm_tmul M.M 1 m)

/-- The carrier equivalence from the stored base-change datum to the canonical
scalar-extension tensor product.  This only transports the module-instance
presentation; its underlying function is the identity. -/
noncomputable def DescentDatum.baseChangeCarrierEquiv
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) :
    (M.baseChange F).M ≃ₗ[D.R₁] baseChangeAlong F.f₁ M.M := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  let rawAdd : AddCommGroup (baseChangeAlong F.f₁ M.M) := inferInstance
  let rawMod : Module D.R₁ (baseChangeAlong F.f₁ M.M) := inferInstance
  let N := M.baseChange F
  letI : AddCommGroup N.M := N.instAddCommGroup
  letI : Module D.R₁ N.M := N.instModule
  have hadd : N.instAddCommGroup = rawAdd := by
    apply AddCommGroup.ext
    rfl
  have hmod : N.instModule = rawMod := by
    apply Module.ext
    rfl
  exact
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intro x y; cases hadd.symm; cases hmod.symm; rfl
      map_smul' := by intro r x; cases hadd.symm; cases hmod.symm; rfl }

/-- The base-change carrier equivalence is the identity on elements. -/
@[simp]
lemma DescentDatum.baseChangeCarrierEquiv_apply
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) (x : (M.baseChange F).M) :
    M.baseChangeCarrierEquiv F x = x :=
  rfl

/-- The inverse base-change carrier equivalence is the identity on elements. -/
@[simp]
lemma DescentDatum.baseChangeCarrierEquiv_symm_apply
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) (x : baseChangeAlong F.f₁ M.M) :
    (M.baseChangeCarrierEquiv F).symm x = x :=
  rfl

/-- The carrier of descent base change is the standard tensor product. -/
lemma DescentDatum.baseChange_M
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) :
    (M.baseChange F).M =
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       D.R₁ ⊗[C.R₁] M.M) :=
  rfl

/-- The descent isomorphism of a base-changed datum is the canonical
pullback/base-change comparison. -/
@[simp]
lemma DescentDatum.baseChange_φ
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M : DescentDatum C) :
    (M.baseChange F).φ = F.baseChangePhi M :=
  rfl

/-- Base change of a morphism of descent data along a homomorphism of cosimplicial
rings.  The underlying linear map is `LinearMap.baseChange D.R₁ f.toLinearMap`; the
`commute_φ` condition is `baseChangePhi_naturality`. -/
noncomputable def DescentDatum.Hom.baseChange
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f : M ⟶ N) :
    M.baseChange F ⟶ N.baseChange F := by
  letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  refine { toLinearMap := LinearMap.baseChange D.R₁ f.toLinearMap, commute_φ := ?_ }
  exact F.baseChangePhi_naturality f

/-- The underlying linear map of descent base change is standard scalar
extension of the original descent morphism. -/
@[simp]
lemma DescentDatum.Hom.baseChange_toLinearMap
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f : M ⟶ N) :
    (f.baseChange F).toLinearMap =
      Novikov.LinearAlgebra.baseChangeMap F.f₁ f.toLinearMap :=
  rfl

/-- Descent base change of a morphism on a pure tensor. -/
@[simp]
lemma DescentDatum.Hom.baseChange_tmul
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f : M ⟶ N) (d : D.R₁) (m : M.M) :
    f.baseChange F
        (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
         d ⊗ₜ[C.R₁] m) =
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       d ⊗ₜ[C.R₁] f m) :=
  Novikov.LinearAlgebra.baseChangeMap_tmul F.f₁ f.toLinearMap d m

/-- Descent base change preserves the zero morphism. -/
lemma DescentDatum.Hom.baseChange_zero
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    (M N : DescentDatum C) :
    (0 : M ⟶ N).baseChange F = 0 := by
  apply DescentDatum.hom_ext
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact LinearMap.baseChange_zero

/-- Descent base change preserves addition of morphisms. -/
lemma DescentDatum.Hom.baseChange_add
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D)
    {M N : DescentDatum C} (f g : M ⟶ N) :
    (f + g).baseChange F = f.baseChange F + g.baseChange F := by
  apply DescentDatum.hom_ext
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact LinearMap.baseChange_add f.toLinearMap g.toLinearMap

open CategoryTheory in
/-- Base change of descent data along a homomorphism of cosimplicial rings, as a
functor `DescentDatum C ⥤ DescentDatum D`. -/
noncomputable def baseChangeFunctor {C D : CosimplicialRing} (F : CosimplicialRingHom C D) :
    DescentDatum C ⥤ DescentDatum D where
  obj M := M.baseChange F
  map f := DescentDatum.Hom.baseChange F f
  map_id M := by
    apply DescentDatum.hom_ext
    let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    change LinearMap.baseChange D.R₁ (LinearMap.id) = LinearMap.id
    exact LinearMap.baseChange_id
  map_comp f g := by
    apply DescentDatum.hom_ext
    let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
    change LinearMap.baseChange D.R₁ (g.toLinearMap ∘ₗ f.toLinearMap) =
      LinearMap.baseChange D.R₁ g.toLinearMap ∘ₗ LinearMap.baseChange D.R₁ f.toLinearMap
    exact LinearMap.baseChange_comp _ _

@[simp]
lemma baseChangeFunctor_obj {C D : CosimplicialRing}
    (F : CosimplicialRingHom C D) (M : DescentDatum C) :
    (baseChangeFunctor F).obj M = M.baseChange F :=
  rfl

@[simp]
lemma baseChangeFunctor_map {C D : CosimplicialRing}
    (F : CosimplicialRingHom C D) {M N : DescentDatum C} (f : M ⟶ N) :
    (baseChangeFunctor F).map f = f.baseChange F :=
  rfl

/-- Base change is additive on descent morphisms. -/
noncomputable instance baseChangeFunctorAdditive
    {C D : CosimplicialRing} (F : CosimplicialRingHom C D) :
    (baseChangeFunctor F).Additive where
  map_add := by
    intro M N f g
    exact DescentDatum.Hom.baseChange_add F f g

/-! ### Composition of base change -/

section BaseChangeComp

open CategoryTheory

universe u

variable {C D E : CosimplicialRing.{u, u, u}}

private lemma pullbackBaseChangeπ₂_comp
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C)
    (r : E.R₂) (s : E.R₁) (t : D.R₁) (y : π₂s C M.M) :
    let H := G.comp F
    let e := baseChangeAssoc F.f₁ G.f₁ M.M
    let aD : D.R₂ := D.π₁ t
    let aE : E.R₂ := E.π₁ s * r
    let rH : E.R₂ := E.π₁ (G.f₁ t * s) * r
    H.pullbackBaseChangeπ₂ M.M |>.symm
        (letI : Algebra C.R₂ E.R₂ := H.f₂.toAlgebra
         rH ⊗ₜ[C.R₂] y) =
      (baseChangeMap E.π₂ e.toLinearMap)
        (G.pullbackBaseChangeπ₂ (M.baseChange F).M |>.symm
          (letI : Algebra D.R₂ E.R₂ := G.f₂.toAlgebra
           aE ⊗ₜ[D.R₂]
            (F.pullbackBaseChangeπ₂ M.M |>.symm
              (letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
               aD ⊗ₜ[C.R₂] y)))) := by
  dsimp only
  let H := G.comp F
  let e := baseChangeAssoc F.f₁ G.f₁ M.M
  let aD : D.R₂ := D.π₁ t
  let aE : E.R₂ := E.π₁ s * r
  let rH : E.R₂ := E.π₁ (G.f₁ t * s) * r
  let mkH :=
    letI : Algebra C.R₂ E.R₂ := H.f₂.toAlgebra
    TensorProduct.mk C.R₂ E.R₂ (π₂s C M.M) rH
  let lhs : π₂s C M.M →+ π₂s E (M.baseChange H).M :=
    (H.pullbackBaseChangeπ₂ M.M).symm.toLinearMap.toAddMonoidHom.comp
      mkH.toAddMonoidHom
  let mkF :=
    letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
    TensorProduct.mk C.R₂ D.R₂ (π₂s C M.M) aD
  let fMap : π₂s C M.M →+ π₂s D (M.baseChange F).M :=
    (F.pullbackBaseChangeπ₂ M.M).symm.toLinearMap.toAddMonoidHom.comp
      mkF.toAddMonoidHom
  let mkG :=
    letI : Algebra D.R₂ E.R₂ := G.f₂.toAlgebra
    TensorProduct.mk D.R₂ E.R₂ (π₂s D (M.baseChange F).M) aE
  let gMap : π₂s D (M.baseChange F).M →+
      π₂s E ((M.baseChange F).baseChange G).M :=
    (G.pullbackBaseChangeπ₂ (M.baseChange F).M).symm.toLinearMap.toAddMonoidHom.comp
      mkG.toAddMonoidHom
  let bcMap := (baseChangeMap E.π₂ e.toLinearMap).toAddMonoidHom
  let rhs : π₂s C M.M →+ π₂s E (M.baseChange H).M :=
    bcMap.comp (gMap.comp fMap)
  change lhs y = rhs y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c m =>
      simp only [lhs, rhs, bcMap, gMap, mkG, fMap, mkF, mkH]
      change (H.pullbackBaseChangeπ₂ M.M).symm
          (letI : Algebra C.R₂ E.R₂ := H.f₂.toAlgebra
           rH ⊗ₜ[C.R₂]
            (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
             c ⊗ₜ[C.R₁] m)) =
        (baseChangeMap E.π₂ e.toLinearMap)
          ((G.pullbackBaseChangeπ₂ (M.baseChange F).M).symm
            (letI : Algebra D.R₂ E.R₂ := G.f₂.toAlgebra
             aE ⊗ₜ[D.R₂]
              ((F.pullbackBaseChangeπ₂ M.M).symm
                (letI : Algebra C.R₂ D.R₂ := F.f₂.toAlgebra
                 aD ⊗ₜ[C.R₂]
                  (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
                   c ⊗ₜ[C.R₁] m)))))
      have hF := F.pullbackBaseChangeπ₂_symm_tmul' M.M (D.π₁ t) c m
      with_reducible erw [hF]
      let mD : (M.baseChange F).M :=
        letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
        (1 : D.R₁) ⊗ₜ[C.R₁] m
      let cD : D.R₂ := F.f₂ c * D.π₁ t
      have hG := G.pullbackBaseChangeπ₂_symm_tmul'
        (M.baseChange F).M (E.π₁ s * r) cD mD
      dsimp only [cD, mD] at hG
      with_reducible erw [hG]
      let H := G.comp F
      have hH := H.pullbackBaseChangeπ₂_symm_tmul' M.M
        (E.π₁ (G.f₁ t * s) * r) c m
      dsimp only [H] at hH
      with_reducible erw [hH]
      erw [baseChangeMap_tmul]
      have ha := baseChangeAssoc_tmul F.f₁ G.f₁
        (1 : E.R₁) (1 : D.R₁) m
      with_reducible erw [ha]
      with_reducible
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
          map_one, one_mul]
      congr 1
      change G.f₂ (F.f₂ c) * (E.π₁ (G.f₁ t * s) * r) =
        G.f₂ (F.f₂ c * D.π₁ t) * (E.π₁ s * r)
      rw [map_mul, map_mul, G.map_π₁_apply]
      ring

/-- Iterated base change of a descent datum agrees with base change along the
composite cosimplicial ring homomorphism. -/
noncomputable def DescentDatum.baseChangeCompIso
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (M.baseChange F).baseChange G ≅ M.baseChange (G.comp F) := by
  let e := baseChangeAssoc F.f₁ G.f₁ M.M
  let f : (M.baseChange F).baseChange G ⟶ M.baseChange (G.comp F) :=
    { toLinearMap := e.toLinearMap
      commute_φ := by
        let L := (M.baseChange (G.comp F)).φ.toLinearMap ∘ₗ
          baseChangeMap E.π₁ e.toLinearMap
        let R := baseChangeMap E.π₂ e.toLinearMap ∘ₗ
          ((M.baseChange F).baseChange G).φ.toLinearMap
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
            | tmul s z =>
                induction z using TensorProduct.inductionOn with
                | add z w hz hw =>
                    simp only [TensorProduct.tmul_add, L.map_add, hz, hw]
                    exact (R.map_add _ _).symm
                | tmul t m =>
                    change (G.comp F).baseChangePhi M
                        (baseChangeMap E.π₁ e.toLinearMap _) =
                      baseChangeMap E.π₂ e.toLinearMap
                        (G.baseChangePhi (M.baseChange F) _)
                    erw [baseChangeMap_tmul E.π₁ e.toLinearMap]
                    have he := baseChangeAssoc_tmul F.f₁ G.f₁ s t m
                    with_reducible erw [he]
                    change (G.comp F).baseChangePhi M _ =
                      baseChangeMap E.π₂
                        (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap
                        (G.baseChangePhi (M.baseChange F) _)
                    have hH := (G.comp F).baseChangePhi_tmul M r
                      (G.f₁ t * s) m
                    with_reducible erw [hH]
                    have hG := G.baseChangePhi_tmul (M.baseChange F) r s
                      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
                       t ⊗ₜ[C.R₁] m)
                    with_reducible erw [hG]
                    have hF := F.baseChangePhi_tmul M (1 : D.R₂) t m
                    with_reducible erw [hF]
                    let y : π₂s C M.M := M.φ
                      (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
                       (1 : C.R₂) ⊗ₜ[C.R₁] m)
                    have hcomp := pullbackBaseChangeπ₂_comp F G M r s t y
                    dsimp only at hcomp
                    with_reducible
                      simpa only [y, Algebra.smul_def,
                        RingHom.algebraMap_toAlgebra, mul_one] using hcomp }
  exact DescentDatum.isoOfLinearEquiv f e rfl

/-- The forward underlying map of the composite-base-change comparison is the
standard scalar-extension associativity map. -/
@[simp]
lemma DescentDatum.baseChangeCompIso_hom_toLinearMap
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (M.baseChangeCompIso F G).hom.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap :=
  rfl

/-- The inverse underlying map of the composite-base-change comparison is the
inverse scalar-extension associativity map. -/
@[simp]
lemma DescentDatum.baseChangeCompIso_inv_toLinearMap
    (F : CosimplicialRingHom C D) (G : CosimplicialRingHom D E)
    (M : DescentDatum.{u, u, u, u} C) :
    (M.baseChangeCompIso F G).inv.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).symm.toLinearMap :=
  rfl

end BaseChangeComp

end Novikov.Descent.Abstract
