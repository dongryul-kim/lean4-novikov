module

public import Novikov.Descent.Abstract.BaseChange.Pullback
public import Novikov.Descent.Abstract.Basic -- shake: keep (fixed sections)
public import Novikov.Descent.Abstract.Category -- shake: keep (descent morphisms)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
public import Novikov.LinearAlgebra.Projective.BaseChange -- shake: keep (bundled base change)
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Novikov.LinearAlgebra.BaseChange.Flat
import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (pasting squares)

/-!
# The scalar extension functor on descent data and its composition isomorphism
-/

@[expose] public section

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra TensorProduct

/-- Base change preserves invariant elements. -/
lemma DescentDatum.delta_baseChange_unit {C D : CosimplicialRing}
    (F : CosimplicialRing.Hom C D) (M : DescentDatum C) {m : M.M}
    (h : M.delta m = baseChangeUnit C.π₂ m) :
    (M.baseChange F).delta (baseChangeUnit F.f₁ m) =
      baseChangeUnit D.π₂ (baseChangeUnit F.f₁ m) := by
  refine (F.baseChangeφ_tmul M 1 1 m).trans ?_
  let := D.π₁.toAlgebra
  rw [one_smul]
  exact (congrArg (fun x => (F.pullbackBaseChangeπ₂ M.M).symm (baseChangeUnit F.f₂ x)) h).trans
    (F.pullbackBaseChangeπ₂_symm_tmul M.M 1 m)

/-- Send a fixed section to its scalar extension along a cosimplicial ring map. -/
noncomputable def DescentDatum.baseChangeFixedSections {C D : CosimplicialRing}
    (F : C.Hom D) (M : DescentDatum C) : M.fixedSections →+ (M.baseChange F).fixedSections where
  toFun x := ⟨baseChangeUnit F.f₁ x.val, M.delta_baseChange_unit F x.property⟩
  map_zero' := Subtype.ext (map_zero (baseChangeUnit F.f₁))
  map_add' x y := Subtype.ext (map_add (baseChangeUnit F.f₁) x.val y.val)

@[simp]
lemma DescentDatum.coe_baseChangeFixedSections {C D : CosimplicialRing}
    (F : C.Hom D) (M : DescentDatum C) (x : M.fixedSections) :
    (M.baseChangeFixedSections F x).val = baseChangeUnit F.f₁ x.val := rfl

/-- The underlying finite projective module is the usual scalar extension.
This is not a simp lemma: rewriting the bundle would also rewrite implicit carrier types. -/
lemma DescentDatum.baseChange_toFiniteProjectiveModule
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D) (M : DescentDatum C) :
    (M.baseChange F).toFiniteProjectiveModule = M.toFiniteProjectiveModule.baseChange F.f₁ := rfl

/-- The carrier of descent base change is the standard tensor product. -/
lemma DescentDatum.baseChange_M
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    (M : DescentDatum C) :
    (M.baseChange F).M = baseChangeAlong F.f₁ M.M := rfl

/-- The descent isomorphism of a base-changed datum is the canonical
pullback/base-change comparison. -/
@[simp]
lemma DescentDatum.baseChange_φ
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    (M : DescentDatum C) :
    (M.baseChange F).φ = F.baseChangeφ M :=
  rfl

/-- Base change of a morphism of descent data along a homomorphism of cosimplicial rings. -/
noncomputable def DescentDatum.Hom.baseChange
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    {M N : DescentDatum C} (f : M ⟶ N) :
    M.baseChange F ⟶ N.baseChange F where
  toLinearMap := baseChangeMap F.f₁ f.toLinearMap
  commute_φ := F.baseChangeφ_naturality f

/-- The underlying linear map of descent base change is standard scalar
extension of the original descent morphism. -/
@[simp]
lemma DescentDatum.Hom.baseChange_toLinearMap
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    {M N : DescentDatum C} (f : M ⟶ N) :
    (f.baseChange F).toLinearMap =
      Novikov.LinearAlgebra.baseChangeMap F.f₁ f.toLinearMap :=
  rfl

/-- Descent base change of a morphism on a pure tensor. -/
@[simp]
lemma DescentDatum.Hom.baseChange_tmul
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    {M N : DescentDatum C} (f : M ⟶ N) (d : D.R₁) (m : M.M) :
    f.baseChange F
        (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
         d ⊗ₜ[C.R₁] m) =
      (letI : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
       d ⊗ₜ[C.R₁] f m) :=
  Novikov.LinearAlgebra.baseChangeMap_tmul F.f₁ f.toLinearMap d m

/-- Extending fixed sections commutes with applying a descent morphism. -/
lemma DescentDatum.Hom.mapFixedSections_baseChangeFixedSections {C D : CosimplicialRing}
    (F : C.Hom D) {M N : DescentDatum C} (f : M ⟶ N) (x : M.fixedSections) :
    (f.baseChange F).mapFixedSections (M.baseChangeFixedSections F x) =
      N.baseChangeFixedSections F (f.mapFixedSections x) :=
  Subtype.ext (baseChangeMap_unit F.f₁ f.toLinearMap x.val)

/-- Descent base change preserves the zero morphism. -/
lemma DescentDatum.Hom.baseChange_zero
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    (M N : DescentDatum C) :
    (0 : M ⟶ N).baseChange F = 0 := by
  apply DescentDatum.hom_ext
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact LinearMap.baseChange_zero

/-- Descent base change preserves addition of morphisms. -/
lemma DescentDatum.Hom.baseChange_add
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    {M N : DescentDatum C} (f g : M ⟶ N) :
    (f + g).baseChange F = f.baseChange F + g.baseChange F := by
  apply DescentDatum.hom_ext
  let : Algebra C.R₁ D.R₁ := F.f₁.toAlgebra
  exact LinearMap.baseChange_add f.toLinearMap g.toLinearMap

open CategoryTheory in
/-- Base change of descent data along a homomorphism of cosimplicial rings, as a
functor `DescentDatum C ⥤ DescentDatum D`. -/
noncomputable def baseChangeFunctor {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D) :
    DescentDatum C ⥤ DescentDatum D where
  obj M := M.baseChange F
  map f := DescentDatum.Hom.baseChange F f
  map_id M := DescentDatum.hom_ext _ _ (baseChangeMap_id F.f₁ (M := M.M))
  map_comp f g := DescentDatum.hom_ext _ _ (baseChangeMap_comp F.f₁ f.toLinearMap g.toLinearMap)

@[simp]
lemma baseChangeFunctor_obj {C D : CosimplicialRing}
    (F : CosimplicialRing.Hom C D) (M : DescentDatum C) :
    (baseChangeFunctor F).obj M = M.baseChange F :=
  rfl

@[simp]
lemma baseChangeFunctor_map {C D : CosimplicialRing}
    (F : CosimplicialRing.Hom C D) {M N : DescentDatum C} (f : M ⟶ N) :
    (baseChangeFunctor F).map f = f.baseChange F :=
  rfl

/-- Base change is additive on descent morphisms. -/
noncomputable instance baseChangeFunctorAdditive
    {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D) :
    (baseChangeFunctor F).Additive where
  map_add := fun {_ _ f g} => DescentDatum.Hom.baseChange_add F f g

/-- Injectivity on the first ring suffices for faithfulness: the target module is flat. -/
lemma baseChangeFunctor_faithful {C D : CosimplicialRing} (F : C.Hom D)
    (hi : Function.Injective F.f₁) : (baseChangeFunctor F).Faithful where
  map_injective {_ _} _ _ he := by
    let := F.f₁.toAlgebra
    apply DescentDatum.hom_ext
    exact linearMap_eq_of_baseChange_eq_of_injective (S := D.R₁) hi
      (congrArg DescentDatum.Hom.toLinearMap he)

/-! ### Composition of base change -/

section BaseChangeComp

open CategoryTheory

variable {C D E : CosimplicialRing}

/-- On generators the base-changed descent map is obtained from `delta`. -/
lemma CosimplicialRing.Hom.baseChangeφ_unit (F : CosimplicialRing.Hom C D)
    (M : DescentDatum C) (m : M.M) :
    F.baseChangeφ M (baseChangeUnit D.π₁ (baseChangeUnit F.f₁ m)) =
      (F.pullbackBaseChangeπ₂ M.M).symm (baseChangeUnit F.f₂ (M.delta m)) := by
  let := D.π₁.toAlgebra
  rw [baseChangeUnit_apply, baseChangeUnit_apply, F.baseChangeφ_tmul, one_smul]
  rfl

/-- The second-face comparison respects a composite of base changes. -/
lemma CosimplicialRing.Hom.pullbackBaseChangeπ₂_comp
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E) (M : DescentDatum C) :
    baseChangeMap E.π₂ (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap ∘ₗ
        (G.pullbackBaseChangeπ₂ (baseChangeAlong F.f₁ M.M)).symm.toLinearMap ∘ₗ
          baseChangeMap G.f₂ (F.pullbackBaseChangeπ₂ M.M).symm.toLinearMap =
      ((G.comp F).pullbackBaseChangeπ₂ M.M).symm.toLinearMap ∘ₗ
        (baseChangeAssoc F.f₂ G.f₂ (π₂s C M.M)).toLinearMap := by
  unfold CosimplicialRing.Hom.pullbackBaseChangeπ₂
  rw [baseChangeSquare_symm, baseChangeSquare_symm, baseChangeSquare_symm]
  exact baseChangeSquare_comp C.π₂ F.f₁ F.f₂ D.π₂ G.f₁ G.f₂ E.π₂
    F.comm_π₂ G.comm_π₂ (G.comp F).comm_π₂ M.M

private lemma pullbackBaseChangeπ₂_comp_unit (F : CosimplicialRing.Hom C D)
    (G : CosimplicialRing.Hom D E) (M : DescentDatum C) (y : π₂s C M.M) :
    baseChangeMap E.π₂ (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap
        ((G.pullbackBaseChangeπ₂ (baseChangeAlong F.f₁ M.M)).symm
          (baseChangeUnit G.f₂ ((F.pullbackBaseChangeπ₂ M.M).symm (baseChangeUnit F.f₂ y)))) =
      ((G.comp F).pullbackBaseChangeπ₂ M.M).symm (baseChangeUnit (G.f₂.comp F.f₂) y) := by
  have h := LinearMap.congr_fun (F.pullbackBaseChangeπ₂_comp G M)
    (baseChangeUnit G.f₂ (baseChangeUnit F.f₂ y))
  rw [← baseChangeAssoc_unit]
  have hu := baseChangeMap_unit G.f₂ (F.pullbackBaseChangeπ₂ M.M).symm.toLinearMap
    (baseChangeUnit F.f₂ y)
  rw [LinearEquiv.coe_toLinearMap] at hu
  rw [← hu]
  exact h

/-- Reassociation preserves the descent generator of an iterated base change. -/
lemma DescentDatum.baseChangeAssoc_delta (F : CosimplicialRing.Hom C D)
    (G : CosimplicialRing.Hom D E) (M : DescentDatum C) (m : M.M) :
    (M.baseChange (G.comp F)).delta
        (baseChangeAssoc F.f₁ G.f₁ M.M (baseChangeUnit G.f₁ (baseChangeUnit F.f₁ m))) =
      baseChangeMap E.π₂ (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap
        (((M.baseChange F).baseChange G).delta (baseChangeUnit G.f₁ (baseChangeUnit F.f₁ m))) := by
  rw [baseChangeAssoc_unit]
  exact ((G.comp F).baseChangeφ_unit M m).trans
    ((pullbackBaseChangeπ₂_comp_unit F G M (M.delta m)).symm.trans
      (congrArg (baseChangeMap E.π₂ (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap)
        ((congrArg (fun z => (G.pullbackBaseChangeπ₂ (M.baseChange F).M).symm
          (baseChangeUnit G.f₂ z)) (F.baseChangeφ_unit M m).symm).trans
          (G.baseChangeφ_unit (M.baseChange F) (baseChangeUnit F.f₁ m)).symm)))

universe v₁ v₂ v₃ t

variable {D : CosimplicialRing.{v₁, v₂, v₃}}

/-- Iterated base change of a descent datum agrees with base change along the
composite cosimplicial ring homomorphism. -/
noncomputable def DescentDatum.baseChangeCompIso
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (M : DescentDatum.{max v₁ t} C) :
    (M.baseChange F).baseChange G ≅ M.baseChange (G.comp F) := by
  refine isoOfLinearEquiv (baseChangeAssoc F.f₁ G.f₁ M.M) ?_
  refine baseChange_ext₃ F.f₁ G.f₁ E.π₁ (M := M.M) fun m => ?_
  exact (congrArg (M.baseChange (G.comp F)).φ
    (baseChangeMap_unit E.π₁ (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap
      (baseChangeUnit G.f₁ (baseChangeUnit F.f₁ m)))).trans (baseChangeAssoc_delta F G M m)

/-- The forward underlying map of the composite-base-change comparison is the
standard scalar-extension associativity map. -/
@[simp]
lemma DescentDatum.baseChangeCompIso_hom_toLinearMap
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (M : DescentDatum.{max v₁ t} C) :
    (M.baseChangeCompIso F G).hom.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).toLinearMap :=
  rfl

/-- The inverse underlying map of the composite-base-change comparison is the
inverse scalar-extension associativity map. -/
@[simp]
lemma DescentDatum.baseChangeCompIso_inv_toLinearMap
    (F : CosimplicialRing.Hom C D) (G : CosimplicialRing.Hom D E)
    (M : DescentDatum.{max v₁ t} C) :
    (M.baseChangeCompIso F G).inv.toLinearMap =
      (baseChangeAssoc F.f₁ G.f₁ M.M).symm.toLinearMap :=
  rfl

end BaseChangeComp

end Novikov.Descent.Abstract
