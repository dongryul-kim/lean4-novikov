module

public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.BaseChange.Pullback -- shake: keep (face comparisons)
public import Novikov.Descent.Abstract.Basic -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.Category -- shake: keep (descent morphisms)
public import Novikov.Descent.Abstract.Constant
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
public import Novikov.LinearAlgebra.BaseChange.Coherence -- shake: keep (commutative squares)
public import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (tensor unit)
public import Novikov.LinearAlgebra.Projective -- shake: keep (rank-one module)
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.CategoryTheory.Iso
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The structure sheaf in abstract descent

The structure sheaf represents fixed sections by evaluation at `1`. It is compatible with
base change and over an augmented ring identifies with constant descent of the free module
of rank one.
-/

@[expose] public section

open TensorProduct CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

/-- The unit/structure-sheaf descent datum over a cosimplicial ring. -/
noncomputable def structureSheaf (C : CosimplicialRing) : DescentDatum C := by
  refine
    { toFiniteProjectiveModule := FiniteProjectiveModule.self C.R₁
      φ := (baseChangeSelfEquiv C.π₁).trans (baseChangeSelfEquiv C.π₂).symm
      cocycle := ?_ }
  have h12 := pullbackMap_baseChangeSelfEquiv C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm
  have h23 := pullbackMap_baseChangeSelfEquiv C.π₁ C.π₂ C.π₂₃
    C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm
  have h13 := pullbackMap_baseChangeSelfEquiv C.π₁ C.π₂ C.π₁₃
    C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm
  dsimp +instances only [FiniteProjectiveModule.self]
  refine LinearEquiv.ext fun x => ?_
  simp only [pullbackMap₁₂, pullbackMap₂₃, pullbackMap₁₃, h12, h23, h13,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

@[simp]
lemma structureSheaf_φ_tmul (C : CosimplicialRing) (r : C.R₂) (a : C.R₁) :
    (structureSheaf C).φ
      (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; r ⊗ₜ[C.R₁] a) =
    (letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra; (C.π₁ a * r) ⊗ₜ[C.R₁] (1 : C.R₁)) := by
  change (baseChangeSelfEquiv C.π₂).symm
      (baseChangeSelfEquiv C.π₁ (letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra; r ⊗ₜ[C.R₁] a)) = _
  rw [baseChangeSelfEquiv_tmul, baseChangeSelfEquiv_symm_apply]

/-- The unit of the structure sheaf is a fixed section. -/
@[simp]
lemma structureSheaf_delta_one (C : CosimplicialRing) :
    (structureSheaf C).delta (1 : C.R₁) = baseChangeUnit C.π₂ (1 : C.R₁) := by
  change (baseChangeSelfEquiv C.π₂).symm
    (baseChangeSelfEquiv C.π₁ (baseChangeUnit C.π₁ (1 : C.R₁))) = _
  rw [baseChangeUnit_apply, baseChangeSelfEquiv_tmul, map_one, one_mul]
  rfl

namespace DescentDatum

universe u u₂ u₃

variable {C : CosimplicialRing.{u, u₂, u₃}} (M : DescentDatum.{u} C)

/-- Evaluation at `1` identifies maps from the structure sheaf with fixed sections. -/
noncomputable def homStructureSheafEquivFixedSections :
    (structureSheaf C ⟶ M) ≃+ M.fixedSections where
  toFun f := ⟨f (1 : C.R₁), f.map_fixed (structureSheaf_delta_one C)⟩
  invFun m := by
    let f := LinearMap.toSpanSingleton C.R₁ M.M m.val
    let d : C.R₁ →ₛₗ[C.π₁] π₂s C C.R₁ := (structureSheaf C).delta
    refine homOfUnit f ?_
    suffices M.delta.comp f = (baseChangeMap C.π₂ f).comp d from LinearMap.congr_fun this
    apply LinearMap.ext_ring
    have hd : d 1 = baseChangeUnit C.π₂ (1 : C.R₁) := structureSheaf_delta_one C
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, baseChangeMap_unit]
    simpa only [f, LinearMap.toSpanSingleton_apply, one_smul] using
      (M.mem_fixedSections _).mp m.property
  left_inv _ := hom_ext _ _ (LinearMap.ext_ring (one_smul C.R₁ _))
  right_inv _ := Subtype.ext (one_smul C.R₁ _)
  map_add' _ _ := rfl

@[simp]
lemma coe_homStructureSheafEquivFixedSections_apply (f : structureSheaf C ⟶ M) :
    (M.homStructureSheafEquivFixedSections f).val = f (1 : C.R₁) := rfl

@[simp]
lemma homStructureSheafEquivFixedSections_symm_apply (m : M.fixedSections) (r : C.R₁) :
    M.homStructureSheafEquivFixedSections.symm m r = r • m.val := rfl

lemma homStructureSheafEquivFixedSections_naturality {N : DescentDatum.{u} C}
    (f : structureSheaf C ⟶ M) (g : M ⟶ N) :
    N.homStructureSheafEquivFixedSections (f ≫ g) =
      g.mapFixedSections (M.homStructureSheafEquivFixedSections f) := rfl

end DescentDatum

namespace CosimplicialRing.Hom

variable {C D : CosimplicialRing} (F : CosimplicialRing.Hom C D)

/-- The structure-sheaf base-change comparison is a morphism of descent data. -/
private lemma structureSheafBaseChangeIso_hom_commute :
    (structureSheaf D).φ.toLinearMap ∘ₗ
        baseChangeMap D.π₁ (baseChangeSelfEquiv F.f₁).toLinearMap =
      baseChangeMap D.π₂ (baseChangeSelfEquiv F.f₁).toLinearMap ∘ₗ
        (F.baseChangeφ (structureSheaf C)).toLinearMap := by
  let := F.f₁.toAlgebra
  let := F.f₂.toAlgebra
  let := D.π₂.toAlgebra
  refine baseChange_ext₂ F.f₁ D.π₁ (M := C.R₁) (N := baseChangeAlong D.π₂ D.R₁) fun a => ?_
  let := D.π₁.toAlgebra
  have hφ := F.baseChangeφ_tmul (structureSheaf C) 1 1 a
  rw [structureSheaf_φ_tmul] at hφ
  dsimp +instances only [structureSheaf, FiniteProjectiveModule.self] at hφ ⊢
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap_tmul,
    LinearEquiv.trans_apply, baseChangeSelfEquiv_tmul, baseChangeSelfEquiv_symm_apply,
    hφ, pullbackBaseChangeπ₂_symm_tmul', Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    map_π₁_apply, map_one, mul_one]

/-- Base change carries the structure sheaf to the structure sheaf. -/
noncomputable def structureSheafBaseChangeIso :
    (structureSheaf C).baseChange F ≅ structureSheaf D :=
  DescentDatum.isoOfLinearEquiv (baseChangeSelfEquiv F.f₁)
    (by exact structureSheafBaseChangeIso_hom_commute F)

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

end CosimplicialRing.Hom

/-- The constant descent datum attached to the rank-one free module is the structure sheaf:
the forward comparison commutes with descent isomorphisms. -/
private lemma DescentDatum.constantSelfIso_hom_commute (E : ExtendedCosimplicialRing) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    (structureSheaf E.toCosimplicialRing).φ.toLinearMap ∘ₗ
        baseChangeMap E.π₁ (AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).toLinearMap =
      baseChangeMap E.π₂ (AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).toLinearMap ∘ₗ
        (DescentDatum.constant E E.R₀).φ.toLinearMap := by
  let := E.π₀.toAlgebra
  let := E.π₂.toAlgebra
  refine baseChange_ext₂ E.π₀ E.π₁ (M := E.R₀) (N := baseChangeAlong E.π₂ E.R₁) fun a => ?_
  let := E.π₁.toAlgebra
  dsimp +instances only [structureSheaf, FiniteProjectiveModule.self, DescentDatum.constant]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeMap_tmul,
    LinearEquiv.trans_apply, baseChangeSelfEquiv_tmul, baseChangeSelfEquiv_symm_apply,
    baseChangeAssocOfEq_tmul, baseChangeAssocOfEq_symm_tmul, AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_one, mul_one]
  let := E.π₂.toAlgebra
  rw [show E.π₁ (E.π₀ a) = E.π₂ (E.π₀ a) from RingHom.congr_fun E.π₁_π₀_eq_π₂_π₀ a]
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one, RingHom.id_apply] using
    (TensorProduct.smul_tmul (R := E.R₁) (E.π₀ a) (1 : E.R₂) (1 : E.R₁))

/-- The constant descent datum associated to `R₀` is the structure sheaf. -/
noncomputable def DescentDatum.constantSelfIso (E : ExtendedCosimplicialRing) :
    DescentDatum.constant E E.R₀ ≅ structureSheaf E.toCosimplicialRing := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact DescentDatum.isoOfLinearEquiv (AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁)
    (by exact DescentDatum.constantSelfIso_hom_commute E)

/-- The forward carrier map of the constant-unit comparison is the canonical
right tensor-unit equivalence. -/
@[simp]
lemma DescentDatum.constantSelfIso_hom_toLinearMap (E : ExtendedCosimplicialRing) :
    (DescentDatum.constantSelfIso E).hom.toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).toLinearMap) :=
  rfl

/-- The inverse carrier map of the constant-unit comparison is the inverse
right tensor-unit equivalence. -/
@[simp]
lemma DescentDatum.constantSelfIso_inv_toLinearMap (E : ExtendedCosimplicialRing) :
    (DescentDatum.constantSelfIso E).inv.toLinearMap =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁).symm.toLinearMap) :=
  rfl

/-- The forward constant-unit comparison on a pure tensor. -/
lemma DescentDatum.constantSelfIso_hom_tmul (E : ExtendedCosimplicialRing)
    (s : E.R₁) (r : E.R₀) :
    (DescentDatum.constantSelfIso E).hom.toLinearMap
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       s ⊗ₜ[E.R₀] r) = E.π₀ r * s := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid E.R₀ E.R₁ E.R₁)
    (s ⊗ₜ[E.R₀] r) = E.π₀ r * s
  rw [TensorProduct.AlgebraTensorModule.rid_tmul]
  rfl

/-- The inverse constant-unit comparison sends an element to its canonical
pure-tensor representative. -/
lemma DescentDatum.constantSelfIso_inv_apply (E : ExtendedCosimplicialRing)
    (s : E.R₁) :
    (DescentDatum.constantSelfIso E).inv.toLinearMap s =
      (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
       s ⊗ₜ[E.R₀] (1 : E.R₀)) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact TensorProduct.AlgebraTensorModule.rid_symm_apply E.R₀ E.R₁ s

end Novikov.Descent.Abstract
