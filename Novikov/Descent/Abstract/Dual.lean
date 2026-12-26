module

public import Novikov.Descent.Abstract.Category -- shake: keep (descent morphisms)
public import Novikov.Descent.Abstract.Constant -- shake: keep (constant comparison)
public import Novikov.Descent.Abstract.InternalHom -- shake: keep (dual maps)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.Descent.Abstract.StructureSheaf
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (scalar extension)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (conjugation)
public import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (tensor unit)
public import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (dual coefficient modules)
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Novikov.LinearAlgebra.BaseChange.HomConj -- shake: keep (conjugation)
import Mathlib.Tactic.Simps.Basic

/-!
# Contravariant duality of descent data

The dual is the internal Hom into the structure sheaf. For the evaluation isomorphism
see `doubleDualNatIso`; scalar extension is treated in `BaseChange.Dual`.
-/

@[expose] public section

open TensorProduct CategoryTheory Novikov.LinearAlgebra

namespace Novikov.Descent.Abstract

namespace DescentDatum

/-- The dual descent datum, defined as the internal Hom into the structure sheaf. -/
noncomputable def dual {C : CosimplicialRing} (M : DescentDatum C) : DescentDatum C :=
  DescentDatum.internalHom M (structureSheaf C)

@[simp]
lemma dual_M {C : CosimplicialRing} (M : DescentDatum C) :
    M.dual.M = (M.M →ₗ[C.R₁] C.R₁) := rfl

/-- Applying the Hom/base-change equivalence to the descent isomorphism on the
dual datum unwraps it as conjugation by the descent isomorphism of `M` and the
structure sheaf.  This is a lightweight rewrite lemma for later duality
compatibility proofs. -/
lemma dual_φ_homBaseChangeEquiv {C : CosimplicialRing} (M : DescentDatum C)
    (x : π₁s C M.dual.M) :
    (let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
        Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      H2 (M.dual.φ x)) =
    (let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
        Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
          (N := (structureSheaf C).M) C.R₂;
      (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)) := by
  let H1 := letI : Algebra C.R₁ C.R₂ := C.π₁.toAlgebra
    Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  let H2 := letI : Algebra C.R₁ C.R₂ := C.π₂.toAlgebra
    Novikov.LinearAlgebra.homBaseChangeEquiv (R := C.R₁) (M := M.M)
      (N := (structureSheaf C).M) C.R₂
  change H2 (M.dual.φ x) = (M.φ.arrowCongr (structureSheaf C).φ) (H1 x)
  dsimp [DescentDatum.dual, DescentDatum.internalHom]
  change H2 ((H1.trans ((M.φ.arrowCongr (structureSheaf C).φ).trans H2.symm)) x) = _
  exact H2.apply_symm_apply _

end DescentDatum

namespace DescentDatum.Hom

variable {C : CosimplicialRing} {M N : DescentDatum C}

/-- Dual of a morphism of descent data, obtained by precomposition. -/
noncomputable def dual (f : M ⟶ N) : N.dual ⟶ M.dual :=
  internalHomPrecomp N M (structureSheaf C) f

@[simp]
lemma dual_toLinearMap_apply {C : CosimplicialRing} {M N : DescentDatum C}
    (f : M ⟶ N) (g : N.M →ₗ[C.R₁] C.R₁) :
    DFunLike.coe (F := (N.M →ₗ[C.R₁] C.R₁) →ₗ[C.R₁] M.M →ₗ[C.R₁] C.R₁)
      f.dual.toLinearMap g = g.comp f.toLinearMap := rfl

@[simp]
lemma dual_id (M : DescentDatum C) : Hom.dual (𝟙 M) = 𝟙 M.dual :=
  Hom.ext fun _ => LinearMap.ext fun _ => rfl

@[simp]
lemma dual_comp {P : DescentDatum C} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).dual = g.dual ≫ f.dual := rfl

@[simp]
lemma dual_zero (M N : DescentDatum C) : Hom.dual (0 : M ⟶ N) = 0 :=
  hom_ext _ _ (map_zero (Module.Dual.transpose (R := C.R₁) (M := M.M) (M' := N.M)))

@[simp]
lemma dual_add (f g : M ⟶ N) : (f + g).dual = f.dual + g.dual :=
  hom_ext _ _ (map_add Module.Dual.transpose f.toLinearMap g.toLinearMap)

@[simp]
lemma dual_neg (f : M ⟶ N) : (-f).dual = -f.dual :=
  hom_ext _ _ (map_neg Module.Dual.transpose f.toLinearMap)

@[simp]
lemma dual_sub (f g : M ⟶ N) : (f - g).dual = f.dual - g.dual :=
  hom_ext _ _ (map_sub Module.Dual.transpose f.toLinearMap g.toLinearMap)

end DescentDatum.Hom

namespace DescentDatum

universe u₁ u₂ u₃ v

/-- Contravariant duality of descent data. -/
@[simps obj map]
noncomputable def dualFunctor (C : CosimplicialRing.{u₁, u₂, u₃}) :
    (DescentDatum.{v} C)ᵒᵖ ⥤ DescentDatum.{max u₁ v} C where
  obj X := X.unop.dual
  map f := Hom.dual f.unop
  map_id X := Hom.dual_id X.unop
  map_comp f g := Hom.dual_comp g.unop f.unop

instance dualFunctorAdditive (C : CosimplicialRing) : (dualFunctor C).Additive where
  map_add {_ _} f g := Hom.dual_add f.unop g.unop

/-- An isomorphism induces an isomorphism on duals in the opposite direction. -/
@[simps! hom inv]
noncomputable def dualIso {C : CosimplicialRing} {M N : DescentDatum C} (i : M ≅ N) :
    N.dual ≅ M.dual :=
  (dualFunctor C).mapIso i.op

section DoubleDual

variable {C : CosimplicialRing.{u₁, u₂, u₃}} (M : DescentDatum.{max u₁ v} C)

/-- The canonical double-dual evaluation map as a morphism of descent data. -/
noncomputable def doubleDualHom : M ⟶ M.dual.dual where
  toLinearMap := (Module.evalEquiv C.R₁ M.M).toLinearMap
  commute_φ := by
    let H := letI := C.π₂.toAlgebra
      homBaseChangeEquiv (R := C.R₁) (M := M.dual.M) (N := (structureSheaf C).M) C.R₂
    refine LinearMap.ext fun x => H.injective (LinearMap.ext fun y => ?_)
    obtain ⟨z, rfl⟩ := M.dual.φ.surjective y
    have h (π : C.R₁ →+* C.R₂) (m : baseChangeAlong π M.M) (f : baseChangeAlong π M.dual.M) :
        letI := π.toAlgebra
        homBaseChangeEquiv (R := C.R₁) (M := M.dual.M) (N := (structureSheaf C).M) C.R₂
          (baseChangeMap π (Module.evalEquiv C.R₁ M.M).toLinearMap m) f =
        homBaseChangeEquiv (R := C.R₁) (M := M.M) (N := (structureSheaf C).M) C.R₂ f m := by
      let := π.toAlgebra
      exact homBaseChangeEquiv_baseChange_eval_apply (M := M.M) C.R₂ m f
    simp only [H, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dual_φ_homBaseChangeEquiv,
      LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
    refine (congrArg (structureSheaf C).φ (h C.π₁ x z)).trans ?_
    refine Eq.trans ?_ (h C.π₂ (M.φ x) (M.dual.φ z)).symm
    simp only [dual_φ_homBaseChangeEquiv, LinearEquiv.arrowCongr_apply,
      LinearEquiv.symm_apply_apply]

@[simp]
lemma doubleDualHom_toLinearMap :
    M.doubleDualHom.toLinearMap = (Module.evalEquiv C.R₁ M.M).toLinearMap := rfl

/-- Finite projective descent data are reflexive. -/
noncomputable def doubleDualIso : M ≅ M.dual.dual :=
  isoOfLinearEquiv (Module.evalEquiv C.R₁ M.M) M.doubleDualHom.commute_φ

@[simp]
lemma doubleDualIso_hom : M.doubleDualIso.hom = M.doubleDualHom := rfl

@[simp]
lemma doubleDualIso_inv_toLinearMap :
    M.doubleDualIso.inv.toLinearMap = (Module.evalEquiv C.R₁ M.M).symm.toLinearMap := rfl

@[simp]
lemma dual_doubleDualIso_inv : M.doubleDualIso.inv.dual = M.dual.doubleDualHom :=
  hom_ext _ _ (Module.symm_dualMap_evalEquiv C.R₁ M.M)

@[simp]
lemma dual_doubleDualHom : M.doubleDualHom.dual = M.dual.doubleDualIso.inv :=
  ((dualIso M.doubleDualIso).hom_eq_inv M.dual.doubleDualIso).mpr
    (dual_doubleDualIso_inv M).symm

variable (C)

/-- Double duality is the composite of the two duality functors. -/
noncomputable def doubleDualFunctor :
    DescentDatum.{max u₁ v} C ⥤ DescentDatum.{max u₁ v} C :=
  (dualFunctor C).rightOp ⋙ dualFunctor C

/-- Evaluation identifies the identity and double-dual functors. -/
@[simps! hom_app inv_app]
noncomputable def doubleDualNatIso :
    𝟭 (DescentDatum.{max u₁ v} C) ≅ doubleDualFunctor C :=
  NatIso.ofComponents doubleDualIso (fun _ => Hom.ext fun _ => LinearMap.ext fun _ => rfl)

/-- Duality is a contravariant equivalence with inverse given by duality again. -/
noncomputable def dualEquivalence :
    (DescentDatum.{max u₁ v} C)ᵒᵖ ≌ DescentDatum.{max u₁ v} C where
  functor := dualFunctor C
  inverse := (dualFunctor C).rightOp
  unitIso := NatIso.op (doubleDualNatIso C).symm
  counitIso := (doubleDualNatIso C).symm
  functor_unitIso_comp X :=
    (doubleDualIso X.unop.dual).comp_inv_eq_id.mpr (dual_doubleDualIso_inv X.unop)

instance : (dualFunctor.{u₁, u₂, u₃, max u₁ v} C).IsEquivalence :=
  (dualEquivalence C).isEquivalence_functor

end DoubleDual

end DescentDatum

universe u₀ u₁ u₂ u₃ v

/-- The dual of a constant descent datum is the constant descent datum of the
ordinary dual module. -/
noncomputable def DescentDatum.constantDualIso
    (E : ExtendedCosimplicialRing.{u₀, u₃, u₂, max u₀ u₁})
    (M : Type v) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    DescentDatum.constant E (M →ₗ[E.R₀] E.R₀) ≅ (DescentDatum.constant E M).dual :=
  Iso.trans (DescentDatum.constantInternalHomIso E M E.R₀)
    (DescentDatum.internalHomCongr (Iso.refl _) (DescentDatum.constantSelfIso E))

/-- The forward underlying map of the constant-dual comparison is
postcomposition by the unit comparison after the Hom/base-change equivalence. -/
@[simp]
lemma DescentDatum.constantDualIso_hom_toLinearMap (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    (DescentDatum.constantDualIso E M).hom.toLinearMap =
      (letI := E.π₀.toAlgebra
       (dualBaseChangeEquiv (R := E.R₀) (M := M) E.R₁).toLinearMap) := rfl

/-- Pairing formula: the constant-dual comparison on a pure tensor pairs by
the base-changed coefficient-level functional. -/
lemma DescentDatum.constantDualIso_hom_apply (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (s t : E.R₁) (f : M →ₗ[E.R₀] E.R₀) (m : M) :
    (let h : (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; E.R₁ ⊗[E.R₀] M) →ₗ[E.R₁] E.R₁ :=
       (DescentDatum.constantDualIso E M).hom.toLinearMap
         (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; s ⊗ₜ[E.R₀] f)
     h (letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra; t ⊗ₜ[E.R₀] m)) =
    E.π₀ (f m) * (s * t) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  exact dualBaseChangeEquiv_tmul_apply E.R₁ s t f m

/-- The inverse underlying map of the constant-dual comparison is the
precomposition by the inverse unit comparison after the inverse Hom/base-change
equivalence. -/
@[simp]
lemma DescentDatum.constantDualIso_inv_toLinearMap (E : ExtendedCosimplicialRing)
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    (DescentDatum.constantDualIso E M).inv.toLinearMap =
      (letI := E.π₀.toAlgebra
       (dualBaseChangeEquiv (R := E.R₀) (M := M) E.R₁).symm.toLinearMap) := rfl

namespace DescentDatum

/-- The constant-dual comparison intertwines dual maps of coefficient modules. -/
@[simps! hom_app inv_app]
noncomputable def constantDualNatIso
    (E : ExtendedCosimplicialRing.{u₀, u₃, u₂, max u₀ u₁}) :
    FiniteProjectiveModule.dualFunctor.{u₀, v} E.R₀ ⋙ constantFunctor E ≅
      (constantFunctor E).op ⋙ dualFunctor E.toCosimplicialRing :=
  NatIso.ofComponents (fun X => constantDualIso E X.unop.M) (by
    intro X Y f
    let := E.π₀.toAlgebra
    apply hom_ext
    exact LinearMap.ext (dualBaseChangeEquiv_dualMap (M := Y.unop.M) (N := X.unop.M)
      E.R₁ f.unop))

variable {E : ExtendedCosimplicialRing.{u₀, u₃, u₂, max u₀ u₁}}
  {M : DescentDatum.{max u₀ u₁ v} E.toCosimplicialRing}

/-- Duals of constant descent data are constant. -/
lemma IsConstant.dual (hM : IsConstant.{u₀, max u₀ u₁, u₂, u₃, v} E M) :
    IsConstant.{u₀, max u₀ u₁, u₂, u₃, max u₀ v} E M.dual := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  exact ⟨FiniteProjectiveModule.dual E.R₀ P, ⟨constantDualIso E P.M ≪≫ (dualIso e).symm⟩⟩

lemma isConstant_dual_iff :
    IsConstant.{u₀, max u₀ u₁, u₂, u₃, max u₀ v} E M.dual ↔
      IsConstant.{u₀, max u₀ u₁, u₂, u₃, max u₀ v} E M :=
  ⟨fun h => h.dual.of_iso M.doubleDualIso.symm, IsConstant.dual⟩

end DescentDatum

end Novikov.Descent.Abstract
