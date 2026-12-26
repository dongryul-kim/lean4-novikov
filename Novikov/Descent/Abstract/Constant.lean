module

public import Novikov.Descent.Abstract.Basic -- shake: keep (fixed sections)
public import Novikov.Descent.Abstract.Category -- shake: keep (morphisms and isomorphisms)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (face maps)
public import Novikov.Descent.Abstract.InternalHom
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (face extension)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)
public import Novikov.LinearAlgebra.BaseChange.Pullback -- shake: keep (pullback on generators)
public import Novikov.LinearAlgebra.Projective -- shake: keep (coefficient modules)
public import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (coefficient Hom)
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Simps.Basic

/-!
# Constant descent data

An *extended cosimplicial ring* is a cosimplicial ring together with an extra ring
`R₀` and a map `π₀ : R₀ → R₁` such that `π₁ ∘ π₀ = π₂ ∘ π₀`.

Given an extended cosimplicial ring and a finite projective `R₀`-module `M`,
tensoring up along `π₀` yields a descent datum (a "constant" descent datum).
-/

@[expose] public section

open TensorProduct CategoryTheory
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra

variable (E : ExtendedCosimplicialRing)

/-- The fixed sections form a module over the augmentation ring because the two faces
agree on its image. We restrict scalars along `π₀` only for this construction. -/
noncomputable def DescentDatum.fixedSectionsSubmodule (M : DescentDatum E.toCosimplicialRing) :
    letI := Module.compHom M.M E.π₀
    Submodule E.R₀ M.M :=
  letI := Module.compHom M.M E.π₀
  { M.fixedSections.toAddSubmonoid with
    smul_mem' := by
      intro r x hx
      change M.delta (E.π₀ r • x) = baseChangeUnit E.π₂ (E.π₀ r • x)
      change M.delta x = baseChangeUnit E.π₂ x at hx
      rw [map_smulₛₗ, map_smulₛₗ, hx]
      exact congrArg (· • baseChangeUnit E.π₂ x) (RingHom.congr_fun E.π₁_π₀_eq_π₂_π₀ r) }

@[simp]
lemma DescentDatum.fixedSectionsSubmodule_toAddSubgroup
    (M : DescentDatum E.toCosimplicialRing) :
    (M.fixedSectionsSubmodule E).toAddSubgroup = M.fixedSections := rfl

@[simp]
lemma DescentDatum.mem_fixedSectionsSubmodule (M : DescentDatum E.toCosimplicialRing) (m : M.M) :
    m ∈ M.fixedSectionsSubmodule E ↔ M.delta m = baseChangeUnit E.π₂ m := Iff.rfl

namespace DescentDatum

section FixedSections

universe v

/-- A morphism acts linearly on fixed sections over the augmentation ring. -/
noncomputable def Hom.mapFixedSectionsLinear {M N : DescentDatum E.toCosimplicialRing}
    (f : M ⟶ N) : M.fixedSectionsSubmodule E →ₗ[E.R₀] N.fixedSectionsSubmodule E :=
  { f.mapFixedSections with
    map_smul' := fun r x => Subtype.ext (map_smul f (E.π₀ r) x.val) }

@[simp]
lemma Hom.coe_mapFixedSectionsLinear {M N : DescentDatum E.toCosimplicialRing}
    (f : M ⟶ N) (x : M.fixedSectionsSubmodule E) :
    (f.mapFixedSectionsLinear E x).val = f x.val := rfl

/-- Fixed sections over an augmented ring are modules, not necessarily finite projective. -/
@[simps obj map]
noncomputable def fixedSectionsModuleFunctor :
    DescentDatum.{v} E.toCosimplicialRing ⥤ ModuleCat.{v} E.R₀ where
  obj M := ModuleCat.of E.R₀ (M.fixedSectionsSubmodule E)
  map f := ModuleCat.ofHom (f.mapFixedSectionsLinear E)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (fixedSectionsModuleFunctor E).Additive where
  map_add := rfl

end FixedSections

private lemma constant_cocycle
    (M : Type*) [AddCommGroup M] [Module E.R₀ M] :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    let φ' :
        π₁s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) ≃ₗ[E.R₂]
          π₂s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) :=
      (baseChangeAssocOfEq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
        (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm
    (pullbackMap₁₂ E.toCosimplicialRing _ φ').trans (pullbackMap₂₃ E.toCosimplicialRing _ φ') =
      pullbackMap₁₃ E.toCosimplicialRing _ φ' := by
  let := E.π₀.toAlgebra
  let := (E.π₁.comp E.π₀).toAlgebra
  intro φ
  have hφ (m : M) : φ (baseChangeUnit E.π₁ (baseChangeUnit E.π₀ m)) =
      baseChangeUnit E.π₂ (baseChangeUnit E.π₀ m) := by
    let := E.π₁.toAlgebra
    simp only [φ, LinearEquiv.trans_apply, baseChangeUnit_apply, baseChangeAssocOfEq_tmul,
      one_smul, baseChangeAssocOfEq_symm_tmul]
  have h (g : E.R₂ →+* E.R₃) {ρ τ : E.R₁ →+* E.R₃} (h₁ : g.comp E.π₁ = ρ)
      (h₂ : g.comp E.π₂ = τ) (m : M) :
      pullbackMap E.π₁ E.π₂ g h₁ h₂ _ _ φ (baseChangeUnit ρ (baseChangeUnit E.π₀ m)) =
        baseChangeUnit τ (baseChangeUnit E.π₀ m) := by
    rw [← baseChangeAlongHom_unit E.π₁ g h₁, pullbackMap_baseChangeAlongHom, hφ,
      baseChangeAlongHom_unit]
  apply LinearEquiv.toLinearMap_injective
  refine baseChange_ext₂ E.π₀ E.ρ₁ (M := M) fun m => ?_
  change pullbackMap₂₃ _ _ φ (pullbackMap₁₂ _ _ φ (baseChangeUnit E.ρ₁ (baseChangeUnit E.π₀ m))) =
    pullbackMap₁₃ _ _ φ (baseChangeUnit E.ρ₁ (baseChangeUnit E.π₀ m))
  simp only [pullbackMap₂₃, pullbackMap₁₂, pullbackMap₁₃, h]

/-- The constant descent datum associated to a finite projective `R₀`-module `M`.

The underlying `R₁`-module is `R₁ ⊗[R₀] M`, and the cocycle isomorphism `φ` is
obtained by composing the associativity equivalences with the identification
`π₁ ∘ π₀ = π₂ ∘ π₀`. -/
noncomputable def constant (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] :
    DescentDatum E.toCosimplicialRing := by
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  let φ' :
      π₁s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) ≃ₗ[E.R₂]
        π₂s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M) :=
    (baseChangeAssocOfEq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
      (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm
  exact
    { M := E.R₁ ⊗[E.R₀] M
      φ := φ'
      cocycle := by exact constant_cocycle E M }

@[simp]
lemma constant_φ_tmul (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (r : E.R₂) (s : E.R₁) (m : M) :
    letI := E.π₀.toAlgebra
    (constant E M).φ (r ⊗ₜ[E.R₁,E.π₁] (s ⊗ₜ[E.R₀] m)) =
      (E.π₁ s * r) ⊗ₜ[E.R₁,E.π₂] ((1 : E.R₁) ⊗ₜ[E.R₀] m) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  change ((baseChangeAssocOfEq E.π₀ E.π₁ (rfl : E.π₁.comp E.π₀ = _) M).trans
      (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm)
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
       r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) = _
  rw [LinearEquiv.trans_apply]
  rw [baseChangeAssocOfEq_tmul]
  change (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm
      ((E.π₁ s * r) ⊗ₜ[E.R₀] m) = _
  rw [baseChangeAssocOfEq_symm_tmul]

/-- The generator map of a constant datum moves the coefficient along the first face. -/
@[simp]
lemma constant_delta_tmul (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] (s : E.R₁) (m : M) :
    letI := E.π₀.toAlgebra
    (constant E M).delta (s ⊗ₜ[E.R₀] m) =
      E.π₁ s ⊗ₜ[E.R₁,E.π₂] ((1 : E.R₁) ⊗ₜ[E.R₀] m) := by
  let := E.π₀.toAlgebra
  exact (constant_φ_tmul E M 1 s m).trans (by rw [mul_one])

/-- A generator of a constant datum is invariant. -/
lemma constant_delta_unit (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M] (m : M) :
    (constant E M).delta (baseChangeUnit E.π₀ m) =
      baseChangeUnit E.π₂ (baseChangeUnit E.π₀ m) :=
  (constant_delta_tmul E M 1 m).trans (by rw [map_one]; rfl)

/-- Associating the target of the constant descent isomorphism recovers the
association of its source.  This is the arbitrary-source form of the defining
formula for the constant descent isomorphism. -/
lemma constant_baseChange_assoc_φ_apply
    (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (x : letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra;
      π₁s E.toCosimplicialRing (E.R₁ ⊗[E.R₀] M)) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M)
      ((constant E M).φ x) =
    (baseChangeAssocOfEq E.π₀ E.π₁ rfl M) x := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  change (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M)
      (((baseChangeAssocOfEq E.π₀ E.π₁ rfl M).trans
        (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm M).symm) x) =
    (baseChangeAssocOfEq E.π₀ E.π₁ rfl M) x
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

@[simp]
lemma constant_φ_symm_tmul (M : Type*) [AddCommGroup M] [Module E.R₀ M]
    [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    (r : E.R₂) (s : E.R₁) (m : M) :
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
    (constant E M).φ.symm
      (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
       r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) =
    (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
     (E.π₂ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)) := by
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  let : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  apply (constant E M).φ.injective
  rw [LinearEquiv.apply_symm_apply]
  change (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra;
      r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m)) =
    (constant E M).φ
      (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
       (E.π₂ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m))
  rw [constant_φ_tmul E M (E.π₂ s * r) (1 : E.R₁) m]
  rw [map_one, one_mul]
  let : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  change r ⊗ₜ[E.R₁] (s ⊗ₜ[E.R₀] m) =
    (E.π₂ s * r) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[E.R₀] m)
  rw [show s ⊗ₜ[E.R₀] m = s • ((1 : E.R₁) ⊗ₜ[E.R₀] m) by
    rw [TensorProduct.smul_tmul']
    simp]
  rw [TensorProduct.tmul_smul]
  rfl

/-- Base change of a linear map intertwines the generator maps of constant data,
including when the two underlying modules live in different universes. -/
lemma constant_delta_baseChange
    (M N : Type*) [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
    [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N]
    (f : M →ₗ[E.R₀] N) (x : baseChangeAlong E.π₀ M) :
    (constant E N).delta (baseChangeMap E.π₀ f x) =
      baseChangeMap E.π₂ (baseChangeMap E.π₀ f) ((constant E M).delta x) := by
  let g := baseChangeMap E.π₀ f
  suffices (constant E N).delta.comp g = (baseChangeMap E.π₂ g).comp (constant E M).delta from
    LinearMap.congr_fun this x
  refine baseChange_ext E.π₀ (M := M) fun m => ?_
  change (constant E N).delta (baseChangeMap E.π₀ f (baseChangeUnit E.π₀ m)) =
    baseChangeMap E.π₂ g ((constant E M).delta (baseChangeUnit E.π₀ m))
  rw [baseChangeMap_unit, constant_delta_unit, constant_delta_unit, baseChangeMap_unit,
    show g _ = _ from baseChangeMap_unit E.π₀ f m]

/-- Base-changing a map of `R₀`-modules gives a morphism of the corresponding
constant descent data. -/
noncomputable def constantMap (M N : FiniteProjectiveModule E.R₀)
    (f : M ⟶ N) : constant E M.M ⟶ constant E N.M :=
  DescentDatum.homOfUnit (baseChangeMap E.π₀ f)
    (constant_delta_baseChange E M.M N.M f)

@[simp]
lemma constantMap_toLinearMap (M N : FiniteProjectiveModule E.R₀) (f : M ⟶ N) :
    (constantMap E M N f).toLinearMap = baseChangeMap E.π₀ f := rfl

/-- The constant descent datum construction as a functor from finite projective
`R₀`-modules to descent data. -/
noncomputable def constantFunctor :
    FiniteProjectiveModule E.R₀ ⥤ DescentDatum E.toCosimplicialRing where
  obj M := constant E M.M
  map {M N} f := constantMap E M N f
  map_id M := hom_ext _ _ (baseChangeMap_id E.π₀ (M := M.M))
  map_comp f g := hom_ext _ _ (baseChangeMap_comp E.π₀ f g)

/-- Formation of constant descent data is additive on morphisms. -/
noncomputable instance constantFunctorAdditive :
    (constantFunctor E).Additive where
  map_add := by
    intro M N f g
    apply DescentDatum.hom_ext
    let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
    exact LinearMap.baseChange_add f g

universe u₀ u₁ u₂ u₃ v w

section Constancy

variable {E : ExtendedCosimplicialRing.{u₀, u₃, u₂, u₁}}
  {M N : DescentDatum.{max u₁ v} E.toCosimplicialRing}

/-- Constant data form the essential image of the constant functor. -/
def IsConstant (E : ExtendedCosimplicialRing.{u₀, u₃, u₂, u₁})
    (M : DescentDatum.{max u₁ v} E.toCosimplicialRing) : Prop :=
  (constantFunctor.{u₀, u₃, u₂, u₁, v} E).essImage M

lemma isConstant_iff_exists (M : DescentDatum.{max u₁ v} E.toCosimplicialRing) :
    IsConstant.{u₀, u₁, u₂, u₃, v} E M ↔
      ∃ P : FiniteProjectiveModule.{u₀, v} E.R₀, Nonempty (M ≅ constant E P.M) :=
  ⟨fun ⟨P, ⟨e⟩⟩ => ⟨P, ⟨e.symm⟩⟩, fun ⟨P, ⟨e⟩⟩ => ⟨P, ⟨e.symm⟩⟩⟩

lemma constant_isConstant (E : ExtendedCosimplicialRing) (P : FiniteProjectiveModule E.R₀) :
    IsConstant E (constant E P.M) :=
  (constantFunctor E).obj_mem_essImage P

lemma isConstant_iff_of_iso (e : M ≅ N) :
    IsConstant.{u₀, u₁, u₂, u₃, v} E M ↔ IsConstant.{u₀, u₁, u₂, u₃, v} E N :=
  (constantFunctor.{u₀, u₃, u₂, u₁, v} E).essImage.prop_iff_of_iso e

lemma IsConstant.of_iso (hM : IsConstant.{u₀, u₁, u₂, u₃, v} E M) (e : M ≅ N) :
    IsConstant.{u₀, u₁, u₂, u₃, v} E N :=
  (isConstant_iff_of_iso e).mp hM

end Constancy

section InternalHom

variable (E : ExtendedCosimplicialRing) (M N : Type*)
  [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
  [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N]

/-- The constant datum of the module of linear maps is the internal Hom of the constant data. -/
noncomputable def constantInternalHomIso :
    constant E (M →ₗ[E.R₀] N) ≅
      DescentDatum.internalHom (constant E M) (constant E N) := by
  letI := E.π₀.toAlgebra
  let H := homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁
  refine DescentDatum.isoOfLinearEquiv H ?_
  refine baseChange_ext₂ E.π₀ E.π₁ (M := M →ₗ[E.R₀] N) fun f => ?_
  change (DescentDatum.internalHom (constant E M) (constant E N)).delta
      (H (baseChangeUnit E.π₀ f)) =
    baseChangeMap E.π₂ H.toLinearMap ((constant E _).delta (baseChangeUnit E.π₀ f))
  have hH : H (baseChangeUnit E.π₀ f) = baseChangeMap E.π₀ f :=
    (homBaseChangeEquiv_tmul E.R₁ 1 f).trans (one_smul _ _)
  rw [constant_delta_unit, baseChangeMap_unit, LinearEquiv.coe_toLinearMap, hH]
  apply (DescentDatum.commute_φ_iff_internalHom_delta_eq (M := constant E M)
    (N := constant E N) (baseChangeMap E.π₀ f)).mp
  exact (DescentDatum.commute_φ_iff (M := constant E M)
    (N := constant E N) _).mpr (constant_delta_baseChange E M N f)

@[simp]
lemma constantInternalHomIso_hom_toLinearMap :
    (constantInternalHomIso E M N).hom.toLinearMap =
      (letI := E.π₀.toAlgebra
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap) := rfl

@[simp]
lemma constantInternalHomIso_inv_toLinearMap :
    (constantInternalHomIso E M N).inv.toLinearMap =
      (letI := E.π₀.toAlgebra
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap) := rfl

lemma constantInternalHomIso_hom_tmul (r : E.R₁) (f : M →ₗ[E.R₀] N) :
    (constantInternalHomIso E M N).hom.toLinearMap (r ⊗ₜ[E.R₀,E.π₀] f) =
      r • baseChangeMap E.π₀ f := by
  let := E.π₀.toAlgebra
  exact homBaseChangeEquiv_tmul E.R₁ r f

lemma constantInternalHomIso_inv_smul_baseChangeMap (r : E.R₁) (f : M →ₗ[E.R₀] N) :
    (constantInternalHomIso E M N).inv.toLinearMap (r • baseChangeMap E.π₀ f) =
      r ⊗ₜ[E.R₀,E.π₀] f := by
  let := E.π₀.toAlgebra
  exact (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm_apply_eq.mpr
    (homBaseChangeEquiv_tmul E.R₁ r f).symm

end InternalHom

/-- The comparison with constant internal Hom is natural in both coefficient modules. -/
@[simps! hom_app inv_app]
noncomputable def constantInternalHomNatIso
    (E : ExtendedCosimplicialRing.{u₀, u₃, u₂, u₁}) :
    FiniteProjectiveModule.internalHomFunctor.{u₀, v, w} E.R₀ ⋙ constantFunctor E ≅
      (constantFunctor E).op.prod (constantFunctor E) ⋙ internalHomFunctor E.toCosimplicialRing :=
  NatIso.ofComponents (fun X => constantInternalHomIso E X.1.unop.M X.2.M) (by
    intro X Y f
    let := E.π₀.toAlgebra
    apply hom_ext
    exact LinearMap.ext (homBaseChangeEquiv_internalHomMap (S := E.R₁)
      (M := X.1.unop.M) (M' := Y.1.unop.M) (N := X.2.M) (N' := Y.2.M) f.1.unop f.2))

/-- Constant objects are closed under internal Hom. -/
lemma IsConstant.internalHom {E : ExtendedCosimplicialRing.{u₀, u₃, u₂, u₁}}
    {M : DescentDatum.{max u₁ v} E.toCosimplicialRing}
    {N : DescentDatum.{max u₁ w} E.toCosimplicialRing}
    (hM : IsConstant.{u₀, u₁, u₂, u₃, v} E M) (hN : IsConstant.{u₀, u₁, u₂, u₃, w} E N) :
    IsConstant.{u₀, u₁, u₂, u₃, max v w} E (M.internalHom N) := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  obtain ⟨Q, ⟨i⟩⟩ := hN
  exact ⟨P.homModule Q, ⟨constantInternalHomIso E P.M Q.M ≪≫ internalHomCongr e i⟩⟩

end DescentDatum

end Novikov.Descent.Abstract
