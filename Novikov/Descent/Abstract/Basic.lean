module

public import Novikov.Descent.Abstract.Pullback
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.Projective -- shake: keep (direct API dependency)
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Descent data, raw morphisms and generators
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

variable (C : CosimplicialRing)

/-! ### Descent datum -/

/-- A descent datum for a cosimplicial ring `C` consists of a finite projective
`R₁`-module `M` and an `R₂`-linear isomorphism `φ : π₁^* M ≃ π₂^* M`
satisfying the cocycle condition. The first universe `v` is that of the module carrier. -/
structure DescentDatum.{v} extends FiniteProjectiveModule.{_, v} C.R₁ where
  /-- The descent isomorphism on the double overlap. -/
  φ : π₁s C M ≃ₗ[C.R₂] π₂s C M
  /-- The two ways to identify the first and third pullbacks agree. -/
  cocycle : (pullbackMap₁₂ C M φ).trans (pullbackMap₂₃ C M φ) = pullbackMap₁₃ C M φ

variable {C : CosimplicialRing}

/-- A morphism of descent data is an `R₁`-linear map whose base changes
along `π₁` and `π₂` commute with `φ`. -/
structure DescentDatum.Hom (M N : DescentDatum C) where
  /-- The underlying level-one linear map. -/
  toLinearMap : M.M →ₗ[C.R₁] N.M
  /-- The square obtained by pulling the underlying map back along the two
  level-one face maps commutes with the descent isomorphisms. -/
  commute_φ : N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ toLinearMap =
    baseChangeMap C.π₂ toLinearMap ∘ₗ M.φ.toLinearMap

namespace DescentDatum

/-- The cocycle identity evaluated on a section over the triple overlap. -/
lemma cocycle_apply (M : DescentDatum C) (x : ρ₁s C M.M) :
    pullbackMap₂₃ C M.M M.φ (pullbackMap₁₂ C M.M M.φ x) = pullbackMap₁₃ C M.M M.φ x :=
  LinearEquiv.congr_fun M.cocycle x

/-- The inverse pullbacks satisfy the cocycle identity in the opposite order. -/
lemma cocycle_symm (M : DescentDatum C) :
    (pullbackMap₂₃ C M.M M.φ).symm.trans (pullbackMap₁₂ C M.M M.φ).symm =
      (pullbackMap₁₃ C M.M M.φ).symm :=
  congrArg LinearEquiv.symm M.cocycle

lemma cocycle_symm_apply (M : DescentDatum C) (y : ρ₃s C M.M) :
    (pullbackMap₁₂ C M.M M.φ).symm ((pullbackMap₂₃ C M.M M.φ).symm y) =
      (pullbackMap₁₃ C M.M M.φ).symm y :=
  LinearEquiv.congr_fun M.cocycle_symm y

/-- The descent isomorphism on generators. The source uses `π₁` for semilinearity,
while the target is the extension along `π₂`. -/
noncomputable def delta (M : DescentDatum C) : M.M →ₛₗ[C.π₁] π₂s C M.M :=
  (baseChangeHomEquiv C.π₁).symm M.φ.toLinearMap

lemma delta_apply (M : DescentDatum C) (m : M.M) :
    M.delta m = M.φ ((1 : C.R₂) ⊗ₜ[C.R₁,C.π₁] m) := rfl

@[simp]
lemma baseChangeHomEquiv_delta (M : DescentDatum C) :
    baseChangeHomEquiv C.π₁ M.delta = M.φ.toLinearMap :=
  (baseChangeHomEquiv C.π₁).apply_symm_apply _

/-- Sections whose pullbacks along the two faces agree under the descent isomorphism.
The two face maps need not coincide, so this is in general only an additive subgroup. -/
noncomputable def fixedSections (M : DescentDatum C) : AddSubgroup M.M :=
  M.delta.toAddMonoidHom.eqLocus (baseChangeUnit C.π₂ (M := M.M)).toAddMonoidHom

@[simp]
lemma mem_fixedSections (M : DescentDatum C) (m : M.M) :
    m ∈ M.fixedSections ↔ M.delta m = baseChangeUnit C.π₂ m := Iff.rfl

/-- The image of `delta` generates the second pullback over the double overlap. -/
@[simp]
lemma span_range_delta (M : DescentDatum C) :
    Submodule.span C.R₂ (Set.range M.delta) = ⊤ := by
  rw [← range_baseChangeHomEquiv, baseChangeHomEquiv_delta, LinearEquiv.range]

/-- Semilinear maps out of the second pullback are determined by their values on `delta`. -/
lemma ext_of_delta (M : DescentDatum C) {S P : Type*} [Semiring S] [AddCommMonoid P] [Module S P]
    {σ : C.R₂ →+* S} {f g : π₂s C M.M →ₛₗ[σ] P}
    (h : ∀ m, f (M.delta m) = g (M.delta m)) : f = g := by
  refine LinearMap.ext_on M.span_range_delta ?_
  rintro _ ⟨m, rfl⟩
  exact h m

/-- The descent square for a linear map can be checked on `1 ⊗ m`. -/
lemma commute_φ_iff {M N : DescentDatum C} (u : M.M →ₗ[C.R₁] N.M) :
    N.φ.toLinearMap ∘ₗ baseChangeMap C.π₁ u = baseChangeMap C.π₂ u ∘ₗ M.φ.toLinearMap ↔
      ∀ m, N.delta (u m) = baseChangeMap C.π₂ u (M.delta m) := by
  constructor
  · exact fun h m => LinearMap.congr_fun h (baseChangeUnit C.π₁ m)
  · exact fun h => baseChange_ext C.π₁ h

@[ext]
lemma hom_ext {M N : DescentDatum C} (f g : Hom M N)
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; congr

namespace Hom

lemma toLinearMap_injective {M N : DescentDatum C} :
    Function.Injective (toLinearMap : Hom M N → M.M →ₗ[C.R₁] N.M) :=
  fun {_ _} => hom_ext _ _

/-- Descent morphisms act on their underlying level-one modules. -/
noncomputable instance funLike (M N : DescentDatum C) :
    FunLike (Hom M N) M.M N.M where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congrFun h))

instance {M N : DescentDatum C} : LinearMapClass (Hom M N) C.R₁ M.M N.M where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two descent morphisms are equal when they agree pointwise. -/
lemma ext {M N : DescentDatum C} {f g : Hom M N}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Pointwise form of compatibility with the descent isomorphisms. -/
@[simp]
lemma commute_φ_apply {M N : DescentDatum C} (f : Hom M N)
    (x : π₁s C M.M) :
    N.φ (baseChangeMap C.π₁ f.toLinearMap x) = baseChangeMap C.π₂ f.toLinearMap (M.φ x) :=
  LinearMap.congr_fun f.commute_φ x

/-- A descent morphism intertwines the two generator maps. -/
@[simp]
lemma commute_delta {M N : DescentDatum C} (f : Hom M N) (m : M.M) :
    N.delta (f m) = baseChangeMap C.π₂ f.toLinearMap (M.delta m) :=
  (commute_φ_iff f.toLinearMap).mp f.commute_φ m

/-- A descent morphism takes fixed elements to fixed elements. -/
lemma map_fixed {M N : DescentDatum C} (f : Hom M N) {m : M.M}
    (h : M.delta m = baseChangeUnit C.π₂ m) : N.delta (f m) = baseChangeUnit C.π₂ (f m) := by
  rw [f.commute_delta, h, baseChangeMap_unit]
  rfl

/-- The additive map on fixed sections induced by a descent morphism. -/
noncomputable def mapFixedSections {M N : DescentDatum C} (f : Hom M N) :
    M.fixedSections →+ N.fixedSections :=
  (f.toLinearMap.toAddMonoidHom.comp M.fixedSections.subtype).codRestrict N.fixedSections
    fun x => f.map_fixed x.property

@[simp]
lemma coe_mapFixedSections {M N : DescentDatum C} (f : Hom M N) (x : M.fixedSections) :
    (f.mapFixedSections x : N.M) = f x := rfl

end Hom

end DescentDatum

end Novikov.Descent.Abstract
