module

public import Novikov.Descent.Abstract.CosimplicialRing
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit pullbacks)
public import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (face extensions)
public import Novikov.LinearAlgebra.BaseChange.Pullback
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Face pullbacks and their canonical maps
-/

@[expose] public section

namespace Novikov.Descent.Abstract

open Novikov.LinearAlgebra TensorProduct
open scoped ChangeOfRings

variable (C : CosimplicialRing)

/-! ### Pullback (base change) types

Each ring homomorphism `f : R →+* S` induces an algebra structure and hence a
pullback operation `M ↦ S ⊗_{R, f} M`.  We define a family of reducible aliases
for the pullbacks along the face maps. -/

/-- Pullback along `π₁`. -/
abbrev π₁s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.π₁ M

/-- Pullback along `π₂`. -/
abbrev π₂s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.π₂ M

/-- Pullback along `ρ₁`. -/
abbrev ρ₁s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.ρ₁ M

/-- Pullback along `ρ₂`. -/
abbrev ρ₂s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.ρ₂ M

/-- Pullback along `ρ₃`. -/
abbrev ρ₃s (M : Type*) [AddCommGroup M] [Module C.R₁ M] : Type _ :=
  baseChangeAlong C.ρ₃ M

/-! ### Extending the second pullback to a triple overlap -/

namespace CosimplicialRing

variable (M : Type*) [AddCommGroup M] [Module C.R₁ M]

/-- Extension of `π₂^* M` along `π₁₂` to the second vertex. -/
noncomputable def π₁₂Star : π₂s C M →ₛₗ[C.π₁₂] ρ₂s C M :=
  baseChangeAlongHom C.π₂ C.π₁₂ C.ρ₂_eq_π₁₂_π₂.symm M

/-- Extension of `π₂^* M` along `π₁₃` to the third vertex. -/
noncomputable def π₁₃Star : π₂s C M →ₛₗ[C.π₁₃] ρ₃s C M :=
  baseChangeAlongHom C.π₂ C.π₁₃ C.ρ₃_eq_π₁₃_π₂.symm M

/-- Extension of `π₂^* M` along `π₂₃` to the third vertex. -/
noncomputable def π₂₃Star : π₂s C M →ₛₗ[C.π₂₃] ρ₃s C M :=
  baseChangeAlongHom C.π₂ C.π₂₃ C.ρ₃_eq_π₂₃_π₂.symm M

@[simp]
lemma π₁₂Star_unit (m : M) : C.π₁₂Star M (baseChangeUnit C.π₂ m) = baseChangeUnit C.ρ₂ m :=
  baseChangeAlongHom_unit _ _ _ _ _

@[simp]
lemma π₁₃Star_unit (m : M) : C.π₁₃Star M (baseChangeUnit C.π₂ m) = baseChangeUnit C.ρ₃ m :=
  baseChangeAlongHom_unit _ _ _ _ _

@[simp]
lemma π₂₃Star_unit (m : M) : C.π₂₃Star M (baseChangeUnit C.π₂ m) = baseChangeUnit C.ρ₃ m :=
  baseChangeAlongHom_unit _ _ _ _ _

variable {M} {N : Type*} [AddCommGroup N] [Module C.R₁ N]

lemma π₁₃Star_baseChangeMap (f : M →ₗ[C.R₁] N) (x : π₂s C M) :
    C.π₁₃Star N (baseChangeMap C.π₂ f x) = baseChangeMap C.ρ₃ f (C.π₁₃Star M x) :=
  baseChangeAlongHom_baseChangeMap _ _ _ f x

lemma π₂₃Star_baseChangeMap (f : M →ₗ[C.R₁] N) (x : π₂s C M) :
    C.π₂₃Star N (baseChangeMap C.π₂ f x) = baseChangeMap C.ρ₃ f (C.π₂₃Star M x) :=
  baseChangeAlongHom_baseChangeMap _ _ _ f x

end CosimplicialRing

/-! ### Pullback of a linear equivalence

Given `φ : π₁^* M ≃ π₂^* M`, we can pull it back along a face map
`h : R₂ →+* R₃` to obtain `ρ_a^* M ≃ ρ_b^* M`.  These are concrete
instances of the abstract `pullbackMap` above, specialised so that the
codomain composition matches the chosen definition of `ρ₂`/`ρ₃`. -/

/-- Pullback of `φ` along `π₁₂`, giving `ρ₁^* M ≃ ρ₂^* M`.

Instance of `pullbackMap` with `(g, f₁, f₂) = (π₁₂, π₁, π₂)`,
codomains `(h₁, h₂) = (ρ₁, ρ₂)`, and propositional witnesses
`ρ₁_eq_π₁₂_π₁.symm` (definitional `rfl`) and `ρ₂_eq_π₁₂_π₂.symm`. -/
noncomputable def pullbackMap₁₂ (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M) :
    ρ₁s C M ≃ₗ[C.R₃] ρ₂s C M :=
  pullbackMap C.π₁ C.π₂ C.π₁₂
    C.ρ₁_eq_π₁₂_π₁.symm C.ρ₂_eq_π₁₂_π₂.symm M M φ

/-- Pullback of `φ` along `π₁₃`, giving `ρ₁^* M ≃ ρ₃^* M`.

Instance of `pullbackMap` with `(g, f₁, f₂) = (π₁₃, π₁, π₂)`,
codomains `(h₁, h₂) = (ρ₁, ρ₃)`, and propositional witnesses
`ρ₁_eq_π₁₃_π₁.symm` and `ρ₃_eq_π₁₃_π₂.symm`. -/
noncomputable def pullbackMap₁₃ (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M) :
    ρ₁s C M ≃ₗ[C.R₃] ρ₃s C M :=
  pullbackMap C.π₁ C.π₂ C.π₁₃
    C.ρ₁_eq_π₁₃_π₁.symm C.ρ₃_eq_π₁₃_π₂.symm M M φ

/-- Pullback of `φ` along `π₂₃`, giving `ρ₂^* M ≃ ρ₃^* M`.

Both face identities hold definitionally. We give the witnesses explicitly to keep
`ρ₂` and `ρ₃` visible when unfolding the pullback. -/
noncomputable def pullbackMap₂₃ (M : Type*) [AddCommGroup M] [Module C.R₁ M]
    (φ : π₁s C M ≃ₗ[C.R₂] π₂s C M) :
    ρ₂s C M ≃ₗ[C.R₃] ρ₃s C M :=
  pullbackMap C.π₁ C.π₂ C.π₂₃ C.ρ₂_eq_π₂₃_π₁.symm C.ρ₃_eq_π₂₃_π₂.symm M M φ

/-! ### Pure-tensor formulas for the level-3 pullbacks

These restate `pullbackMap_tmul_apply` for the concrete `pullbackMap₁₂/13/23`,
presenting the source with the `ρ₁`/`ρ₂` algebra instance (rather than the raw
composite) so that `rw` can match against `ρ₁s`/`ρ₂s` elements.  Each is a
definitional consequence of `pullbackMap_tmul_apply`. -/

section PullbackMapLevel3Tmul

variable {E : CosimplicialRing}

/-- Pure-tensor formula for `pullbackMap₁₂`. -/
lemma pullbackMap₁₂_tmul (M : Type*) [AddCommGroup M] [Module E.R₁ M]
    (φ : π₁s E M ≃ₗ[E.R₂] π₂s E M) (r : E.R₃) (m : M) :
    pullbackMap₁₂ E M φ
      (letI : Algebra E.R₁ E.R₃ := E.ρ₁.toAlgebra; r ⊗ₜ[E.R₁] m) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     letI : Algebra E.R₂ E.R₃ := E.π₁₂.toAlgebra
     letI : Algebra E.R₁ E.R₃ := E.ρ₂.toAlgebra
     (baseChangeAssocOfEq E.π₂ E.π₁₂ E.ρ₂_eq_π₁₂_π₂.symm M)
      (r ⊗ₜ[E.R₂] (φ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m)))) :=
  pullbackMap_tmul_apply E.π₁ E.π₂ E.π₁₂ E.ρ₁_eq_π₁₂_π₁.symm E.ρ₂_eq_π₁₂_π₂.symm M M φ r m

/-- Pure-tensor formula for `pullbackMap₁₃`. -/
lemma pullbackMap₁₃_tmul (M : Type*) [AddCommGroup M] [Module E.R₁ M]
    (φ : π₁s E M ≃ₗ[E.R₂] π₂s E M) (r : E.R₃) (m : M) :
    pullbackMap₁₃ E M φ
      (letI : Algebra E.R₁ E.R₃ := E.ρ₁.toAlgebra; r ⊗ₜ[E.R₁] m) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     letI : Algebra E.R₂ E.R₃ := E.π₁₃.toAlgebra
     letI : Algebra E.R₁ E.R₃ := E.ρ₃.toAlgebra
     (baseChangeAssocOfEq E.π₂ E.π₁₃ E.ρ₃_eq_π₁₃_π₂.symm M)
      (r ⊗ₜ[E.R₂] (φ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m)))) :=
  pullbackMap_tmul_apply E.π₁ E.π₂ E.π₁₃ E.ρ₁_eq_π₁₃_π₁.symm E.ρ₃_eq_π₁₃_π₂.symm M M φ r m

/-- Pure-tensor formula for `pullbackMap₂₃`. -/
lemma pullbackMap₂₃_tmul (M : Type*) [AddCommGroup M] [Module E.R₁ M]
    (φ : π₁s E M ≃ₗ[E.R₂] π₂s E M) (r : E.R₃) (m : M) :
    pullbackMap₂₃ E M φ
      (letI : Algebra E.R₁ E.R₃ := E.ρ₂.toAlgebra; r ⊗ₜ[E.R₁] m) =
    (letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
     letI : Algebra E.R₂ E.R₃ := E.π₂₃.toAlgebra
     letI : Algebra E.R₁ E.R₃ := E.ρ₃.toAlgebra
     (baseChangeAssocOfEq E.π₂ E.π₂₃ E.ρ₃_eq_π₂₃_π₂.symm M)
      (r ⊗ₜ[E.R₂] (φ (letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra; (1 : E.R₂) ⊗ₜ[E.R₁] m)))) :=
  pullbackMap_tmul_apply E.π₁ E.π₂ E.π₂₃ rfl rfl M M φ r m

end PullbackMapLevel3Tmul

end Novikov.Descent.Abstract
