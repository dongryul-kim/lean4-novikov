module

public import Novikov.Descent.Abstract.Constant.Basic
public import Novikov.Descent.Abstract.Descent.Category -- shake: keep (descent isomorphisms)
public import Novikov.Descent.Abstract.Descent.InternalHom
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (explicit base change)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (iterated extension)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)

/-!
# Internal Hom of constant descent data
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra
open scoped ChangeOfRings

namespace Novikov.Descent.Abstract

variable (E : ExtendedCosimplicialRing) (M N : Type*)
  [AddCommGroup M] [Module E.R₀ M] [Module.Finite E.R₀ M] [Module.Projective E.R₀ M]
  [AddCommGroup N] [Module E.R₀ N] [Module.Finite E.R₀ N] [Module.Projective E.R₀ N]

/-- The constant datum of the module of linear maps is the internal Hom of the constant data. -/
noncomputable def constantDescentDatumInternalHom :
    constantDescentDatum E (M →ₗ[E.R₀] N) ≅
      DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N) := by
  letI := E.π₀.toAlgebra
  let H := homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁
  refine DescentDatum.isoOfLinearEquivWithCommute H ?_
  refine baseChange_ext₂ E.π₀ E.π₁ (M := M →ₗ[E.R₀] N) fun f => ?_
  change (DescentDatum.internalHom (constantDescentDatum E M) (constantDescentDatum E N)).delta
      (H (baseChangeUnit E.π₀ f)) =
    baseChangeMap E.π₂ H.toLinearMap ((constantDescentDatum E _).delta (baseChangeUnit E.π₀ f))
  have hH : H (baseChangeUnit E.π₀ f) = baseChangeMap E.π₀ f :=
    (homBaseChangeEquiv_tmul E.R₁ 1 f).trans (one_smul _ _)
  rw [constantDescentDatum_delta_unit, baseChangeMap_unit, LinearEquiv.coe_toLinearMap, hH]
  apply (DescentDatum.commute_φ_iff_internalHom_delta_eq (M := constantDescentDatum E M)
    (N := constantDescentDatum E N) (baseChangeMap E.π₀ f)).mp
  exact (DescentDatum.commute_φ_iff (M := constantDescentDatum E M)
    (N := constantDescentDatum E N) _).mpr (constantDescentDatum_delta_baseChange E M N f)

@[simp]
lemma constantDescentDatumInternalHom_hom_toLinearMap :
    (constantDescentDatumInternalHom E M N).hom.toLinearMap =
      (letI := E.π₀.toAlgebra
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).toLinearMap) := rfl

@[simp]
lemma constantDescentDatumInternalHom_inv_toLinearMap :
    (constantDescentDatumInternalHom E M N).inv.toLinearMap =
      (letI := E.π₀.toAlgebra
       (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm.toLinearMap) := rfl

lemma constantDescentDatumInternalHom_hom_tmul (r : E.R₁) (f : M →ₗ[E.R₀] N) :
    (constantDescentDatumInternalHom E M N).hom.toLinearMap (r ⊗ₜ[E.R₀,E.π₀] f) =
      r • baseChangeMap E.π₀ f := by
  let := E.π₀.toAlgebra
  exact homBaseChangeEquiv_tmul E.R₁ r f

lemma constantDescentDatumInternalHom_inv_smul_baseChangeMap (r : E.R₁) (f : M →ₗ[E.R₀] N) :
    (constantDescentDatumInternalHom E M N).inv.toLinearMap (r • baseChangeMap E.π₀ f) =
      r ⊗ₜ[E.R₀,E.π₀] f := by
  let := E.π₀.toAlgebra
  exact (homBaseChangeEquiv (R := E.R₀) (M := M) (N := N) E.R₁).symm_apply_eq.mpr
    (homBaseChangeEquiv_tmul E.R₁ r f).symm

end Novikov.Descent.Abstract
