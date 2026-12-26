module

public import Novikov.Isocrystal.Abstract.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Double-dual reflexivity for semilinear modules

Finite-projective semilinear modules identify canonically with their double
duals. The evaluation equivalence is compatible with the distinguished
semilinear automorphisms.
-/

@[expose] public section

namespace Novikov.Isocrystal.Abstract

universe u v

namespace SemilinearModule

variable {C : RingWithAut.{u}}

/-- The canonical evaluation morphism into the double dual. -/
noncomputable def doubleDualHom
    (M : SemilinearModule.{u, max u v} C) : M ⟶ M.dual.dual where
  toLinearMap := (Module.evalEquiv C.R M.M).toLinearMap
  commute := by
    intro x
    apply LinearMap.ext
    intro f
    let f' : Module.Dual C.R M.M := f
    change C.σ
        ((show Module.Dual C.R M.M from M.dual.semilinearAut.symm f') x) =
      f' (M.semilinearAut x)
    rw [dual_semilinearAut_symm_apply, C.σ.apply_symm_apply]

/-- Double-dual evaluation acts by ordinary evaluation. -/
@[simp]
lemma doubleDualHom_apply
    (M : SemilinearModule.{u, max u v} C) (x : M.M) :
    doubleDualHom M x = (Module.evalEquiv C.R M.M) x :=
  rfl

/-- Finite-projective semilinear modules are canonically reflexive. -/
noncomputable def doubleDualIso
    (M : SemilinearModule.{u, max u v} C) : M ≅ M.dual.dual :=
  let e : M.M ≃ₗ[C.R] M.dual.dual.M := by
    change M.M ≃ₗ[C.R] Module.Dual C.R (Module.Dual C.R M.M)
    exact Module.evalEquiv C.R M.M
  { hom := doubleDualHom M
    inv :=
      { toLinearMap := e.symm.toLinearMap
        commute := by
          intro y
          apply e.injective
          calc
            e (M.semilinearAut (e.symm y)) =
                M.dual.dual.semilinearAut (e (e.symm y)) :=
              ((doubleDualHom M).commute (e.symm y)).symm
            _ = M.dual.dual.semilinearAut y :=
              congrArg _ (e.apply_symm_apply y)
            _ = e (e.symm (M.dual.dual.semilinearAut y)) :=
              (e.apply_symm_apply _).symm }
    hom_inv_id := by
      apply hom_ext
      apply LinearMap.ext
      exact e.symm_apply_apply
    inv_hom_id := by
      apply hom_ext
      apply LinearMap.ext
      exact e.apply_symm_apply }

/-- The forward double-dual isomorphism is the evaluation map. -/
@[simp]
lemma doubleDualIso_hom_toLinearMap
    (M : SemilinearModule.{u, max u v} C) :
    (doubleDualIso M).hom.toLinearMap =
      (Module.evalEquiv C.R M.M).toLinearMap :=
  rfl

/-- The inverse double-dual isomorphism is inverse evaluation. -/
@[simp]
lemma doubleDualIso_inv_toLinearMap
    (M : SemilinearModule.{u, max u v} C) :
    (doubleDualIso M).inv.toLinearMap =
      (Module.evalEquiv C.R M.M).symm.toLinearMap :=
  rfl


end SemilinearModule
end Novikov.Isocrystal.Abstract
