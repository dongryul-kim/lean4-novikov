module

public import Novikov.Isocrystal.Abstract.BaseChange
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (isomorphism constructor)
public import Novikov.Isocrystal.Abstract.Dual
public import Novikov.LinearAlgebra.BaseChange.Hom
public import Novikov.LinearAlgebra.Semilinear.Coherence -- shake: keep (conjugation)
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Duality and internal Hom under semilinear scalar extension

`SemilinearModule.baseChangeInternalHomIso` and `SemilinearModule.baseChangeDualIso`
lift the finite-projective comparisons to semilinear modules. Equivariance is the
compatibility of scalar extension with conjugation and the tensor unit.
-/

@[expose] public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace Novikov.Isocrystal.Abstract.SemilinearModule

open Novikov.LinearAlgebra

universe u v w

variable {C : RingWithAut.{u}} {D : RingWithAut.{w}} (F : RingWithAut.Hom C D)
  (M N : SemilinearModule.{u, max u (max v w)} C)

/-- The carrier comparison for internal Hom. -/
noncomputable def baseChangeInternalHomLinearEquiv :
    ((internalHom M N).baseChange F).M ≃ₗ[D.R] (internalHom (M.baseChange F) (N.baseChange F)).M :=
  letI := F.toRingHom.toAlgebra
  homBaseChangeEquiv D.R

/-- The internal-Hom scalar-extension equivalence evaluated on pure tensors. -/
lemma baseChangeInternalHomLinearEquiv_tmul_apply
    (s t : D.R) (f : M.M →ₗ[C.R] N.M) (m : M.M) :
    (show (M.baseChange F).M →ₗ[D.R] (N.baseChange F).M from
      baseChangeInternalHomLinearEquiv.{u, v, w} F M N (s ⊗ₜ[C.R,F.toRingHom] f))
      (t ⊗ₜ[C.R,F.toRingHom] m) = (s * t) ⊗ₜ[C.R,F.toRingHom] f m :=
  rfl

/-- Scalar extension commutes with internal Hom. -/
noncomputable def baseChangeInternalHomIso :
    (internalHom M N).baseChange F ≅ internalHom (M.baseChange F) (N.baseChange F) :=
  isoOfLinearEquiv (baseChangeInternalHomLinearEquiv.{u, v, w} F M N)
    (baseChangeSemilinearMapEquiv_tensorProduct F.toRingHom C.σ D.σ F.intertwines
      M.semilinearAut N.semilinearAut)

@[simp]
lemma baseChangeInternalHomIso_hom_toLinearMap :
    (baseChangeInternalHomIso.{u, v, w} F M N).hom.toLinearMap =
      (baseChangeInternalHomLinearEquiv.{u, v, w} F M N).toLinearMap :=
  rfl

@[simp]
lemma baseChangeInternalHomIso_inv_toLinearMap :
    (baseChangeInternalHomIso.{u, v, w} F M N).inv.toLinearMap =
      (baseChangeInternalHomLinearEquiv.{u, v, w} F M N).symm.toLinearMap :=
  rfl

/-- The internal-Hom comparison is natural under simultaneous pre- and postcomposition. -/
lemma baseChangeInternalHomIso_naturality
    {M' M N N' : SemilinearModule.{u, max u (max v w)} C} (f : M' ⟶ M) (g : N ⟶ N') :
    Hom.baseChange F (Hom.internalHomMap f g) ≫
        (baseChangeInternalHomIso.{u, v, w} F M' N').hom =
      (baseChangeInternalHomIso.{u, v, w} F M N).hom ≫
        Hom.internalHomMap (Hom.baseChange F f) (Hom.baseChange F g) := by
  let := F.toRingHom.toAlgebra
  apply hom_ext
  exact LinearMap.ext (homBaseChangeEquiv_internalHomMap (S := D.R) f.toLinearMap g.toLinearMap)

/-- The carrier comparison for linear duals. -/
noncomputable def baseChangeDualLinearEquiv :
    (M.dual.baseChange F).M ≃ₗ[D.R] (M.baseChange F).dual.M :=
  letI := F.toRingHom.toAlgebra
  dualBaseChangeEquiv D.R

/-- Evaluation of the dual comparison is Hom comparison followed by the tensor unit. -/
lemma baseChangeDualLinearEquiv_apply (z : (M.dual.baseChange F).M) (x : (M.baseChange F).M) :
    (show Module.Dual D.R (M.baseChange F).M from
      baseChangeDualLinearEquiv.{u, v, w} F M z) x =
      (letI := F.toRingHom.toAlgebra
       AlgebraTensorModule.rid C.R D.R D.R
         (homBaseChangeEquiv (R := C.R) (M := M.M) (N := C.R) D.R z x)) :=
  rfl

/-- The dual scalar-extension equivalence evaluated on pure tensors. -/
lemma baseChangeDualLinearEquiv_tmul_apply
    (s t : D.R) (f : Module.Dual C.R M.M) (m : M.M) :
    (show Module.Dual D.R (M.baseChange F).M from
      baseChangeDualLinearEquiv.{u, v, w} F M (s ⊗ₜ[C.R,F.toRingHom] f))
      (t ⊗ₜ[C.R,F.toRingHom] m) = F.toRingHom (f m) * (s * t) := by
  let := F.toRingHom.toAlgebra
  exact dualBaseChangeEquiv_tmul_apply D.R s t f m

/-- Scalar extension commutes with linear duality. -/
noncomputable def baseChangeDualIso :
    M.dual.baseChange F ≅ (M.baseChange F).dual := by
  refine isoOfLinearEquiv (baseChangeDualLinearEquiv.{u, v, w} F M) fun z => ?_
  let := F.toRingHom.toAlgebra
  apply LinearMap.ext
  intro x
  have h := baseChangeSemilinearMapEquiv_tensorProduct F.toRingHom C.σ D.σ F.intertwines
    M.semilinearAut C.σ.toSemilinearEquiv z
  exact (baseChangeSemilinearMapEquiv_rid F.toRingHom C.σ D.σ F.intertwines
    (homBaseChangeEquiv (R := C.R) (M := M.M) (N := C.R) D.R z
      ((M.baseChange F).semilinearAut.symm x))).trans
    (congrArg (AlgebraTensorModule.rid C.R D.R D.R) (LinearMap.congr_fun h x))

@[simp]
lemma baseChangeDualIso_hom_toLinearMap :
    (baseChangeDualIso.{u, v, w} F M).hom.toLinearMap =
      (baseChangeDualLinearEquiv.{u, v, w} F M).toLinearMap :=
  rfl

@[simp]
lemma baseChangeDualIso_inv_toLinearMap :
    (baseChangeDualIso.{u, v, w} F M).inv.toLinearMap =
      (baseChangeDualLinearEquiv.{u, v, w} F M).symm.toLinearMap :=
  rfl

/-- The dual scalar-extension comparison is natural with respect to dual morphisms. -/
lemma baseChangeDualIso_naturality {M N : SemilinearModule.{u, max u (max v w)} C} (f : M ⟶ N) :
    Hom.baseChange F f.dual ≫ (baseChangeDualIso.{u, v, w} F M).hom =
      (baseChangeDualIso.{u, v, w} F N).hom ≫ (Hom.baseChange F f).dual := by
  let := F.toRingHom.toAlgebra
  apply hom_ext
  exact LinearMap.ext (dualBaseChangeEquiv_dualMap D.R f.toLinearMap)

end Novikov.Isocrystal.Abstract.SemilinearModule
