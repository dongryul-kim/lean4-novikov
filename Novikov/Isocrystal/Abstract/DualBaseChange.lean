module

public import Novikov.Isocrystal.Abstract.BaseChange
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (isomorphism constructor)
public import Novikov.Isocrystal.Abstract.Dual
public import Novikov.LinearAlgebra.BaseChange.Hom
public import Novikov.LinearAlgebra.Semilinear.Coherence -- shake: keep (conjugation)
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Simps.Basic

/-!
# Duality and internal Hom under semilinear scalar extension

`SemilinearModule.baseChangeInternalHomIso` and `SemilinearModule.baseChangeDualIso`
lift the finite-projective comparisons to semilinear modules. Equivariance is the
compatibility of scalar extension with conjugation and the tensor unit.
`baseChangeInternalHomNatIso` and `baseChangeDualNatIso` bundle the comparisons as
natural isomorphisms.
-/

@[expose] public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace Novikov.Isocrystal.Abstract.SemilinearModule

open Novikov.LinearAlgebra

universe u v w x

variable {C : RingWithAut.{u}} {D : RingWithAut.{v}} (F : RingWithAut.Hom C D)

section Carriers

variable (M : SemilinearModule.{u, w} C) (N : SemilinearModule.{u, x} C)

/-- The carrier comparison for internal Hom. -/
noncomputable def baseChangeInternalHomLinearEquiv :
    ((internalHom M N).baseChange F).M ≃ₗ[D.R] (internalHom (M.baseChange F) (N.baseChange F)).M :=
  letI := F.toRingHom.toAlgebra
  homBaseChangeEquiv D.R

/-- The internal-Hom scalar-extension equivalence evaluated on pure tensors. -/
lemma baseChangeInternalHomLinearEquiv_tmul_apply
    (s t : D.R) (f : M.M →ₗ[C.R] N.M) (m : M.M) :
    (show (M.baseChange F).M →ₗ[D.R] (N.baseChange F).M from
      baseChangeInternalHomLinearEquiv F M N (s ⊗ₜ[C.R,F.toRingHom] f))
      (t ⊗ₜ[C.R,F.toRingHom] m) = (s * t) ⊗ₜ[C.R,F.toRingHom] f m :=
  rfl

/-- Scalar extension commutes with internal Hom. -/
noncomputable def baseChangeInternalHomIso :
    (internalHom M N).baseChange F ≅ internalHom (M.baseChange F) (N.baseChange F) :=
  isoOfLinearEquiv (baseChangeInternalHomLinearEquiv F M N)
    (baseChangeSemilinearMapEquiv_tensorProduct F.toRingHom C.σ D.σ F.intertwines
      M.semilinearAut N.semilinearAut)

@[simp]
lemma baseChangeInternalHomIso_hom_toLinearMap :
    (baseChangeInternalHomIso F M N).hom.toLinearMap =
      (baseChangeInternalHomLinearEquiv F M N).toLinearMap := rfl

@[simp]
lemma baseChangeInternalHomIso_inv_toLinearMap :
    (baseChangeInternalHomIso F M N).inv.toLinearMap =
      (baseChangeInternalHomLinearEquiv F M N).symm.toLinearMap := rfl

/-- The internal-Hom comparison is natural under simultaneous pre- and postcomposition. -/
lemma baseChangeInternalHomIso_naturality
    {M' M : SemilinearModule.{u, w} C} {N N' : SemilinearModule.{u, x} C}
    (f : M' ⟶ M) (g : N ⟶ N') :
    Hom.baseChange F (Hom.internalHomMap f g) ≫ (baseChangeInternalHomIso F M' N').hom =
      (baseChangeInternalHomIso F M N).hom ≫
        Hom.internalHomMap (Hom.baseChange F f) (Hom.baseChange F g) := by
  let := F.toRingHom.toAlgebra
  apply hom_ext
  exact LinearMap.ext (homBaseChangeEquiv_internalHomMap (S := D.R) f.toLinearMap g.toLinearMap)

/-- Scalar extension commutes naturally with the internal-Hom bifunctor. -/
@[simps! hom_app inv_app]
noncomputable def baseChangeInternalHomNatIso :
    internalHomFunctor.{u, w, x} C ⋙ baseChangeFunctor F ≅
      (baseChangeFunctor F).op.prod (baseChangeFunctor F) ⋙ internalHomFunctor D :=
  NatIso.ofComponents (fun X => baseChangeInternalHomIso F X.1.unop X.2)
    (fun f => baseChangeInternalHomIso_naturality F f.1.unop f.2)

/-- The carrier comparison for linear duals. -/
noncomputable def baseChangeDualLinearEquiv :
    (M.dual.baseChange F).M ≃ₗ[D.R] (M.baseChange F).dual.M :=
  letI := F.toRingHom.toAlgebra
  dualBaseChangeEquiv D.R

/-- Evaluation of the dual comparison is Hom comparison followed by the tensor unit. -/
lemma baseChangeDualLinearEquiv_apply (z : (M.dual.baseChange F).M) (x : (M.baseChange F).M) :
    (show Module.Dual D.R (M.baseChange F).M from
      baseChangeDualLinearEquiv F M z) x =
      (letI := F.toRingHom.toAlgebra
       AlgebraTensorModule.rid C.R D.R D.R
         (homBaseChangeEquiv (R := C.R) (M := M.M) (N := C.R) D.R z x)) :=
  rfl

/-- The dual scalar-extension equivalence evaluated on pure tensors. -/
lemma baseChangeDualLinearEquiv_tmul_apply
    (s t : D.R) (f : Module.Dual C.R M.M) (m : M.M) :
    (show Module.Dual D.R (M.baseChange F).M from
      baseChangeDualLinearEquiv F M (s ⊗ₜ[C.R,F.toRingHom] f))
      (t ⊗ₜ[C.R,F.toRingHom] m) = F.toRingHom (f m) * (s * t) := by
  let := F.toRingHom.toAlgebra
  exact dualBaseChangeEquiv_tmul_apply D.R s t f m

end Carriers

-- The dual over `C` can enlarge the module universe. Both sides of the categorical
-- comparison live in the same universe when the source module universe contains `C.R`.
variable (M : SemilinearModule.{u, max u w} C)

/-- Scalar extension commutes with linear duality. -/
noncomputable def baseChangeDualIso :
    M.dual.baseChange F ≅ (M.baseChange F).dual := by
  refine isoOfLinearEquiv (baseChangeDualLinearEquiv F M) fun z => ?_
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
    (baseChangeDualIso F M).hom.toLinearMap = (baseChangeDualLinearEquiv F M).toLinearMap := rfl

@[simp]
lemma baseChangeDualIso_inv_toLinearMap :
    (baseChangeDualIso F M).inv.toLinearMap =
      (baseChangeDualLinearEquiv F M).symm.toLinearMap := rfl

/-- The dual scalar-extension comparison is natural with respect to dual morphisms. -/
lemma baseChangeDualIso_naturality {M N : SemilinearModule.{u, max u w} C} (f : M ⟶ N) :
    Hom.baseChange F f.dual ≫ (baseChangeDualIso F M).hom =
      (baseChangeDualIso F N).hom ≫ (Hom.baseChange F f).dual := by
  let := F.toRingHom.toAlgebra
  apply hom_ext
  exact LinearMap.ext (dualBaseChangeEquiv_dualMap D.R f.toLinearMap)

/-- Scalar extension commutes naturally with the contravariant dual functor. -/
@[simps! hom_app inv_app]
noncomputable def baseChangeDualNatIso :
    dualFunctor.{u, max u w} C ⋙ baseChangeFunctor F ≅
      (baseChangeFunctor F).op ⋙ dualFunctor D :=
  NatIso.ofComponents (fun M => baseChangeDualIso F M.unop)
    (fun f => baseChangeDualIso_naturality F f.unop)

end Novikov.Isocrystal.Abstract.SemilinearModule
