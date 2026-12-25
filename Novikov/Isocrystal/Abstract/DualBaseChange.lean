module

public import Novikov.Isocrystal.Abstract.BaseChange
public import Novikov.Isocrystal.Abstract.Dual

/-!
# Duality and internal Hom under semilinear scalar extension

This file compares scalar extension of internal Homs and duals with the
corresponding constructions after scalar extension. Carrier comparisons use the
generic finite-projective Hom/base-change equivalence.

## Main declarations

* `SemilinearModule.baseChangeInternalHomIso`: scalar extension commutes with
  internal Hom.
* `SemilinearModule.baseChangeDualIso`: scalar extension commutes with duality.
-/

@[expose] public section

open CategoryTheory

namespace Novikov.Isocrystal.Abstract

open Novikov.LinearAlgebra

universe u v w

namespace SemilinearModule

variable {C : RingWithAut.{u}} {D : RingWithAut.{w}}

private lemma baseChange_semilinearAut_symm_tmul
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C)
    (s : D.R) (m : M.M) :
    (baseChange.{u, w, max u (max v w)} F M).semilinearAut.symm
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       s ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       D.σ.symm s ⊗ₜ[C.R] M.semilinearAut.symm m) := by
  let : Algebra C.R D.R := F.toRingHom.toAlgebra
  apply (baseChange.{u, w, max u (max v w)} F M).semilinearAut.injective
  erw [LinearEquiv.apply_symm_apply]

/-- The carrier equivalence comparing scalar extension of an internal Hom with
the internal Hom of the scalar extensions. -/
noncomputable def baseChangeInternalHomLinearEquiv
    (F : RingWithAut.Hom C D)
    (M N : SemilinearModule.{u, max u (max v w)} C) :
    (baseChange.{u, w, max u (max v w)} F
      (internalHom.{u, max u (max v w), max u (max v w)} M N)).M ≃ₗ[D.R]
      (internalHom.{w, max u (max v w), max u (max v w)}
        (baseChange.{u, w, max u (max v w)} F M)
        (baseChange.{u, w, max u (max v w)} F N)).M := by
  letI : Algebra C.R D.R := F.toRingHom.toAlgebra
  exact homBaseChangeEquiv D.R

/-- The internal-Hom scalar-extension equivalence evaluated on pure tensors. -/
lemma baseChangeInternalHomLinearEquiv_tmul_apply
    (F : RingWithAut.Hom C D)
    (M N : SemilinearModule.{u, max u (max v w)} C)
    (s t : D.R) (f : M.M →ₗ[C.R] N.M) (m : M.M) :
    (show (baseChange.{u, w, max u (max v w)} F M).M →ₗ[D.R]
        (baseChange.{u, w, max u (max v w)} F N).M from
      baseChangeInternalHomLinearEquiv.{u, v, w} F M N
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         s ⊗ₜ[C.R] f))
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       t ⊗ₜ[C.R] m) =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       (s * t) ⊗ₜ[C.R] f m) := by
  let : Algebra C.R D.R := F.toRingHom.toAlgebra
  let H := homBaseChangeEquiv (R := C.R) (M := M.M) (N := N.M) D.R
  change H (s ⊗ₜ[C.R] f) (t ⊗ₜ[C.R] m) =
    (s * t) ⊗ₜ[C.R] f m
  calc
    H (s ⊗ₜ[C.R] f) (t ⊗ₜ[C.R] m) =
        (s • LinearMap.baseChange D.R f) (t ⊗ₜ[C.R] m) := by
      exact congrArg (fun L => L (t ⊗ₜ[C.R] m))
        (homBaseChangeEquiv_tmul D.R s f)
    _ = (s * t) ⊗ₜ[C.R] f m := by
      simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul]
      rw [TensorProduct.smul_tmul', smul_eq_mul]

private lemma baseChangeInternalHomLinearEquiv_commute
    (F : RingWithAut.Hom C D)
    (M N : SemilinearModule.{u, max u (max v w)} C)
    (z : (baseChange.{u, w, max u (max v w)} F
      (internalHom.{u, max u (max v w), max u (max v w)} M N)).M) :
    (internalHom.{w, max u (max v w), max u (max v w)}
      (baseChange.{u, w, max u (max v w)} F M)
      (baseChange.{u, w, max u (max v w)} F N)).semilinearAut
        (baseChangeInternalHomLinearEquiv.{u, v, w} F M N z) =
      baseChangeInternalHomLinearEquiv.{u, v, w} F M N
        ((baseChange.{u, w, max u (max v w)} F
          (internalHom.{u, max u (max v w), max u (max v w)} M N)).semilinearAut z) := by
  let : Algebra C.R D.R := F.toRingHom.toAlgebra
  let X := baseChange.{u, w, max u (max v w)} F
    (internalHom.{u, max u (max v w), max u (max v w)} M N)
  let BM := baseChange.{u, w, max u (max v w)} F M
  let BN := baseChange.{u, w, max u (max v w)} F N
  let Y := internalHom.{w, max u (max v w), max u (max v w)} BM BN
  let H := homBaseChangeEquiv (R := C.R) (M := M.M) (N := N.M) D.R
  let sourceF : TensorProduct C.R D.R (M.M →ₗ[C.R] N.M) →+
      TensorProduct C.R D.R (M.M →ₗ[C.R] N.M) := by
    change X.M →+ X.M
    exact X.semilinearAut.toAddEquiv.toAddMonoidHom
  let targetF : (TensorProduct C.R D.R M.M →ₗ[D.R]
      TensorProduct C.R D.R N.M) →+
      (TensorProduct C.R D.R M.M →ₗ[D.R]
        TensorProduct C.R D.R N.M) := by
    change Y.M →+ Y.M
    exact Y.semilinearAut.toAddEquiv.toAddMonoidHom
  let lhs : TensorProduct C.R D.R (M.M →ₗ[C.R] N.M) →+
      (TensorProduct C.R D.R M.M →ₗ[D.R]
        TensorProduct C.R D.R N.M) :=
    targetF.comp H.toLinearMap.toAddMonoidHom
  let rhs : TensorProduct C.R D.R (M.M →ₗ[C.R] N.M) →+
      (TensorProduct C.R D.R M.M →ₗ[D.R]
        TensorProduct C.R D.R N.M) :=
    H.toLinearMap.toAddMonoidHom.comp sourceF
  let y : TensorProduct C.R D.R (M.M →ₗ[C.R] N.M) := z
  change lhs y = rhs y
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ hy₁ hy₂ => rw [lhs.map_add, rhs.map_add, hy₁, hy₂]
  | tmul s f =>
      let hY : Y.M := by
        change TensorProduct C.R D.R M.M →ₗ[D.R] TensorProduct C.R D.R N.M
        exact H (s ⊗ₜ[C.R] f)
      let zX : X.M := by
        change TensorProduct C.R D.R (M.M →ₗ[C.R] N.M)
        exact s ⊗ₜ[C.R] f
      let L : TensorProduct C.R D.R M.M →ₗ[D.R] TensorProduct C.R D.R N.M := by
        change Y.M
        exact Y.semilinearAut hY
      let K : TensorProduct C.R D.R M.M →ₗ[D.R] TensorProduct C.R D.R N.M :=
        H (show TensorProduct C.R D.R (M.M →ₗ[C.R] N.M) from
          X.semilinearAut zX)
      change L = K
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
      | tmul t m =>
          dsimp only [L, K]
          change (show BM.M →ₗ[D.R] BN.M from Y.semilinearAut hY)
              (t ⊗ₜ[C.R] m) =
            (H (show TensorProduct C.R D.R (M.M →ₗ[C.R] N.M) from
              X.semilinearAut zX)) (t ⊗ₜ[C.R] m)
          erw [internalHom_semilinearAut_apply, baseChange_semilinearAut_symm_tmul.{u, v, w}]
          dsimp only [hY]
          rw [homBaseChangeEquiv_tmul]
          change BN.semilinearAut
              ((s • LinearMap.baseChange D.R f)
                (D.σ.symm t ⊗ₜ[C.R] M.semilinearAut.symm m)) = _
          simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul]
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          rw [baseChange_semilinearAut_tmul]
          have hX : X.semilinearAut zX =
              (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
               D.σ s ⊗ₜ[C.R]
                (internalHom.{u, max u (max v w), max u (max v w)} M N).semilinearAut f) := by
            dsimp only [X, zX]
            exact baseChange_semilinearAut_tmul F
              (internalHom.{u, max u (max v w), max u (max v w)} M N) s f
          rw [hX]
          change (D.σ (s * D.σ.symm t) ⊗ₜ[C.R]
              N.semilinearAut (f (M.semilinearAut.symm m)) :
                TensorProduct C.R D.R N.M) =
            (H (D.σ s ⊗ₜ[C.R]
              (internalHom.{u, max u (max v w), max u (max v w)} M N).semilinearAut f))
                (t ⊗ₜ[C.R] m)
          erw [homBaseChangeEquiv_tmul]
          rw [LinearMap.smul_apply]
          erw [LinearMap.baseChange_tmul, internalHom_semilinearAut_apply]
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          rw [map_mul, D.σ.apply_symm_apply]

/-- Scalar extension commutes with internal Hom. -/
noncomputable def baseChangeInternalHomIso
    (F : RingWithAut.Hom C D)
    (M N : SemilinearModule.{u, max u (max v w)} C) :
    baseChange.{u, w, max u (max v w)} F
        (internalHom.{u, max u (max v w), max u (max v w)} M N) ≅
      internalHom.{w, max u (max v w), max u (max v w)}
        (baseChange.{u, w, max u (max v w)} F M)
        (baseChange.{u, w, max u (max v w)} F N) :=
  let e := baseChangeInternalHomLinearEquiv.{u, v, w} F M N
  { hom :=
      { toLinearMap := e.toLinearMap
        commute := by exact baseChangeInternalHomLinearEquiv_commute.{u, v, w} F M N }
    inv :=
      { toLinearMap := e.symm.toLinearMap
        commute := by
          intro y
          apply e.injective
          calc
            e ((baseChange F (internalHom M N)).semilinearAut (e.symm y)) =
                (internalHom (baseChange F M) (baseChange F N)).semilinearAut
                  (e (e.symm y)) :=
              (baseChangeInternalHomLinearEquiv_commute.{u, v, w} F M N (e.symm y)).symm
            _ = (internalHom (baseChange F M) (baseChange F N)).semilinearAut y :=
              congrArg _ (e.apply_symm_apply y)
            _ = e (e.symm
                ((internalHom (baseChange F M) (baseChange F N)).semilinearAut y)) :=
              (e.apply_symm_apply _).symm }
    hom_inv_id := by
      apply hom_ext
      apply LinearMap.ext
      exact e.symm_apply_apply
    inv_hom_id := by
      apply hom_ext
      apply LinearMap.ext
      exact e.apply_symm_apply }

/-- The forward internal-Hom comparison has the canonical carrier map. -/
@[simp]
lemma baseChangeInternalHomIso_hom_toLinearMap
    (F : RingWithAut.Hom C D)
    (M N : SemilinearModule.{u, max u (max v w)} C) :
    (baseChangeInternalHomIso.{u, v, w} F M N).hom.toLinearMap =
      (baseChangeInternalHomLinearEquiv.{u, v, w} F M N).toLinearMap :=
  rfl

/-- The inverse internal-Hom comparison has the inverse carrier map. -/
@[simp]
lemma baseChangeInternalHomIso_inv_toLinearMap
    (F : RingWithAut.Hom C D)
    (M N : SemilinearModule.{u, max u (max v w)} C) :
    (baseChangeInternalHomIso.{u, v, w} F M N).inv.toLinearMap =
      (baseChangeInternalHomLinearEquiv.{u, v, w} F M N).symm.toLinearMap :=
  rfl

/-- The internal-Hom scalar-extension comparison is natural under simultaneous
precomposition and postcomposition. -/
lemma baseChangeInternalHomIso_naturality
    (F : RingWithAut.Hom C D)
    {M' M N N' : SemilinearModule.{u, max u (max v w)} C}
    (f : M' ⟶ M) (g : N ⟶ N') :
    Hom.baseChange F (Hom.internalHomMap f g) ≫
        (baseChangeInternalHomIso.{u, v, w} F M' N').hom =
      (baseChangeInternalHomIso.{u, v, w} F M N).hom ≫
        Hom.internalHomMap (Hom.baseChange F f) (Hom.baseChange F g) := by
  let : Algebra C.R D.R := F.toRingHom.toAlgebra
  apply hom_ext
  apply LinearMap.ext
  intro z
  exact Novikov.LinearAlgebra.homBaseChangeEquiv_internalHomMap
    f.toLinearMap g.toLinearMap z

/-- The carrier equivalence comparing scalar extension of a dual with the dual
of the scalar extension. -/
noncomputable def baseChangeDualLinearEquiv
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C) :
    (baseChange.{u, w, max u (max v w)} F M.dual).M ≃ₗ[D.R]
      (baseChange.{u, w, max u (max v w)} F M).dual.M := by
  letI : Algebra C.R D.R := F.toRingHom.toAlgebra
  let H := homBaseChangeEquiv
    (R := C.R) (M := M.M) (N := C.R) D.R
  let e : TensorProduct C.R D.R C.R ≃ₗ[D.R] D.R :=
    TensorProduct.AlgebraTensorModule.rid C.R D.R D.R
  exact H.trans e.congrRight

/-- Evaluation through the dual scalar-extension equivalence is evaluation
through `homBaseChangeEquiv` followed by the tensor-unit equivalence. -/
lemma baseChangeDualLinearEquiv_apply
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C)
    (z : (baseChange.{u, w, max u (max v w)} F M.dual).M)
    (x : (baseChange.{u, w, max u (max v w)} F M).M) :
    (show Module.Dual D.R (baseChange.{u, w, max u (max v w)} F M).M from
      baseChangeDualLinearEquiv.{u, v, w} F M z) x =
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       (TensorProduct.AlgebraTensorModule.rid C.R D.R D.R)
        ((homBaseChangeEquiv (R := C.R) (M := M.M) (N := C.R) D.R z) x)) :=
  rfl

/-- The dual scalar-extension equivalence evaluated on pure tensors. -/
lemma baseChangeDualLinearEquiv_tmul_apply
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C)
    (s t : D.R) (f : Module.Dual C.R M.M) (m : M.M) :
    (show Module.Dual D.R (baseChange.{u, w, max u (max v w)} F M).M from
      baseChangeDualLinearEquiv.{u, v, w} F M
        (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
         s ⊗ₜ[C.R] (show M.dual.M from f)))
      (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
       t ⊗ₜ[C.R] m) = F.toRingHom (f m) * (s * t) := by
  let : Algebra C.R D.R := F.toRingHom.toAlgebra
  let H := homBaseChangeEquiv
    (R := C.R) (M := M.M) (N := C.R) D.R
  let e := TensorProduct.AlgebraTensorModule.rid C.R D.R D.R
  change e (H (s ⊗ₜ[C.R] f) (t ⊗ₜ[C.R] m)) =
    F.toRingHom (f m) * (s * t)
  calc
    e (H (s ⊗ₜ[C.R] f) (t ⊗ₜ[C.R] m)) =
        e ((s • LinearMap.baseChange D.R f) (t ⊗ₜ[C.R] m)) := by
      exact congrArg (fun L => e (L (t ⊗ₜ[C.R] m)))
        (homBaseChangeEquiv_tmul D.R s f)
    _ = F.toRingHom (f m) * (s * t) := by
      simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul]
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      rw [TensorProduct.AlgebraTensorModule.rid_tmul]
      rfl

private lemma baseChangeDualLinearEquiv_commute
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C)
    (z : (baseChange.{u, w, max u (max v w)} F M.dual).M) :
    (baseChange.{u, w, max u (max v w)} F M).dual.semilinearAut
        (baseChangeDualLinearEquiv.{u, v, w} F M z) =
      baseChangeDualLinearEquiv.{u, v, w} F M
        ((baseChange.{u, w, max u (max v w)} F M.dual).semilinearAut z) := by
  let : Algebra C.R D.R := F.toRingHom.toAlgebra
  let X := baseChange.{u, w, max u (max v w)} F M.dual
  let BM := baseChange.{u, w, max u (max v w)} F M
  let Y := BM.dual
  let E := baseChangeDualLinearEquiv.{u, v, w} F M
  let sourceF : TensorProduct C.R D.R (Module.Dual C.R M.M) →+
      TensorProduct C.R D.R (Module.Dual C.R M.M) := by
    change X.M →+ X.M
    exact X.semilinearAut.toAddEquiv.toAddMonoidHom
  let targetF : Module.Dual D.R (TensorProduct C.R D.R M.M) →+
      Module.Dual D.R (TensorProduct C.R D.R M.M) := by
    change Y.M →+ Y.M
    exact Y.semilinearAut.toAddEquiv.toAddMonoidHom
  let lhs : TensorProduct C.R D.R (Module.Dual C.R M.M) →+
      Module.Dual D.R (TensorProduct C.R D.R M.M) :=
    targetF.comp E.toLinearMap.toAddMonoidHom
  let rhs : TensorProduct C.R D.R (Module.Dual C.R M.M) →+
      Module.Dual D.R (TensorProduct C.R D.R M.M) :=
    E.toLinearMap.toAddMonoidHom.comp sourceF
  let y : TensorProduct C.R D.R (Module.Dual C.R M.M) := z
  change lhs y = rhs y
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ hy₁ hy₂ => rw [lhs.map_add, rhs.map_add, hy₁, hy₂]
  | tmul s f =>
      let fD : M.dual.M := by
        change Module.Dual C.R M.M
        exact f
      let fY : Y.M := by
        change Module.Dual D.R (TensorProduct C.R D.R M.M)
        exact E (s ⊗ₜ[C.R] fD)
      let zX : X.M := by
        change TensorProduct C.R D.R (Module.Dual C.R M.M)
        exact s ⊗ₜ[C.R] fD
      let zXF : X.M := X.semilinearAut zX
      let kY : Y.M := E zXF
      let L : Module.Dual D.R (TensorProduct C.R D.R M.M) := by
        change Y.M
        exact Y.semilinearAut fY
      let K : Module.Dual D.R (TensorProduct C.R D.R M.M) := by
        change Y.M
        exact kY
      change L = K
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
      | tmul t m =>
          dsimp only [L, K]
          change (show Module.Dual D.R BM.M from Y.semilinearAut fY)
              (t ⊗ₜ[C.R] m) =
            (show Module.Dual D.R BM.M from kY) (t ⊗ₜ[C.R] m)
          erw [dual_semilinearAut_apply, baseChange_semilinearAut_symm_tmul.{u, v, w}]
          have hpL :
              (show Module.Dual D.R BM.M from fY)
                  (D.σ.symm t ⊗ₜ[C.R] M.semilinearAut.symm m) =
                F.toRingHom (f (M.semilinearAut.symm m)) *
                  (s * D.σ.symm t) := by
            dsimp only [fY, fD]
            exact baseChangeDualLinearEquiv_tmul_apply.{u, v, w}
              F M s (D.σ.symm t) f (M.semilinearAut.symm m)
          rw [hpL]
          have hX : X.semilinearAut zX =
              (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
               D.σ s ⊗ₜ[C.R] M.dual.semilinearAut fD) := by
            dsimp only [X, zX]
            exact baseChange_semilinearAut_tmul F M.dual s fD
          have hk : kY = E
              (letI : Algebra C.R D.R := F.toRingHom.toAlgebra
               D.σ s ⊗ₜ[C.R] M.dual.semilinearAut fD) := by
            dsimp only [kY, zXF]
            exact congrArg E hX
          have hpR :
              (show Module.Dual D.R BM.M from kY) (t ⊗ₜ[C.R] m) =
                F.toRingHom
                    ((show Module.Dual C.R M.M from M.dual.semilinearAut fD) m) *
                  (D.σ s * t) := by
            rw [hk]
            exact baseChangeDualLinearEquiv_tmul_apply.{u, v, w} F M
              (D.σ s) t
              (show Module.Dual C.R M.M from M.dual.semilinearAut fD) m
          rw [hpR]
          erw [dual_semilinearAut_apply]
          dsimp only [fD]
          rw [map_mul, map_mul, D.σ.apply_symm_apply]
          rw [F.intertwines.apply]
          rfl

/-- Scalar extension commutes with linear duality. -/
noncomputable def baseChangeDualIso
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C) :
    baseChange.{u, w, max u (max v w)} F M.dual ≅
      (baseChange.{u, w, max u (max v w)} F M).dual :=
  let e := baseChangeDualLinearEquiv.{u, v, w} F M
  { hom :=
      { toLinearMap := e.toLinearMap
        commute := by exact baseChangeDualLinearEquiv_commute.{u, v, w} F M }
    inv :=
      { toLinearMap := e.symm.toLinearMap
        commute := by
          intro y
          apply e.injective
          calc
            e ((baseChange F M.dual).semilinearAut (e.symm y)) =
                (baseChange F M).dual.semilinearAut (e (e.symm y)) :=
              (baseChangeDualLinearEquiv_commute.{u, v, w} F M (e.symm y)).symm
            _ = (baseChange F M).dual.semilinearAut y :=
              congrArg _ (e.apply_symm_apply y)
            _ = e (e.symm ((baseChange F M).dual.semilinearAut y)) :=
              (e.apply_symm_apply _).symm }
    hom_inv_id := by
      apply hom_ext
      apply LinearMap.ext
      exact e.symm_apply_apply
    inv_hom_id := by
      apply hom_ext
      apply LinearMap.ext
      exact e.apply_symm_apply }

/-- The forward dual comparison has the canonical carrier map. -/
@[simp]
lemma baseChangeDualIso_hom_toLinearMap
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C) :
    (baseChangeDualIso.{u, v, w} F M).hom.toLinearMap =
      (baseChangeDualLinearEquiv.{u, v, w} F M).toLinearMap :=
  rfl

/-- The inverse dual comparison has the inverse carrier map. -/
@[simp]
lemma baseChangeDualIso_inv_toLinearMap
    (F : RingWithAut.Hom C D)
    (M : SemilinearModule.{u, max u (max v w)} C) :
    (baseChangeDualIso.{u, v, w} F M).inv.toLinearMap =
      (baseChangeDualLinearEquiv.{u, v, w} F M).symm.toLinearMap :=
  rfl

/-- The dual scalar-extension comparison is natural with respect to dual
morphisms. -/
lemma baseChangeDualIso_naturality
    (F : RingWithAut.Hom C D)
    {M N : SemilinearModule.{u, max u (max v w)} C} (f : M ⟶ N) :
    Hom.baseChange F f.dual ≫ (baseChangeDualIso.{u, v, w} F M).hom =
      (baseChangeDualIso.{u, v, w} F N).hom ≫
        (Hom.baseChange F f).dual := by
  let : Algebra C.R D.R := F.toRingHom.toAlgebra
  apply hom_ext
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro x
  let HM := homBaseChangeEquiv
    (R := C.R) (M := M.M) (N := C.R) D.R
  let HN := homBaseChangeEquiv
    (R := C.R) (M := N.M) (N := C.R) D.R
  let e := TensorProduct.AlgebraTensorModule.rid C.R D.R D.R
  change e (HM (LinearMap.baseChange D.R f.toLinearMap.dualMap z) x) =
    e (HN z ((LinearMap.baseChange D.R f.toLinearMap) x))
  have hpre := homBaseChangeEquiv_precomp
    (R := C.R) (S := D.R) f.toLinearMap z
  have happ := LinearMap.congr_fun hpre x
  exact congrArg e happ


end SemilinearModule
end Novikov.Isocrystal.Abstract
