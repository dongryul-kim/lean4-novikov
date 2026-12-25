module

public import Novikov.Isocrystal.Dual
public import Novikov.Isocrystal.Abstract.DualBaseChange -- shake: keep (direct API dependency)

/-!
# Duality and internal Hom under coefficient base change

This file specializes the generic semilinear scalar-extension comparisons to
Novikov isocrystals over real Novikov-series coefficient rings.

## Main declarations

* `NovikovIsocrystal.baseChangeInternalHomIso`: coefficient base change commutes
  with internal Hom.
* `NovikovIsocrystal.baseChangeDualIso`: coefficient base change commutes with
  duality.
-/

@[expose] public section

open CategoryTheory

namespace Novikov

open Isocrystal.Abstract

universe u v w

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {A : Type u} [CommRing A]

namespace NovikovIsocrystal

/-- The carrier equivalence comparing coefficient base change of an internal
Hom with the internal Hom of the base changes. -/
noncomputable def baseChangeInternalHomLinearEquiv
    {B : Type w} [CommRing B] (q : A →+* B)
    (M N : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    (baseChange.{u, w, max u (max v w)} q
      (NovikovIsocrystal.internalHom.{u, max u (max v w), max u (max v w)} M N)).M
        ≃ₗ[RealNovikovSeries B]
      (NovikovIsocrystal.internalHom.{w, max u (max v w), max u (max v w)}
        (baseChange.{u, w, max u (max v w)} q M)
        (baseChange.{u, w, max u (max v w)} q N)).M :=
  SemilinearModule.baseChangeInternalHomLinearEquiv.{u, v, w}
    (realNovikovRingWithAutHom q) M.toSemilinearModule N.toSemilinearModule

/-- The internal-Hom coefficient-base-change equivalence evaluated on pure
tensors. -/
lemma baseChangeInternalHomLinearEquiv_tmul_apply
    {B : Type w} [CommRing B] (q : A →+* B)
    (M N : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A)
    (s t : RealNovikovSeries B)
    (f : M.M →ₗ[RealNovikovSeries A] N.M) (m : M.M) :
    (show (baseChange.{u, w, max u (max v w)} q M).M →ₗ[RealNovikovSeries B]
        (baseChange.{u, w, max u (max v w)} q N).M from
      baseChangeInternalHomLinearEquiv.{u, v, w} q M N
        (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
          realNovikovSeriesAlgebra q
         s ⊗ₜ[RealNovikovSeries A] f))
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra q
       t ⊗ₜ[RealNovikovSeries A] m) =
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra q
       (s * t) ⊗ₜ[RealNovikovSeries A] f m) :=
  SemilinearModule.baseChangeInternalHomLinearEquiv_tmul_apply.{u, v, w}
    (realNovikovRingWithAutHom q) M.toSemilinearModule N.toSemilinearModule
      s t f m

/-- Coefficient base change commutes canonically with internal Hom. -/
noncomputable def baseChangeInternalHomIso
    {B : Type w} [CommRing B] (q : A →+* B)
    (M N : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    baseChange.{u, w, max u (max v w)} q
        (NovikovIsocrystal.internalHom.{u, max u (max v w), max u (max v w)} M N) ≅
      NovikovIsocrystal.internalHom.{w, max u (max v w), max u (max v w)}
        (baseChange.{u, w, max u (max v w)} q M)
        (baseChange.{u, w, max u (max v w)} q N) := by
  let e := SemilinearModule.baseChangeInternalHomIso.{u, v, w}
    (realNovikovRingWithAutHom q) M.toSemilinearModule N.toSemilinearModule
  exact
    { hom := e.hom.toNovikovIsocrystal
      inv := e.inv.toNovikovIsocrystal
      hom_inv_id := by
        apply hom_ext
        exact congrArg SemilinearModule.Hom.toLinearMap e.hom_inv_id
      inv_hom_id := by
        apply hom_ext
        exact congrArg SemilinearModule.Hom.toLinearMap e.inv_hom_id }

/-- The forward internal-Hom comparison has the canonical carrier map. -/
@[simp]
lemma baseChangeInternalHomIso_hom_toLinearMap
    {B : Type w} [CommRing B] (q : A →+* B)
    (M N : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    (baseChangeInternalHomIso.{u, v, w} q M N).hom.toLinearMap =
      (baseChangeInternalHomLinearEquiv.{u, v, w} q M N).toLinearMap :=
  rfl

/-- The inverse internal-Hom comparison has the inverse carrier map. -/
@[simp]
lemma baseChangeInternalHomIso_inv_toLinearMap
    {B : Type w} [CommRing B] (q : A →+* B)
    (M N : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    (baseChangeInternalHomIso.{u, v, w} q M N).inv.toLinearMap =
      (baseChangeInternalHomLinearEquiv.{u, v, w} q M N).symm.toLinearMap :=
  rfl

/-- The internal-Hom coefficient-base-change comparison is natural under
simultaneous precomposition and postcomposition. -/
lemma baseChangeInternalHomIso_naturality
    {B : Type w} [CommRing B] (q : A →+* B)
    {M' M N N' : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A}
    (f : M' ⟶ M) (g : N ⟶ N') :
    baseChangeMap q (Hom.internalHomMap f g) ≫
        (baseChangeInternalHomIso.{u, v, w} q M' N').hom =
      (baseChangeInternalHomIso.{u, v, w} q M N).hom ≫
        Hom.internalHomMap (baseChangeMap q f) (baseChangeMap q g) := by
  apply hom_ext
  exact congrArg SemilinearModule.Hom.toLinearMap
    (SemilinearModule.baseChangeInternalHomIso_naturality.{u, v, w}
      (realNovikovRingWithAutHom q) f.toSemilinearModule g.toSemilinearModule)

/-- The carrier equivalence comparing coefficient base change of a dual with
the dual of the base change. -/
noncomputable def baseChangeDualLinearEquiv
    {B : Type w} [CommRing B] (q : A →+* B)
    (M : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    (baseChange.{u, w, max u (max v w)} q M.dual).M ≃ₗ[RealNovikovSeries B]
      (baseChange.{u, w, max u (max v w)} q M).dual.M :=
  SemilinearModule.baseChangeDualLinearEquiv.{u, v, w}
    (realNovikovRingWithAutHom q) M.toSemilinearModule

/-- Evaluation through the dual coefficient-base-change equivalence reduces to
the generic Hom/base-change pairing. -/
lemma baseChangeDualLinearEquiv_apply
    {B : Type w} [CommRing B] (q : A →+* B)
    (M : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A)
    (z : (baseChange.{u, w, max u (max v w)} q M.dual).M)
    (x : (baseChange.{u, w, max u (max v w)} q M).M) :
    (show Module.Dual (RealNovikovSeries B)
        (baseChange.{u, w, max u (max v w)} q M).M from
      baseChangeDualLinearEquiv.{u, v, w} q M z) x =
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra q
       (TensorProduct.AlgebraTensorModule.rid
          (RealNovikovSeries A) (RealNovikovSeries B) (RealNovikovSeries B))
        ((Novikov.Miscellany.homBaseChangeEquiv
          (R := RealNovikovSeries A) (M := M.M)
          (N := RealNovikovSeries A) (RealNovikovSeries B) z) x)) :=
  SemilinearModule.baseChangeDualLinearEquiv_apply.{u, v, w}
    (realNovikovRingWithAutHom q) M.toSemilinearModule z x

/-- The dual coefficient-base-change equivalence evaluated on pure tensors. -/
lemma baseChangeDualLinearEquiv_tmul_apply
    {B : Type w} [CommRing B] (q : A →+* B)
    (M : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A)
    (s t : RealNovikovSeries B)
    (f : Module.Dual (RealNovikovSeries A) M.M) (m : M.M) :
    (show Module.Dual (RealNovikovSeries B)
        (baseChange.{u, w, max u (max v w)} q M).M from
      baseChangeDualLinearEquiv.{u, v, w} q M
        (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
          realNovikovSeriesAlgebra q
         s ⊗ₜ[RealNovikovSeries A] (show M.dual.M from f)))
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra q
       t ⊗ₜ[RealNovikovSeries A] m) =
      mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) q (f m) * (s * t) :=
  SemilinearModule.baseChangeDualLinearEquiv_tmul_apply.{u, v, w}
    (realNovikovRingWithAutHom q) M.toSemilinearModule s t f m

/-- Coefficient base change commutes canonically with duality. -/
noncomputable def baseChangeDualIso
    {B : Type w} [CommRing B] (q : A →+* B)
    (M : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    baseChange.{u, w, max u (max v w)} q M.dual ≅
      (baseChange.{u, w, max u (max v w)} q M).dual := by
  let e := SemilinearModule.baseChangeDualIso.{u, v, w}
    (realNovikovRingWithAutHom q) M.toSemilinearModule
  exact
    { hom := e.hom.toNovikovIsocrystal
      inv := e.inv.toNovikovIsocrystal
      hom_inv_id := by
        apply hom_ext
        exact congrArg SemilinearModule.Hom.toLinearMap e.hom_inv_id
      inv_hom_id := by
        apply hom_ext
        exact congrArg SemilinearModule.Hom.toLinearMap e.inv_hom_id }

/-- The forward dual comparison has the canonical carrier map. -/
@[simp]
lemma baseChangeDualIso_hom_toLinearMap
    {B : Type w} [CommRing B] (q : A →+* B)
    (M : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    (baseChangeDualIso.{u, v, w} q M).hom.toLinearMap =
      (baseChangeDualLinearEquiv.{u, v, w} q M).toLinearMap :=
  rfl

/-- The inverse dual comparison has the inverse carrier map. -/
@[simp]
lemma baseChangeDualIso_inv_toLinearMap
    {B : Type w} [CommRing B] (q : A →+* B)
    (M : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A) :
    (baseChangeDualIso.{u, v, w} q M).inv.toLinearMap =
      (baseChangeDualLinearEquiv.{u, v, w} q M).symm.toLinearMap :=
  rfl

/-- The dual coefficient-base-change comparison is natural for dual
morphisms. -/
lemma baseChangeDualIso_naturality
    {B : Type w} [CommRing B] (q : A →+* B)
    {M N : NovikovIsocrystal.{u, max u (max v w)} (Λ := Λ) A}
    (f : M ⟶ N) :
    baseChangeMap q f.dual ≫ (baseChangeDualIso.{u, v, w} q M).hom =
      (baseChangeDualIso.{u, v, w} q N).hom ≫
        (baseChangeMap q f).dual := by
  apply hom_ext
  exact congrArg SemilinearModule.Hom.toLinearMap
    (SemilinearModule.baseChangeDualIso_naturality.{u, v, w}
      (realNovikovRingWithAutHom q) f.toSemilinearModule)


end NovikovIsocrystal

end Novikov
