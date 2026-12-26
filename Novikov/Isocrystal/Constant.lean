module

public import Novikov.Isocrystal.Basic -- shake: keep (concrete isocrystals)
public import Novikov.Isocrystal.Abstract.Category -- shake: keep (fixed sections)
public import Novikov.Isocrystal.Abstract.Constant -- shake: keep (constant objects)
public import Novikov.Isocrystal.Abstract.ConstantFullFaithful
public import Novikov.Isocrystal.Abstract.Dual -- shake: keep (duality and internal Hom)
public import Novikov.LinearAlgebra.BaseChange.Hom -- shake: keep (Hom comparison)
public import Novikov.LinearAlgebra.Projective -- shake: keep (coefficient modules)
public import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (bundled Hom)
public import Novikov.Series.Basic -- shake: keep (coefficients and monomials)
public import Novikov.Series.Frobenius -- shake: keep (fixed coefficients)
public import Novikov.Series.Module.BaseChange -- shake: keep (base-change equivalence)
public import Novikov.Series.Module.Frobenius -- shake: keep (Frobenius compatibility)
public import Novikov.Series.OneVar.Basic -- shake: keep (real series)
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor -- shake: keep (additive functors)
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic -- shake: keep (flat tensor factors)
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
import Novikov.LinearAlgebra.BaseChange.Flat -- shake: keep (flat equalizers)
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Constant Novikov isocrystals

`NovikovIsocrystal.constantFunctor` extends finite projective modules to real Novikov series,
with Frobenius acting on the first factor. Its essential image defines `IsConstant`.
Full faithfulness follows from the fixed-ring theorem for semilinear modules. We use the
ambient coefficient action so the formulas on pure tensors hold definitionally.
`constantFixedSectionsEquiv` recovers the coefficient module from the Frobenius-fixed vectors.
Constant objects are closed under internal Hom and duality. By reflexivity, constancy can
also be tested on the dual.
-/

@[expose] public section

open CategoryTheory TensorProduct

namespace Novikov

open LinearAlgebra Isocrystal.Abstract

universe u v w

variable {Λ : ℝ} [Fact (Λ > 1)] {A : Type u} [CommRing A]

namespace Isocrystal.Abstract

/-- Real Novikov series as a ring with automorphism over its coefficient ring. -/
noncomputable abbrev realNovikovExtendedRingWithAut (A : Type u) [CommRing A] :
    ExtendedRingWithAut.{u, u} where
  toRingWithAut := realNovikovRingWithAut (Λ := Λ) A
  R₀ := A
  ι := algebraMap A (RealNovikovSeries A)
  fixes := ⟨RingHom.ext fun a => frobenius_algebraMap (Λ := Λ) a⟩

/-- The coefficient ring is exactly the Frobenius-fixed subring of real Novikov series. -/
theorem realNovikovExtendedRingWithAut_isFixedRing (A : Type u) [CommRing A] :
    (realNovikovExtendedRingWithAut (Λ := Λ) A).IsFixedRing := by
  constructor
  · intro a b hab
    apply Novikov.algebraMapNovikov_injective (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit)
    exact congrArg Subtype.val hab
  · rintro ⟨r, hr⟩
    change frobenius Λ r = r at hr
    obtain ⟨a, ha⟩ := (Novikov.frobenius_fixed_points r).mp hr
    exact ⟨a, Subtype.ext ha.symm⟩

end Isocrystal.Abstract

namespace NovikovIsocrystal

/-- Extend a coefficient module to real series with Frobenius acting on the first factor. -/
noncomputable def constant (P : FiniteProjectiveModule A) : NovikovIsocrystal (Λ := Λ) A :=
  let S := constantSemilinearModuleOfAlgebra (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl P
  -- Expose the tensor carrier so `simp` matches ordinary pure tensors at instance transparency.
  { S with M := RealNovikovSeries A ⊗[A] P.M }

@[simp]
lemma constant_frobeniusEquiv_tmul (P : FiniteProjectiveModule A) (r : RealNovikovSeries A)
    (p : P.M) : (constant (Λ := Λ) P).frobeniusEquiv (r ⊗ₜ[A] p) =
      frobeniusRingHom (Λ := Λ) r ⊗ₜ[A] p := rfl

/-- The constant-isocrystal functor on finite projective modules. -/
noncomputable def constantFunctor (A : Type u) [CommRing A] :
    FiniteProjectiveModule.{u, v} A ⥤ NovikovIsocrystal.{u, max u v} (Λ := Λ) A :=
  constantSemilinearModuleFunctorOfAlgebra (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl

lemma constantFunctor_obj (P : FiniteProjectiveModule A) :
    (constantFunctor (Λ := Λ) A).obj P = constant P := rfl

@[simp]
lemma constantFunctor_map_toLinearMap {P Q : FiniteProjectiveModule A} (f : P ⟶ Q) :
    ((constantFunctor (Λ := Λ) A).map f).toLinearMap = f.baseChange (RealNovikovSeries A) := rfl

@[simp]
lemma constantFunctor_map_apply {P Q : FiniteProjectiveModule A} (f : P ⟶ Q)
    (x : ((constantFunctor (Λ := Λ) A).obj P).M) :
    (constantFunctor (Λ := Λ) A).map f x = f.baseChange (RealNovikovSeries A) x := rfl

instance : (constantFunctor (Λ := Λ) A).Additive :=
  constantSemilinearModuleFunctorOfAlgebraAdditive (realNovikovExtendedRingWithAut A) rfl

/-- Full faithfulness of the constant-isocrystal functor. -/
@[no_expose]
noncomputable def constantFunctor.fullyFaithful : (constantFunctor (Λ := Λ) A).FullyFaithful :=
  constantSemilinearModuleFunctorOfAlgebra.fullyFaithful
    (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl (realNovikovExtendedRingWithAut_isFixedRing A)

instance : (constantFunctor (Λ := Λ) A).Full := constantFunctor.fullyFaithful.full

instance : (constantFunctor (Λ := Λ) A).Faithful := constantFunctor.fullyFaithful.faithful

/-- An isocrystal is constant if it belongs to the essential image of `constantFunctor`. -/
def IsConstant (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) : Prop :=
  (constantFunctor.{u, v} (Λ := Λ) A).essImage M

lemma isConstant_iff_exists (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    IsConstant.{u, v} M ↔ ∃ P : FiniteProjectiveModule.{u, v} A, Nonempty (M ≅ constant P) := by
  constructor <;> rintro ⟨P, ⟨e⟩⟩ <;> exact ⟨P, ⟨e.symm⟩⟩

lemma constant_isConstant (P : FiniteProjectiveModule.{u, v} A) :
    IsConstant (constant (Λ := Λ) P) :=
  (constantFunctor (Λ := Λ) A).obj_mem_essImage P

lemma isConstant_iff_of_iso {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A} (e : M ≅ N) :
    IsConstant.{u, v} M ↔ IsConstant.{u, v} N :=
  (constantFunctor.{u, v} (Λ := Λ) A).essImage.prop_iff_of_iso e

lemma IsConstant.of_iso {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (hM : IsConstant.{u, v} M) (e : M ≅ N) : IsConstant.{u, v} N :=
  (isConstant_iff_of_iso e).mp hM

/-! ## Frobenius-fixed vectors -/

/-- The Frobenius-fixed vectors, as a module over the coefficient ring. -/
noncomputable def fixedSubmodule (M : NovikovIsocrystal (Λ := Λ) A) :
    letI := Module.compHom M.M (algebraMap A (RealNovikovSeries A))
    Submodule A M.M :=
  M.fixedSectionsSubmodule (realNovikovExtendedRingWithAut (Λ := Λ) A)

@[simp]
lemma mem_fixedSubmodule {M : NovikovIsocrystal (Λ := Λ) A} (x : M.M) :
    x ∈ M.fixedSubmodule ↔ M.frobeniusEquiv x = x := Iff.rfl

@[simp]
lemma fixedSubmodule_toAddSubgroup (M : NovikovIsocrystal (Λ := Λ) A) :
    M.fixedSubmodule.toAddSubgroup = M.fixedSections := rfl

/-- The coefficient module is canonically isomorphic to the fixed vectors of its
constant isocrystal, via `p ↦ 1 ⊗ p`. -/
noncomputable def constantFixedSectionsEquiv (P : FiniteProjectiveModule.{u, v} A) :
    P.M ≃ₗ[A] (constant (Λ := Λ) P).fixedSubmodule :=
  constantSemilinearModuleFixedSectionsEquivOfAlgebra (realNovikovExtendedRingWithAut A)
    rfl (realNovikovExtendedRingWithAut_isFixedRing A) P

@[simp]
lemma coe_constantFixedSectionsEquiv_apply (P : FiniteProjectiveModule.{u, v} A) (p : P.M) :
    (constantFixedSectionsEquiv (Λ := Λ) P p).val = (1 : RealNovikovSeries A) ⊗ₜ[A] p := rfl

/-- On fixed sections a constant morphism acts by the original coefficient map. -/
lemma constantFixedSectionsEquiv_naturality {P Q : FiniteProjectiveModule.{u, v} A}
    (f : P ⟶ Q) (p : P.M) :
    ((constantFunctor (Λ := Λ) A).map f).mapFixedSections (constantFixedSectionsEquiv P p) =
      constantFixedSectionsEquiv Q ((show P.M →ₗ[A] Q.M from f) p) := rfl

/-- The fixed vectors of a constant isocrystal are finite projective, independently of a
chosen presentation as a constant extension. -/
theorem IsConstant.finite_projective_fixedSubmodule
    {M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A} (hM : IsConstant.{u, v} M) :
    Module.Finite A M.fixedSubmodule ∧ Module.Projective A M.fixedSubmodule := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  let l : P.M ≃ₗ[A] M.fixedSubmodule := (constantFixedSectionsEquiv (Λ := Λ) P).trans
    (SemilinearModule.fixedSectionsSubmoduleCongr (realNovikovExtendedRingWithAut A) e)
  exact ⟨Module.Finite.equiv l, Module.Projective.of_equiv l⟩

/-! ## The scalar isocrystal -/

/-- Extending the coefficient ring as a module over itself gives the scalar isocrystal. -/
noncomputable def constantSelfIso :
    constant (Λ := Λ) (FiniteProjectiveModule.self A) ≅
      SemilinearModule.scalar (realNovikovRingWithAut (Λ := Λ) A) :=
  (isoOfLinearEquiv (AlgebraTensorModule.rid A (RealNovikovSeries A) (RealNovikovSeries A)).symm
    fun _ => rfl).symm

@[simp]
lemma constantSelfIso_hom_tmul (r : RealNovikovSeries A) (a : A) :
    (constantSelfIso (Λ := Λ) (A := A)).hom (r ⊗ₜ[A] a) = a • r := rfl

@[simp]
lemma constantSelfIso_inv_apply (r : RealNovikovSeries A) :
    (constantSelfIso (Λ := Λ) (A := A)).inv r = r ⊗ₜ[A] (1 : A) := rfl

/-- The trivial rank-one twist is constant. -/
noncomputable def rankOneTwistOneIsoConstant :
    rankOneTwist (Λ := Λ) (1 : Aˣ) ≅ constant (FiniteProjectiveModule.self A) := by
  let R := RealNovikovSeries A
  refine ?_ ≪≫ (constantSelfIso (Λ := Λ) (A := A)).symm
  refine isoOfLinearEquiv (LinearEquiv.refl R R) fun x => ?_
  change RealNovikovSeries A at x
  change frobeniusRingHom (Λ := Λ) x = (rankOneTwist (Λ := Λ) (1 : Aˣ)).frobeniusEquiv x
  simp

/-! ## The series presentation -/

variable (P : FiniteProjectiveModule.{u, v} A)

/-- Identify the tensor product underlying a constant isocrystal with module-valued series. -/
noncomputable def constantSeriesEquiv :
    (constant (Λ := Λ) P).M ≃ₗ[RealNovikovSeries A] RealNovikovSeries P.M := by
  letI : Module.FinitePresentation A P.M := Module.finitePresentation_of_projective A P.M
  exact novikovModuleBaseChangeEquiv (⊤ : AddSubgroup ℝ)

@[simp]
lemma constantSeriesEquiv_tmul (r : RealNovikovSeries A) (p : P.M) :
    constantSeriesEquiv (Λ := Λ) P (r ⊗ₜ[A] p) =
      r • (NovikovSeries.monomial p 0 : RealNovikovSeries P.M) := rfl

/-- Recover a fixed vector's coefficient by reading the degree-zero term of its series. -/
@[simp]
lemma constantFixedSectionsEquiv_symm_apply (x : (constant (Λ := Λ) P).fixedSubmodule) :
    (constantFixedSectionsEquiv (Λ := Λ) P).symm x =
      constantSeriesEquiv (Λ := Λ) P x.val 0 := by
  obtain ⟨p, rfl⟩ := (constantFixedSectionsEquiv (Λ := Λ) P).surjective x
  rw [LinearEquiv.symm_apply_apply, coe_constantFixedSectionsEquiv_apply, constantSeriesEquiv_tmul]
  simp

@[simp]
lemma constantSeriesEquiv_symm_monomial (p : P.M) :
    (constantSeriesEquiv (Λ := Λ) P).symm (NovikovSeries.monomial p 0) =
      (1 : RealNovikovSeries A) ⊗ₜ[A] p := by
  apply (constantSeriesEquiv (Λ := Λ) P).symm_apply_eq.mpr
  rw [constantSeriesEquiv_tmul, one_smul]

lemma constantSeriesEquiv_frobeniusEquiv (x : (constant (Λ := Λ) P).M) :
    constantSeriesEquiv (Λ := Λ) P ((constant (Λ := Λ) P).frobeniusEquiv x) =
      frobenius Λ (constantSeriesEquiv (Λ := Λ) P x) := by
  let : Module.FinitePresentation A P.M := Module.finitePresentation_of_projective A P.M
  exact novikovModuleBaseChangeEquiv_frobenius (Λ := Λ) (A := A) (M := P.M) x

lemma constantSeriesEquiv_symm_frobenius (x : RealNovikovSeries P.M) :
    (constantSeriesEquiv (Λ := Λ) P).symm (frobenius Λ x) =
      (constant (Λ := Λ) P).frobeniusEquiv ((constantSeriesEquiv (Λ := Λ) P).symm x) := by
  apply (constantSeriesEquiv (Λ := Λ) P).symm_apply_eq.mpr
  rw [constantSeriesEquiv_frobeniusEquiv, LinearEquiv.apply_symm_apply]

/-! ## Internal Hom and duality -/

/-- Internal Hom of constant isocrystals is constant. -/
noncomputable def constantInternalHomIso (Q : FiniteProjectiveModule.{u, w} A) :
    constant (Λ := Λ) (P.homModule Q) ≅ (constant P).internalHom (constant Q) :=
  constantSemilinearModuleInternalHomIsoOfAlgebra
    (realNovikovExtendedRingWithAut (Λ := Λ) A) rfl P Q

@[simp]
lemma constantInternalHomIso_hom_toLinearMap (Q : FiniteProjectiveModule.{u, w} A) :
    (constantInternalHomIso (Λ := Λ) P Q).hom.toLinearMap =
      (homBaseChangeEquiv (R := A) (M := P.M) (N := Q.M) (RealNovikovSeries A)).toLinearMap := rfl

@[simp]
lemma constantInternalHomIso_inv_toLinearMap (Q : FiniteProjectiveModule.{u, w} A) :
    (constantInternalHomIso (Λ := Λ) P Q).inv.toLinearMap =
      (homBaseChangeEquiv (R := A) (M := P.M) (N := Q.M) (RealNovikovSeries A)).symm.toLinearMap :=
  rfl

@[simp]
lemma constantInternalHomIso_hom_tmul (Q : FiniteProjectiveModule.{u, w} A)
    (r : RealNovikovSeries A) (f : P.M →ₗ[A] Q.M) :
    (constantInternalHomIso (Λ := Λ) P Q).hom (r ⊗ₜ[A] f) =
      r • f.baseChange (RealNovikovSeries A) := rfl

/-- The internal Hom of any two constant isocrystals is constant. -/
lemma IsConstant.internalHom {M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    {N : NovikovIsocrystal.{u, max u w} (Λ := Λ) A}
    (hM : IsConstant.{u, v} M) (hN : IsConstant.{u, w} N) :
    IsConstant.{u, max v w} (M.internalHom N) := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  obtain ⟨Q, ⟨i⟩⟩ := hN
  exact ⟨P.homModule Q, ⟨constantInternalHomIso P Q ≪≫ SemilinearModule.internalHomCongr e i⟩⟩

/-- Extending the dual of a coefficient module gives the dual of its constant isocrystal. -/
noncomputable def constantDualIso :
    constant (Λ := Λ) (FiniteProjectiveModule.dual A P) ≅ (constant P).dual :=
  constantInternalHomIso P (FiniteProjectiveModule.self A) ≪≫
    SemilinearModule.internalHomCongr (Iso.refl _) constantSelfIso

@[simp]
lemma constantDualIso_hom_toLinearMap :
    (constantDualIso (Λ := Λ) P).hom.toLinearMap =
      (dualBaseChangeEquiv (R := A) (M := P.M) (RealNovikovSeries A)).toLinearMap := rfl

@[simp]
lemma constantDualIso_inv_toLinearMap :
    (constantDualIso (Λ := Λ) P).inv.toLinearMap =
      (dualBaseChangeEquiv (R := A) (M := P.M) (RealNovikovSeries A)).symm.toLinearMap := rfl

@[simp]
lemma constantDualIso_hom_tmul (r : RealNovikovSeries A) (f : Module.Dual A P.M) :
    (constantDualIso (Λ := Λ) P).hom (r ⊗ₜ[A] f) =
      r • Module.Dual.baseChange (RealNovikovSeries A) f :=
  dualBaseChangeEquiv_tmul _ r f

lemma constantDualIso_naturality {P Q : FiniteProjectiveModule.{u, v} A} (f : P ⟶ Q) :
    (constantFunctor (Λ := Λ) A).map
        (X := FiniteProjectiveModule.dual A Q) (Y := FiniteProjectiveModule.dual A P)
        f.dualMap ≫ (constantDualIso P).hom =
      (constantDualIso Q).hom ≫ ((constantFunctor (Λ := Λ) A).map f).dual := by
  apply hom_ext
  exact LinearMap.ext (dualBaseChangeEquiv_dualMap (RealNovikovSeries A) f)

/-- Duality preserves constancy. The coefficient dual lives in the joint universe of the
coefficient ring and the original module. -/
lemma IsConstant.dual {M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (hM : IsConstant.{u, v} M) : IsConstant.{u, max u v} M.dual := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  exact ⟨FiniteProjectiveModule.dual A P, ⟨constantDualIso P ≪≫ (SemilinearModule.dualIso e).symm⟩⟩

/-- In a module universe containing the coefficient ring, duality also reflects constancy. -/
lemma isConstant_dual_iff (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) :
    IsConstant.{u, max u v} M.dual ↔ IsConstant.{u, max u v} M :=
  ⟨fun h => h.dual.of_iso (SemilinearModule.doubleDualIso M).symm, fun h => h.dual⟩

/-! ## Fixed tensors over flat modules -/

/-- Tensoring with a flat module preserves the Frobenius equalizer. -/
lemma exists_one_tmul_of_frobenius_eq (N : Type*) [AddCommGroup N] [Module A N]
    [Module.Flat A N] (x : RealNovikovSeries A ⊗[A] N)
    (hx : TensorProduct.map (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x = x) :
    ∃ n : N, x = (1 : RealNovikovSeries A) ⊗ₜ[A] n := by
  let F := frobeniusAlgHom (Λ := Λ) (A := A)
  have hexact := algebraMap_exact_id_sub F.toLinearMap F.commutes
    (fun r hr => (Novikov.frobenius_fixed_points (Λ := Λ) r).mp hr)
  exact module_frobenius_equalizer_oneTmul F.toLinearMap hexact N x hx

/-- Every fixed vector of a constant isocrystal comes from its coefficient module. -/
lemma constant.exists_one_tmul_of_frobenius_eq (x : (constant (Λ := Λ) P).M)
    (hx : (constant (Λ := Λ) P).frobeniusEquiv x = x) :
    ∃ p : P.M, x = (1 : RealNovikovSeries A) ⊗ₜ[A] p :=
  NovikovIsocrystal.exists_one_tmul_of_frobenius_eq (Λ := Λ) P.M x hx

end NovikovIsocrystal
end Novikov
