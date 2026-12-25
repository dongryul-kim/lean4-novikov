module

public import Novikov.Isocrystal.Basic
public import Novikov.Miscellany.Projective -- shake: keep (direct API dependency)
public import Novikov.Series.Frobenius -- shake: keep (direct API dependency)
public import Novikov.Series.ModuleFrobenius -- shake: keep (direct API dependency)
public import Novikov.Series.OneVar.Basic -- shake: keep (direct API dependency)
public import Mathlib.RingTheory.Flat.Basic -- shake: keep (flat tensor factors)
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor -- shake: keep (additive functors)
import Novikov.Miscellany.ModuleEqualizer

/-!
# Constant Novikov isocrystals and the `ConstIsocrystal` functor

This file constructs the functor `vectToNovIsoc` from finite projective `A`-modules
to Novikov isocrystals, and proves it is fully faithful.

## Main definitions

* `ConstIsocrystal`: the constant isocrystal attached to a finite projective
  coefficient module.
* `IsConstant`: the proposition that an isocrystal is isomorphic to a constant
  isocrystal.
* `constIsocrystalToRealSeries`: the tensor/series equivalence underlying a
  constant isocrystal.
* `ConstIsocrystalHomIso`: internal Hom of constant isocrystals is constant.
* `vectToNovIsoc A`: the constant-isocrystal functor from finite projective
  `A`-modules.
* `constantTerm`: coefficient extraction at exponent zero as a linear map.

## Main results

* `frobenius_fixed_points_tensor_of_flat`: for a flat coefficient module, every
  Frobenius-fixed tensor is of the form `1 ⊗ p`.
* `ConstIsocrystal.exists_one_tmul_of_frobenius_eq`: fixed vectors in a constant isocrystal.
* `frobenius_fixed_points_tensor`: the finite projective specialization.
* `vectToNovIsoc.fullyFaithful`: the functor `vectToNovIsoc` is fully faithful.
  The former `vectToNovIsocFullyFaithful` name remains a compatibility facade.
-/

@[expose] public section

open CategoryTheory
open TensorProduct

namespace Novikov
open Miscellany
variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]

section Isocrystal

universe u v

variable {A : Type u} [CommRing A]

namespace NovikovIsocrystal

/-- The inverse of the Frobenius endomorphism as an algebra homomorphism. -/
noncomputable def frobeniusAlgHomInv : RealNovikovSeries A →ₐ[A] RealNovikovSeries A :=
  @Novikov.frobeniusAlgHom (1/Λ) hΛinv A _

/-- A finite projective `A`-module `M₀` gives rise to a Novikov isocrystal
    `M₀ ⊗_A A((t))` with the Frobenius map `id ⊗ F`. -/
noncomputable def ConstIsocrystal (M₀ : FiniteProjectiveModule A) :
    NovikovIsocrystal (Λ := Λ) A :=
  let R := RealNovikovSeries A
  let σ := frobeniusAlgHom (Λ := Λ) (A := A)
  let σinv := frobeniusAlgHomInv (Λ := Λ) (A := A)
  { M := R ⊗[A] M₀.M,
    frobeniusEquiv := {
      toFun := TensorProduct.map σ.toLinearMap LinearMap.id,
      invFun := TensorProduct.map σinv.toLinearMap LinearMap.id,
      left_inv := by
        intro x
        simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
        have h_eq : σinv.toLinearMap.comp σ.toLinearMap = LinearMap.id := by
          refine LinearMap.ext fun r => ?_
          exact RingHomInvPair.comp_apply_eq (σ := frobeniusRingHom (Λ := Λ) (A := A))
        rw [h_eq]
        simp only [TensorProduct.map_id, LinearMap.id_apply]
      right_inv := by
        intro x
        simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
        have h_eq : σ.toLinearMap.comp σinv.toLinearMap = LinearMap.id := by
          refine LinearMap.ext fun r => ?_
          exact RingHomInvPair.comp_apply_eq₂ (σ := frobeniusRingHom (Λ := Λ) (A := A))
        rw [h_eq]
        simp only [TensorProduct.map_id, LinearMap.id_apply]
      map_add' := map_add _
      map_smul' := by
        intro r x
        induction x using TensorProduct.inductionOn with
        | tmul s m =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
          rw [TensorProduct.smul_tmul', TensorProduct.map_tmul]
          simp only [LinearMap.id_apply, AlgHom.toLinearMap_apply]
          rw [smul_eq_mul, map_mul]
          rfl
        | add x y hx hy =>
          simp only [smul_add, map_add, hx, hy]
    }
  }

/-- A Novikov isocrystal is constant if it is isomorphic to the constant
isocrystal of a finite-projective coefficient module. -/
def IsConstant
    (M : NovikovIsocrystal.{u, max u v} (Λ := Λ) A) : Prop :=
  ∃ P : FiniteProjectiveModule.{u, v} A,
    Nonempty (M ≅ ConstIsocrystal P)

/-- A constant isocrystal is constant. -/
lemma constIsocrystal_isConstant (P : FiniteProjectiveModule.{u, v} A) :
    IsConstant (ConstIsocrystal (Λ := Λ) P) :=
  ⟨P, ⟨Iso.refl _⟩⟩

/-- Constantness is preserved by an isomorphism. -/
lemma IsConstant.of_iso
    {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A}
    (hM : M.IsConstant) (e : M ≅ N) : N.IsConstant := by
  obtain ⟨P, ⟨i⟩⟩ := hM
  exact ⟨P, ⟨e.symm ≪≫ i⟩⟩

/-- Isomorphic isocrystals are constant simultaneously. -/
lemma isConstant_iff_of_iso
    {M N : NovikovIsocrystal.{u, max u v} (Λ := Λ) A} (e : M ≅ N) :
    M.IsConstant ↔ N.IsConstant :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- The tensor carrier of a constant isocrystal is canonically the module of
module-valued real Novikov series. -/
noncomputable def constIsocrystalToRealSeries
    (P : FiniteProjectiveModule.{u, v} A) :
    (ConstIsocrystal (Λ := Λ) P).M ≃ₗ[RealNovikovSeries A]
      RealNovikovSeries P.M := by
  letI : Module.FinitePresentation A P.M :=
    Module.finitePresentation_of_projective A P.M
  exact novikovModuleBaseChangeEquiv (⊤ : AddSubgroup ℝ)

/-- The canonical constant-series equivalence is the generic Novikov-module
base-change equivalence. -/
lemma constIsocrystalToRealSeries_eq_novikovModule_base_change_equiv
    (P : FiniteProjectiveModule.{u, v} A) :
    constIsocrystalToRealSeries (Λ := Λ) P =
      (letI : Module.FinitePresentation A P.M :=
        Module.finitePresentation_of_projective A P.M
       novikovModuleBaseChangeEquiv (A := A) (M := P.M) (ι := Unit)
        (⊤ : AddSubgroup ℝ)) :=
  rfl

@[simp]
lemma constIsocrystalToRealSeries_tmul
    (P : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (p : P.M) :
    constIsocrystalToRealSeries (Λ := Λ) P (r ⊗ₜ[A] p) =
      r • (novikovMonomial p 0 : RealNovikovSeries P.M) :=
  rfl

@[simp]
lemma constIsocrystalToRealSeries_symm_monomial
    (P : FiniteProjectiveModule.{u, v} A) (p : P.M) :
    (constIsocrystalToRealSeries (Λ := Λ) P).symm
        (novikovMonomial p 0 : RealNovikovSeries P.M) =
      (1 : RealNovikovSeries A) ⊗ₜ[A] p := by
  apply (constIsocrystalToRealSeries (Λ := Λ) P).symm_apply_eq.mpr
  rw [constIsocrystalToRealSeries_tmul, one_smul]

/-- The canonical equivalence intertwines constant-isocrystal Frobenius with
coefficientwise Frobenius on module-valued series. -/
lemma constIsocrystalToRealSeries_frobenius
    (P : FiniteProjectiveModule.{u, v} A)
    (x : (ConstIsocrystal (Λ := Λ) P).M) :
    constIsocrystalToRealSeries (Λ := Λ) P
        ((ConstIsocrystal (Λ := Λ) P).frobeniusEquiv x) =
      frobenius Λ (constIsocrystalToRealSeries (Λ := Λ) P x) := by
  let : Module.FinitePresentation A P.M :=
    Module.finitePresentation_of_projective A P.M
  change novikovModuleBaseChangeEquiv (A := A) (M := P.M) (ι := Unit)
      (⊤ : AddSubgroup ℝ)
      (TensorProduct.map
        (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x) =
    frobenius Λ
      (novikovModuleBaseChangeEquiv (A := A) (M := P.M) (ι := Unit)
        (⊤ : AddSubgroup ℝ) x)
  exact novikovModule_base_change_equiv_frobenius x

/-- The inverse canonical equivalence also intertwines Frobenius. -/
lemma constIsocrystalToRealSeries_symm_frobenius
    (P : FiniteProjectiveModule.{u, v} A)
    (x : RealNovikovSeries P.M) :
    (constIsocrystalToRealSeries (Λ := Λ) P).symm (frobenius Λ x) =
      (ConstIsocrystal (Λ := Λ) P).frobeniusEquiv
        ((constIsocrystalToRealSeries (Λ := Λ) P).symm x) := by
  apply (constIsocrystalToRealSeries (Λ := Λ) P).symm_apply_eq.mpr
  rw [constIsocrystalToRealSeries_frobenius,
    LinearEquiv.apply_symm_apply]

/-- The natural isomorphism between the base change of a Hom and the Hom of base changes. -/
noncomputable def ConstIsocrystalHomIsoModule (M₀ N₀ : FiniteProjectiveModule A) :
    (RealNovikovSeries A ⊗[A] (M₀.M →ₗ[A] N₀.M)) ≃ₗ[RealNovikovSeries A]
    ((ConstIsocrystal (Λ := Λ) M₀).M →ₗ[RealNovikovSeries A] (ConstIsocrystal (Λ := Λ) N₀).M) :=
  Novikov.Miscellany.homBaseChangeEquiv (R := A) (M := M₀.M) (N := N₀.M) (RealNovikovSeries A)

lemma ConstIsocrystalHomIsoModule_tmul (M₀ N₀ : FiniteProjectiveModule A)
    (r : RealNovikovSeries A) (f : M₀.M →ₗ[A] N₀.M) :
    (ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀) (r ⊗ₜ f) =
      r • f.baseChange (RealNovikovSeries A) :=
  rfl

private lemma ConstIsocrystalHomIso_commute (M₀ N₀ : FiniteProjectiveModule A)
    (x : RealNovikovSeries A ⊗[A] (M₀.M →ₗ[A] N₀.M)) :
    ((ConstIsocrystal (Λ := Λ) M₀).internalHom (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv
      (ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀ x) =
    ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
      ((ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r f₀ =>
    rw [ConstIsocrystalHomIsoModule_tmul]
    change ((ConstIsocrystal (Λ := Λ) M₀).internalHom (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv
        (r • LinearMap.baseChange (RealNovikovSeries A) f₀) =
      ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
        ((frobeniusAlgHom (Λ := Λ) (A := A)) r ⊗ₜ f₀)
    rw [ConstIsocrystalHomIsoModule_tmul]
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      change (TensorProduct.map (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id)
          ((r • LinearMap.baseChange (RealNovikovSeries A) f₀)
            ((TensorProduct.map (frobeniusAlgHomInv (Λ := Λ) (A := A)).toLinearMap LinearMap.id)
              (s ⊗ₜ[A] m))) =
        (frobeniusAlgHom (Λ := Λ) (A := A) r) •
          (LinearMap.baseChange (RealNovikovSeries A) f₀ (s ⊗ₜ[A] m))
      rw [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      congr 1
      rw [map_mul]
      change frobeniusAlgHom (Λ := Λ) (A := A) r *
        frobeniusRingHom (Λ := Λ) (A := A) (frobeniusAlgHomInv (Λ := Λ) (A := A) s) =
        frobeniusAlgHom (Λ := Λ) (A := A) r * s
      rw [show frobeniusRingHom (Λ := Λ) (A := A) (frobeniusAlgHomInv (Λ := Λ) (A := A) s) = s
        from RingHomInvPair.comp_apply_eq₂ (σ := frobeniusRingHom (Λ := Λ) (A := A))]
    | add y₁ y₂ h₁ h₂ =>
      have hL := LinearMap.map_add
        (((ConstIsocrystal (Λ := Λ) M₀).internalHom (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv
          (r • LinearMap.baseChange (RealNovikovSeries A) f₀)) y₁ y₂
      have hR := LinearMap.map_add
        ((frobeniusAlgHom (Λ := Λ) (A := A) r) •
          LinearMap.baseChange (RealNovikovSeries A) f₀) y₁ y₂
      exact hL.trans (by rw [h₁, h₂]; exact hR.symm)
  | add x₁ x₂ h₁ h₂ =>
    have e1 :
        ((ConstIsocrystal (Λ := Λ) M₀).internalHom (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv
          (ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀ (x₁ + x₂)) =
        ((ConstIsocrystal (Λ := Λ) M₀).internalHom (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv
          (ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀ x₁) +
        ((ConstIsocrystal (Λ := Λ) M₀).internalHom (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv
          (ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀ x₂) := by
      rw [(ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀).map_add]
      exact (((ConstIsocrystal (Λ := Λ) M₀).internalHom
        (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv).map_add _ _
    have e2 :
        ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
          ((ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv (x₁ + x₂)) =
        ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
          ((ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv x₁) +
        ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
          ((ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv x₂) := by
      have h := ((ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv).map_add x₁ x₂
      have h2 :
          ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
              ((ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv (x₁ + x₂)) =
            ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
              ((ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv x₁ +
                (ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv x₂) :=
        congr_arg _ h
      rw [h2]
      exact (ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀).map_add _ _
    rw [e1, e2, h₁, h₂]
    rfl

/-- Internal Hom of induced isocrystals is the induced isocrystal of the internal Hom. -/
noncomputable def ConstIsocrystalHomIso (M₀ N₀ : FiniteProjectiveModule A) :
    ConstIsocrystal (Λ := Λ) (M₀.homModule N₀) ≅
      internalHom (ConstIsocrystal (Λ := Λ) M₀) (ConstIsocrystal (Λ := Λ) N₀) :=
  let iso := ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
  { hom := {
      toLinearMap := iso.toLinearMap
      commute_frobenius := by exact ConstIsocrystalHomIso_commute M₀ N₀
    }
    inv := {
      toLinearMap := iso.symm.toLinearMap
      commute_frobenius := by
        intro x
        apply iso.injective
        change iso ((ConstIsocrystal (M₀.homModule N₀)).frobeniusEquiv (iso.symm x)) =
          iso (iso.symm (((ConstIsocrystal M₀).internalHom (ConstIsocrystal N₀)).frobeniusEquiv x))
        erw [iso.apply_symm_apply, ← ConstIsocrystalHomIso_commute M₀ N₀, iso.apply_symm_apply]
    }
    hom_inv_id := by apply hom_ext; ext; exact iso.left_inv _
    inv_hom_id := by apply hom_ext; ext; exact iso.right_inv _
  }

@[simp]
lemma ConstIsocrystalHomIso_hom_toLinearMap
    (P Q : FiniteProjectiveModule.{u, v} A) :
    (ConstIsocrystalHomIso (Λ := Λ) P Q).hom.toLinearMap =
      (ConstIsocrystalHomIsoModule (Λ := Λ) P Q).toLinearMap :=
  rfl

@[simp]
lemma ConstIsocrystalHomIso_inv_toLinearMap
    (P Q : FiniteProjectiveModule.{u, v} A) :
    (ConstIsocrystalHomIso (Λ := Λ) P Q).inv.toLinearMap =
      (ConstIsocrystalHomIsoModule (Λ := Λ) P Q).symm.toLinearMap :=
  rfl

@[simp]
lemma ConstIsocrystalHomIso_hom_apply
    (P Q : FiniteProjectiveModule.{u, v} A)
    (x : (ConstIsocrystal (Λ := Λ) (P.homModule Q)).M) :
    (ConstIsocrystalHomIso (Λ := Λ) P Q).hom x =
      ConstIsocrystalHomIsoModule (Λ := Λ) P Q x :=
  rfl

@[simp]
lemma ConstIsocrystalHomIso_inv_apply
    (P Q : FiniteProjectiveModule.{u, v} A)
    (f : (internalHom (ConstIsocrystal (Λ := Λ) P)
      (ConstIsocrystal (Λ := Λ) Q)).M) :
    (ConstIsocrystalHomIso (Λ := Λ) P Q).inv f =
      (ConstIsocrystalHomIsoModule (Λ := Λ) P Q).symm f :=
  rfl

/-- The categorical constant internal-Hom comparison computes on pure tensors
through its carrier linear equivalence. -/
lemma ConstIsocrystalHomIso_hom_tmul
    (P Q : FiniteProjectiveModule.{u, v} A)
    (r : RealNovikovSeries A) (f : P.M →ₗ[A] Q.M) :
    (ConstIsocrystalHomIso (Λ := Λ) P Q).hom (r ⊗ₜ[A] f) =
      r • f.baseChange (RealNovikovSeries A) :=
  ConstIsocrystalHomIsoModule_tmul P Q r f

/-- The functor from the category of finite projective `A`-modules to the
    category of Novikov isocrystals. -/
noncomputable def vectToNovIsoc (A : Type*) [CommRing A] :
    (FiniteProjectiveModule A) ⥤ NovikovIsocrystal (Λ := Λ) A where
  obj M₀ := ConstIsocrystal M₀
  map {M₀ N₀} f := {
    toLinearMap := f.baseChange (RealNovikovSeries A)
    commute_frobenius := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul r m =>
        erw [LinearMap.baseChange_tmul (R := A) (A := RealNovikovSeries A) f r m]
        dsimp [ConstIsocrystal]
        erw [TensorProduct.map_tmul]
      | add x y hx hy =>
        erw [map_add, map_add, map_add, map_add, hx, hy]
  }
  map_id M₀ := by
    apply hom_ext
    exact LinearMap.baseChange_id
  map_comp {M₀ N₀ P₀} f g := by
    apply hom_ext
    exact LinearMap.baseChange_comp f g

/-- The constant-isocrystal functor sends a finite-projective module to its
constant isocrystal. -/
lemma vectToNovIsoc_obj (P : FiniteProjectiveModule.{u, v} A) :
    (vectToNovIsoc (Λ := Λ) (A := A)).obj P =
      ConstIsocrystal (Λ := Λ) P :=
  rfl

@[simp]
lemma vectToNovIsoc_map_toLinearMap
    {P Q : FiniteProjectiveModule.{u, v} A} (f : P ⟶ Q) :
    ((vectToNovIsoc (Λ := Λ) (A := A)).map f).toLinearMap =
      f.baseChange (RealNovikovSeries A) :=
  rfl

@[simp]
lemma vectToNovIsoc_map_apply
    {P Q : FiniteProjectiveModule.{u, v} A} (f : P ⟶ Q)
    (x : ((vectToNovIsoc (Λ := Λ) (A := A)).obj P).M) :
    (vectToNovIsoc (Λ := Λ) (A := A)).map f x =
      f.baseChange (RealNovikovSeries A) x :=
  rfl

/-- Formation of constant isocrystals is additive on morphisms. -/
noncomputable instance vectToNovIsocAdditive :
    (vectToNovIsoc (Λ := Λ) (A := A)).Additive where
  map_add := by
    intro P Q f g
    apply hom_ext
    exact LinearMap.baseChange_add f g

/-- Compatibility name for the canonical constant-coefficient linear map. -/
noncomputable def constantTerm (A : Type*) [CommRing A] :
    RealNovikovSeries A →ₗ[A] A :=
  OneVarNovikovSeries.constantCoeffLinearMap A

/-- `constantTerm` is the canonical constant-coefficient linear map. -/
lemma constantTerm_eq_constantCoeffLinearMap :
    constantTerm A =
      (OneVarNovikovSeries.constantCoeffLinearMap A :
        RealNovikovSeries A →ₗ[A] A) :=
  rfl

lemma constantTerm_algebraMap (a : A) :
    constantTerm A (algebraMap A (RealNovikovSeries A) a) = a := by
  change OneVarNovikovSeries.constantCoeff
    (algebraMap A (RealNovikovSeries A) a) = a
  exact OneVarNovikovSeries.constantCoeff_algebraMap
    (Γ := (⊤ : AddSubgroup ℝ)) a

section FrobeniusFixedPointsTensor

/-- For a flat `A`-module `P`, tensoring with `P` preserves the Frobenius equalizer,
so every Frobenius-fixed tensor is of the form `1 ⊗ p`. -/
lemma frobenius_fixed_points_tensor_of_flat (P : Type*) [AddCommGroup P] [Module A P]
    [Module.Flat A P] (x : RealNovikovSeries A ⊗[A] P)
    (hx : TensorProduct.map (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x = x) :
    ∃ p : P, x = TensorProduct.tmul A (1 : RealNovikovSeries A) p := by
  let F := frobeniusAlgHom (Λ := Λ) (A := A)
  have hexact := algebraMap_exact_id_sub F.toLinearMap F.commutes
    (fun r hr => (Novikov.frobenius_fixed_points (Λ := Λ) r).mp hr)
  exact module_frobenius_equalizer_oneTmul F.toLinearMap hexact P x hx

/-- Every fixed vector of the constant isocrystal comes from the coefficient module. -/
lemma ConstIsocrystal.exists_one_tmul_of_frobenius_eq (P : FiniteProjectiveModule A)
    (x : (ConstIsocrystal (Λ := Λ) P).M)
    (hx : (ConstIsocrystal (Λ := Λ) P).frobeniusEquiv x = x) :
    ∃ p : P.M, x = (1 : RealNovikovSeries A) ⊗ₜ[A] p :=
  frobenius_fixed_points_tensor_of_flat (Λ := Λ) P.M x hx

/-- The original tensor formulation for an unbundled finite projective module. -/
lemma frobenius_fixed_points_tensor (P : Type*) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    (x : RealNovikovSeries A ⊗[A] P)
    (hx : TensorProduct.map (frobeniusAlgHom (Λ := Λ) (A := A)).toLinearMap LinearMap.id x = x) :
    ∃ p : P, x = TensorProduct.tmul A (1 : RealNovikovSeries A) p :=
  ConstIsocrystal.exists_one_tmul_of_frobenius_eq (Λ := Λ) (A := A) { M := P } x hx

end FrobeniusFixedPointsTensor

/-- The constant-isocrystal functor is fully faithful. -/
@[no_expose]
noncomputable def vectToNovIsoc.fullyFaithful :
    (vectToNovIsoc (Λ := Λ) (A := A)).FullyFaithful := by
  have hFull : (vectToNovIsoc (Λ := Λ) (A := A)).Full := by
    refine { map_surjective := ?_ }
    intro M₀ N₀ g
    let R := RealNovikovSeries A
    let iso := ConstIsocrystalHomIsoModule (Λ := Λ) M₀ N₀
    let f : R ⊗[A] (M₀.M →ₗ[A] N₀.M) := iso.symm g.toLinearMap
    have h_g_fixed : ((ConstIsocrystal (Λ := Λ) M₀).internalHom
        (ConstIsocrystal (Λ := Λ) N₀)).frobeniusEquiv g.toLinearMap =
        g.toLinearMap :=
      ((frobenius_fixed_points (ConstIsocrystal (Λ := Λ) M₀)
        (ConstIsocrystal (Λ := Λ) N₀) g.toLinearMap).mp
        g.commute_frobenius)
    have h_fixed : (ConstIsocrystal (Λ := Λ) (M₀.homModule N₀)).frobeniusEquiv f = f := by
      apply iso.injective
      rw [← ConstIsocrystalHomIso_commute M₀ N₀ f]
      dsimp [f]
      erw [iso.apply_symm_apply]
      exact h_g_fixed
    obtain ⟨f₀, hf₀⟩ := ConstIsocrystal.exists_one_tmul_of_frobenius_eq
      (Λ := Λ) (M₀.homModule N₀) f h_fixed
    refine ⟨f₀, ?_⟩
    have h_eq : ((vectToNovIsoc (Λ := Λ) (A := A)).map f₀).toLinearMap = g.toLinearMap := by
      dsimp [vectToNovIsoc]
      rw [← one_smul (RealNovikovSeries A) (f₀.baseChange (RealNovikovSeries A)),
        ← ConstIsocrystalHomIsoModule_tmul M₀ N₀ (1 : RealNovikovSeries A) f₀]
      exact (congrArg iso hf₀.symm).trans (iso.apply_symm_apply _)
    apply hom_ext
    exact h_eq
  have hFaithful : (vectToNovIsoc (Λ := Λ) (A := A)).Faithful := by
    constructor
    intro M₀ N₀ f g h_eq
    refine LinearMap.ext (fun m => ?_)
    let r := constantTerm A
    let ret := TensorProduct.map r (LinearMap.id (M := N₀.M))
    have h_val : (f.baseChange (RealNovikovSeries A)) (1 ⊗ₜ m) =
        (g.baseChange (RealNovikovSeries A)) (1 ⊗ₜ m) := by
      have := congr_arg NovikovIsocrystal.Hom.toLinearMap h_eq
      change f.baseChange (RealNovikovSeries A) = g.baseChange (RealNovikovSeries A) at this
      exact LinearMap.congr_fun this (1 ⊗ₜ m)
    let lid := TensorProduct.lid A N₀.M
    have h_eval := congr_arg (lid.toLinearMap ∘ₗ ret) h_val
    dsimp [ret, r, LinearMap.coe_comp, Function.comp_apply] at h_eval
    have h3 : constantTerm A (1 : RealNovikovSeries A) = 1 := by
      change constantTerm A (algebraMap A (RealNovikovSeries A) 1) = 1
      rw [constantTerm_algebraMap]
    simp only [h3] at h_eval
    erw [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at h_eval
    simp only [one_smul] at h_eval
    exact h_eval
  letI := hFull
  letI := hFaithful
  exact Functor.FullyFaithful.ofFullyFaithful (vectToNovIsoc (Λ := Λ) (A := A))

/-- Compatibility name for `vectToNovIsoc.fullyFaithful`. -/
noncomputable def vectToNovIsocFullyFaithful :
    (vectToNovIsoc (Λ := Λ) (A := A)).FullyFaithful :=
  vectToNovIsoc.fullyFaithful

end NovikovIsocrystal

end Isocrystal

end Novikov
