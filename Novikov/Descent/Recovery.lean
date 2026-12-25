module

public import Novikov.Descent.FullFaithful
public import Novikov.Descent.RecoverDDFromIsoc -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.Descent -- shake: keep (direct API dependency)
public import Novikov.Descent.Abstract.Semilinear -- shake: keep (direct API dependency)
public import Novikov.Descent.Basic -- shake: keep (direct API dependency)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (direct API dependency)
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Bundled maps in the recovery diagram

The row inclusions are semilinear along `π₁` and `π₁₂`. Their images are the additive
subgroups fixed by `FM2` and `FM3`, respectively. The additive equivalences below use the
unique preimages from `RecoverDDFromIsoc` without imposing a scalar action on fixed points.
-/

@[expose] public section

open Novikov.Descent.Abstract

namespace Novikov.Descent

/-- The bottom inclusion, semilinear along `π₁₂` before specializing the diagram. -/
noncomputable def recoverBottomSemilinearMapGeneric (C : CosimplicialRing) (M : DescentDatum C) :
    π₂s C M.M →ₛₗ[C.π₁₂] ρ₃s C M.M where
  toFun := recoverBottomMapGeneric C M
  map_add' := recoverBottomMapGeneric_add M
  map_smul' := recoverBottomMapGeneric_smul M

lemma recoverBottomSemilinearMapGeneric_apply (C : CosimplicialRing) (M : DescentDatum C)
    (x : π₂s C M.M) :
    recoverBottomSemilinearMapGeneric C M x = recoverBottomMapGeneric C M x := rfl

variable (A : Type*) [CommRing A] (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)

/-- The top inclusion `m ↦ φ (1 ⊗ m)`, semilinear along the first face. -/
noncomputable def recoverTopSemilinearMap : M.M →ₛₗ[(realC A).π₁] π₂s (realC A) M.M where
  toFun := recoverTopMap A M
  map_add' := recoverTopMap_add A M
  map_smul' := recoverTopMap_smul_π₁ A M

lemma recoverTopSemilinearMap_apply (m : M.M) :
    recoverTopSemilinearMap A M m = recoverTopMap A M m := rfl

/-- The bottom inclusion for real Novikov descent data. -/
noncomputable def recoverBottomSemilinearMap :
    π₂s (realC A) M.M →ₛₗ[(realC A).π₁₂] ρ₃s (realC A) M.M :=
  recoverBottomSemilinearMapGeneric (realC A) M

lemma recoverBottomSemilinearMap_apply (x : π₂s (realC A) M.M) :
    recoverBottomSemilinearMap A M x = recoverBottomMap A M x := rfl

lemma recoverTopSemilinearMap_injective : Function.Injective (recoverTopSemilinearMap A M) :=
  recoverTopMap_injective A M

lemma recoverBottomSemilinearMap_injective : Function.Injective (recoverBottomSemilinearMap A M) :=
  recoverBottomMap_injective A M

/-- Identify an additive map's source with a prescribed subgroup of its target using
existence and uniqueness of preimages, as in each row of the recovery diagram. -/
noncomputable def addEquivOfUniquePreimage {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (S : AddSubgroup Y) (hS : ∀ x, f x ∈ S) (hu : ∀ y ∈ S, ∃! x, f x = y) :
    X ≃+ S := by
  let g := f.codRestrict S hS
  refine AddEquiv.ofBijective g ((Function.bijective_iff_existsUnique g).mpr fun y => ?_)
  exact (existsUnique_congr fun x => (Subtype.ext_iff : g x = y ↔ f x = y.val)).mpr
    (hu y y.property)

variable {Λ : ℝ} [Fact (Λ > 1)]

/-- The additive subgroup of `π₂^* M` fixed by the level-two Frobenius. -/
noncomputable def FM2FixedPoints : AddSubgroup (π₂s (realC A) M.M) :=
  (FM2 (Λ := Λ) A M).toLinearMap.toAddMonoidHom.eqLocus (AddMonoidHom.id _)

@[simp]
lemma mem_FM2FixedPoints (x : π₂s (realC A) M.M) :
    x ∈ FM2FixedPoints (Λ := Λ) A M ↔ FM2 (Λ := Λ) A M x = x := Iff.rfl

/-- The additive subgroup of `ρ₃^* M` fixed by the level-three Frobenius. -/
noncomputable def FM3FixedPoints : AddSubgroup (ρ₃s (realC A) M.M) :=
  (FM3 (Λ := Λ) A M).toLinearMap.toAddMonoidHom.eqLocus (AddMonoidHom.id _)

@[simp]
lemma mem_FM3FixedPoints (y : ρ₃s (realC A) M.M) :
    y ∈ FM3FixedPoints (Λ := Λ) A M ↔ FM3 (Λ := Λ) A M y = y := Iff.rfl

/-- The top inclusion identifies `M` with the `FM2`-fixed elements of `π₂^* M`. -/
noncomputable def recoverTopAddEquiv : M.M ≃+ FM2FixedPoints (Λ := Λ) A M :=
  addEquivOfUniquePreimage (recoverTopSemilinearMap A M).toAddMonoidHom
    (FM2FixedPoints (Λ := Λ) A M) (recoverTopMap_mem_equalizer (Λ := Λ) A M)
    (recoverTopMap_equalizer (Λ := Λ) A M)

lemma coe_recoverTopAddEquiv_apply (m : M.M) :
    (recoverTopAddEquiv (Λ := Λ) A M m).val = recoverTopMap A M m := rfl

lemma recoverTopMap_recoverTopAddEquiv_symm (x : FM2FixedPoints (Λ := Λ) A M) :
    recoverTopMap A M ((recoverTopAddEquiv (Λ := Λ) A M).symm x) = x.val :=
  Subtype.ext_iff.mp ((recoverTopAddEquiv (Λ := Λ) A M).apply_symm_apply x)

lemma recoverTopAddEquiv_symm_apply_mk (m : M.M)
    (h : recoverTopMap A M m ∈ FM2FixedPoints (Λ := Λ) A M) :
    (recoverTopAddEquiv (Λ := Λ) A M).symm ⟨recoverTopMap A M m, h⟩ = m :=
  (recoverTopAddEquiv (Λ := Λ) A M).symm_apply_apply m

lemma range_recoverTopSemilinearMap :
    Set.range (recoverTopSemilinearMap A M) = (FM2FixedPoints (Λ := Λ) A M : Set _) :=
  ((recoverTopAddEquiv (Λ := Λ) A M).surjective.range_comp Subtype.val).trans Subtype.range_val

/-- The bottom inclusion identifies `π₂^* M` with the `FM3`-fixed elements of `ρ₃^* M`. -/
noncomputable def recoverBottomAddEquiv : π₂s (realC A) M.M ≃+ FM3FixedPoints (Λ := Λ) A M :=
  addEquivOfUniquePreimage (recoverBottomSemilinearMap A M).toAddMonoidHom
    (FM3FixedPoints (Λ := Λ) A M) (recoverBottomMap_mem_equalizer (Λ := Λ) A M)
    (recoverBottomMap_equalizer (Λ := Λ) A M)

lemma coe_recoverBottomAddEquiv_apply (x : π₂s (realC A) M.M) :
    (recoverBottomAddEquiv (Λ := Λ) A M x).val = recoverBottomMap A M x := rfl

lemma recoverBottomMap_recoverBottomAddEquiv_symm (y : FM3FixedPoints (Λ := Λ) A M) :
    recoverBottomMap A M ((recoverBottomAddEquiv (Λ := Λ) A M).symm y) = y.val :=
  Subtype.ext_iff.mp ((recoverBottomAddEquiv (Λ := Λ) A M).apply_symm_apply y)

lemma recoverBottomAddEquiv_symm_apply_mk (x : π₂s (realC A) M.M)
    (h : recoverBottomMap A M x ∈ FM3FixedPoints (Λ := Λ) A M) :
    (recoverBottomAddEquiv (Λ := Λ) A M).symm ⟨recoverBottomMap A M x, h⟩ = x :=
  (recoverBottomAddEquiv (Λ := Λ) A M).symm_apply_apply x

lemma range_recoverBottomSemilinearMap :
    Set.range (recoverBottomSemilinearMap A M) = (FM3FixedPoints (Λ := Λ) A M : Set _) :=
  ((recoverBottomAddEquiv (Λ := Λ) A M).surjective.range_comp Subtype.val).trans Subtype.range_val

/-- The middle vertical face in the recovery diagram preserves fixed points. -/
lemma π₁₃star_mem_FM3FixedPoints (x : FM2FixedPoints (Λ := Λ) A M) :
    π₁₃star A M.M x.val ∈ FM3FixedPoints (Λ := Λ) A M :=
  (face13_FM2 (Λ := Λ) A M x.val).symm.trans (congrArg (π₁₃star A M.M) x.property)

/-- On top-row fixed points, the bottom equivalence agrees with the vertical face. -/
lemma recoverBottomAddEquiv_apply_fixed (x : FM2FixedPoints (Λ := Λ) A M) :
    recoverBottomAddEquiv (Λ := Λ) A M x.val =
      ⟨π₁₃star A M.M x.val, π₁₃star_mem_FM3FixedPoints (Λ := Λ) A M x⟩ := by
  obtain ⟨m, rfl⟩ := (recoverTopAddEquiv (Λ := Λ) A M).surjective x
  apply Subtype.ext
  simp only [coe_recoverBottomAddEquiv_apply, coe_recoverTopAddEquiv_apply]
  exact ((recoverDDFromIsoc_equalizerLemma (Λ := Λ) A M).leftSquare m).symm

end Novikov.Descent
