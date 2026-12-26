module

public import Novikov.Descent.Isocrystal
import Novikov.Isocrystal.Abstract.Basic -- shake: keep (underlying linear maps)
public import Novikov.Descent.Recovery.FixedPoints
public import Novikov.Descent.Recovery.Diagram -- shake: keep (fixed points and injectivity)
public import Novikov.Descent.Abstract.Semilinear -- shake: keep (recovery square)
public import Novikov.Descent.Abstract.Descent.Pullback -- shake: keep (face extensions)
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (second-face unit)
public import Novikov.Descent.Abstract.Descent.Basic -- shake: keep (generators)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (Frobenius maps)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (base-changed maps)
import Novikov.LinearAlgebra.BaseChange.AlongHom -- shake: keep (split injections)
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of the descent-to-isocrystal functor

This file proves [Proposition 4.2](https://arxiv.org/abs/2402.17852): for every commutative
ring `A`, the functor `descentToIsocrystal A` from real Novikov descent data to Novikov
isocrystals is fully faithful.

The argument mirrors the paper: an isocrystal morphism is an `R₁`-linear map
commuting with the descended Frobenii. The left square and the fixed-point descriptions
of the recovery diagram upgrade this to the descent-morphism condition (`commute_φ`).
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

section FrobeniusCommute

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ instAlgebraR₁RealCR₃

/-- `FM2` on a pure tensor `s ⊗ m` scales the scalar by `F2` and applies the
descended Frobenius to `m`. -/
lemma FM2_tmulπ₂ (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (s : (realC A).R₂) (m : M.M) :
    FM2 (Λ := Λ) A M (s ⊗ₜ[(realC A).R₁] m) =
      F2 (Λ := Λ) A s ⊗ₜ[(realC A).R₁] descentFrobeniusToFun (Λ := Λ) A M m := by
  have hsm : (s ⊗ₜ[(realC A).R₁] m : π₂s (realC A) M.M) =
      s • oneTmulπ₂ (A := A) M.M m := by
    rw [oneTmulπ₂_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsm, map_smulₛₗ, descentFrobeniusToFun_spec, oneTmulπ₂_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- If `f` commutes with the descended Frobenii, then base change along `π₂`
intertwines the `FM2` Frobenii. -/
lemma baseChangeMap_π₂_FM2_of_commute_frobenius
    {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M.M →ₗ[(realC A).R₁] N.M)
    (hf : ∀ m, descentFrobeniusToFun (Λ := Λ) A N (f m) =
                f (descentFrobeniusToFun (Λ := Λ) A M m))
    (x : π₂s (realC A) M.M) :
    baseChangeMap (realC A).π₂ f (FM2 (Λ := Λ) A M x) =
      FM2 (Λ := Λ) A N (baseChangeMap (realC A).π₂ f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
      rw [FM2_tmulπ₂, baseChangeMap_tmul, baseChangeMap_tmul, FM2_tmulπ₂, hf]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- If `f` commutes with the descended Frobenii, then base change along `ρ₃`
intertwines the `FM3` Frobenii. Reduced (via the `π₁₃Star`-generators and `FM3`'s
`F3`-semilinearity) to the right-square chain of the recovery diagram. -/
lemma baseChangeMap_ρ₃_FM3_of_commute_frobenius
    {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M.M →ₗ[(realC A).R₁] N.M)
    (hf : ∀ m, descentFrobeniusToFun (Λ := Λ) A N (f m) =
                f (descentFrobeniusToFun (Λ := Λ) A M m))
    (y : ρ₃s (realC A) M.M) :
    baseChangeMap (realC A).ρ₃ f (FM3 (Λ := Λ) A M y) =
      FM3 (Λ := Λ) A N (baseChangeMap (realC A).ρ₃ f y) := by
  have chain : ∀ x : π₂s (realC A) M.M,
      baseChangeMap (realC A).ρ₃ f (FM3 (Λ := Λ) A M ((realC A).π₁₃Star M.M x)) =
        FM3 (Λ := Λ) A N (baseChangeMap (realC A).ρ₃ f ((realC A).π₁₃Star M.M x)) := by
    intro x
    rw [← π₁₃Star_FM2, ← CosimplicialRing.π₁₃Star_baseChangeMap,
      baseChangeMap_π₂_FM2_of_commute_frobenius A f hf, π₁₃Star_FM2,
      CosimplicialRing.π₁₃Star_baseChangeMap]
  suffices (baseChangeMap (realC A).ρ₃ f).comp (FM3 (Λ := Λ) A M).toLinearMap =
      (FM3 (Λ := Λ) A N).toLinearMap.comp (baseChangeMap (realC A).ρ₃ f) from
    LinearMap.congr_fun this y
  apply baseChange_ext (realC A).ρ₃
  intro m
  rw [← (realC A).π₁₃Star_unit M.M m]
  exact chain _

end FrobeniusCommute

section MainProof

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- If `π₂^* f` preserves fixed points, then the bottom square commutes.
Check on `M.delta m` using the left square of the recovery diagram. -/
private lemma recoverBottomMap_naturality
    {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M.M →ₗ[(realC A).R₁] N.M)
    (h : ∀ m, baseChangeMap (realC A).π₂ f (M.delta m) ∈ FM2FixedPoints (Λ := Λ) A N) :
    N.recoverBottomMap.comp (baseChangeMap (realC A).π₂ f) =
      (baseChangeMap (realC A).ρ₃ f).comp M.recoverBottomMap := by
  apply M.ext_of_delta
  intro m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← M.π₁₃Star_delta,
    ← CosimplicialRing.π₁₃Star_baseChangeMap]
  exact congrArg Subtype.val (recoverBottomAddEquiv_apply_fixed A N ⟨_, h m⟩)

/-- **Proposition 4.2, the key step.**  An `R₁`-linear map `f` commuting with the
descended Frobenii is automatically a descent-datum morphism: its base changes
along `π₁`/`π₂` commute with the cocycles `φ`. -/
lemma commute_φ_of_commute_frobenius
    {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M.M →ₗ[(realC A).R₁] N.M)
    (hf : ∀ m, descentFrobeniusToFun (Λ := Λ) A N (f m) =
                f (descentFrobeniusToFun (Λ := Λ) A M m)) :
    N.φ.toLinearMap ∘ₗ baseChangeMap (realC A).π₁ f =
      baseChangeMap (realC A).π₂ f ∘ₗ M.φ.toLinearMap := by
  have h : ∀ m, baseChangeMap (realC A).π₂ f (M.delta m) ∈ FM2FixedPoints (Λ := Λ) A N := by
    intro m
    rw [mem_FM2FixedPoints, ← baseChangeMap_π₂_FM2_of_commute_frobenius A f hf, FM2_delta]
  apply (DescentDatum.commute_φ_iff (M := M) (N := N) f).mpr
  intro m
  -- Recover a single element, not a second linear map. The bottom inclusion
  -- identifies its image under `1 ⊗ -` with `1 ⊗ f m`.
  let y : FM2FixedPoints (Λ := Λ) A N := ⟨_, h m⟩
  have hy := delta_recoverTopAddEquiv_symm A N y
  suffices f m = (recoverTopAddEquiv (Λ := Λ) A N).symm y by
    rw [this]
    exact hy
  apply baseChangeUnit_injective_of_comp_eq_id (π₂Retract_comp_π₂ A) N.M
  apply recoverBottomMap_injective A N
  have hcomm := LinearMap.congr_fun (recoverBottomMap_naturality A f h)
    (baseChangeUnit (realC A).π₂ m)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, baseChangeMap_unit, M.recoverBottomMap_unit,
    ← CosimplicialRing.π₂₃Star_baseChangeMap] at hcomm
  rw [hcomm, N.recoverBottomMap_unit, hy]

/-- **Proposition 4.2.**  For every commutative ring `A`, the functor
`descentToIsocrystal A` from Novikov descent data to Novikov isocrystals is fully
faithful. -/
noncomputable def descentToIsocrystalFullyFaithful :
    (descentToIsocrystal (Λ := Λ) A).FullyFaithful := by
  have hFull : (descentToIsocrystal (Λ := Λ) A).Full := by
    constructor
    intro M N F
    let f : M.M →ₗ[(realC A).R₁] N.M := F.toLinearMap
    have hf : ∀ m, descentFrobeniusToFun (Λ := Λ) A N (f m) =
        f (descentFrobeniusToFun (Λ := Λ) A M m) := F.commute_frobenius
    refine ⟨{ toLinearMap := f, commute_φ := commute_φ_of_commute_frobenius A f hf }, ?_⟩
    apply NovikovIsocrystal.hom_ext
    rfl
  have hFaithful : (descentToIsocrystal (Λ := Λ) A).Faithful := by
    constructor
    intro M N f g hfg
    apply DescentDatum.hom_ext
    exact congrArg Novikov.Isocrystal.Abstract.SemilinearModule.Hom.toLinearMap hfg
  letI := hFull
  letI := hFaithful
  exact Functor.FullyFaithful.ofFullyFaithful (descentToIsocrystal (Λ := Λ) A)

end MainProof

end Novikov.Descent
