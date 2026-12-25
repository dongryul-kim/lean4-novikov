module

public import Novikov.Descent.Isocrystal
public import Novikov.Descent.Recovery
public import Novikov.Descent.Recovery.Diagram -- shake: keep (recovery squares)
public import Novikov.Descent.Recovery.Semilinear -- shake: keep (generator formulas)
public import Novikov.Descent.Recovery.FixedPoints -- shake: keep (fixed-point equivalences)
public import Novikov.Descent.Abstract.Descent.Basic -- shake: keep (generators)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (Frobenius maps)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (base-changed maps)
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of the descent-to-isocrystal functor

This file proves [Proposition 4.2](https://arxiv.org/abs/2402.17852): for every commutative
ring `A`, the functor `descentToIsocrystal A` from real Novikov descent data to Novikov
isocrystals is fully faithful.

The argument mirrors the paper: an isocrystal morphism is an `R₁`-linear map
commuting with the descended Frobenii, and the recovery diagram
`recoveryDiagram` is used to upgrade this to the descent-morphism
condition (`commute_φ`).
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract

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
intertwines the `FM3` Frobenii.  Reduced (via the `π₁₃star`-generators and `FM3`'s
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
      baseChangeMap (realC A).ρ₃ f (FM3 (Λ := Λ) A M (π₁₃star A M.M x)) =
        FM3 (Λ := Λ) A N (baseChangeMap (realC A).ρ₃ f (π₁₃star A M.M x)) := by
    intro x
    rw [← face13_FM2, baseChangeMap_ρ₃_π₁₃star,
        baseChangeMap_π₂_FM2_of_commute_frobenius A f hf, face13_FM2,
        ← baseChangeMap_ρ₃_π₁₃star]
  induction y using TensorProduct.inductionOn with
  | tmul s m =>
      have hg : (s ⊗ₜ[(realC A).R₁] m : ρ₃s (realC A) M.M) =
          s • π₁₃star A M.M (oneTmulπ₂ (A := A) M.M m) := by
        rw [π₁₃star_oneTmulπ₂, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hg, map_smulₛₗ, map_smul, chain, map_smul, map_smulₛₗ]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

end FrobeniusCommute

section MainProof

variable {Λ : ℝ} [Fact (Λ > 1)]
variable (A : Type*) [CommRing A]

/-- If `π₂^* f` preserves fixed points, then the bottom square commutes.
Check on `M.delta m` using the left square of the recovery diagram. -/
private lemma recoverBottomMap_naturality
    {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M.M →ₗ[(realC A).R₁] N.M)
    (h : ∀ m, baseChangeMap (realC A).π₂ f (recoverTopMap A M m) ∈
      FM2FixedPoints (Λ := Λ) A N) (x : π₂s (realC A) M.M) :
    recoverBottomMap A N (baseChangeMap (realC A).π₂ f x) =
      baseChangeMap (realC A).ρ₃ f (recoverBottomMap A M x) := by
  let := Module.compHom (ρ₃s (realC A) N.M) (realC A).π₁₂
  let L : π₂s (realC A) M.M →ₗ[(realC A).R₂] ρ₃s (realC A) N.M :=
    { toFun x := recoverBottomMap A N (baseChangeMap (realC A).π₂ f x)
      map_add' x y := by rw [map_add, recoverBottomMap_add]
      map_smul' r x := by rw [map_smul, recoverBottomMap_smul_π₁₂]; rfl }
  let R : π₂s (realC A) M.M →ₗ[(realC A).R₂] ρ₃s (realC A) N.M :=
    { toFun x := baseChangeMap (realC A).ρ₃ f (recoverBottomMap A M x)
      map_add' x y := by rw [recoverBottomMap_add, map_add]
      map_smul' r x := by rw [recoverBottomMap_smul_π₁₂, map_smul]; rfl }
  refine LinearMap.congr_fun (linearMap_ext_of_eq_on_recoverTopMap A M (L₁ := L) (L₂ := R) ?_) x
  intro m
  change recoverBottomMap A N (baseChangeMap (realC A).π₂ f (recoverTopMap A M m)) =
    baseChangeMap (realC A).ρ₃ f (recoverBottomMap A M (recoverTopMap A M m))
  rw [← (recoveryDiagram (Λ := Λ) A M).leftSquare, baseChangeMap_ρ₃_π₁₃star]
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
  have h : ∀ m, baseChangeMap (realC A).π₂ f (recoverTopMap A M m) ∈
      FM2FixedPoints (Λ := Λ) A N := by
    intro m
    rw [mem_FM2FixedPoints, ← baseChangeMap_π₂_FM2_of_commute_frobenius A f hf,
      recoverTopMap_mem_equalizer]
  apply (DescentDatum.commute_φ_iff (M := M) (N := N) f).mpr
  intro m
  -- Recover a single element, not a second linear map. The bottom inclusion
  -- identifies its image under `1 ⊗ -` with `1 ⊗ f m`.
  let y : FM2FixedPoints (Λ := Λ) A N := ⟨_, h m⟩
  have hy := recoverTopMap_recoverTopAddEquiv_symm A N y
  suffices f m = (recoverTopAddEquiv (Λ := Λ) A N).symm y by
    rw [this]
    exact hy
  apply oneTmulπ₂_injective A N.M
  apply recoverBottomMap_injective A N
  rw [← baseChangeMap_π₂_oneTmulπ₂_linear, recoverBottomMap_naturality A f h,
    recoverBottomMap_oneTmulπ₂, recoverBottomMap_oneTmulπ₂, baseChangeMap_ρ₃_natExt_π₂₃_generic, hy]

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
    exact congr_arg NovikovIsocrystal.Hom.toLinearMap hfg
  letI := hFull
  letI := hFaithful
  exact Functor.FullyFaithful.ofFullyFaithful (descentToIsocrystal (Λ := Λ) A)

-- Compatibility names for the original API.
alias descentToIsocrystal_full_aux := commute_φ_of_commute_frobenius

end MainProof

end Novikov.Descent
