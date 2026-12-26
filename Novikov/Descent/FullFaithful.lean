module

public import Novikov.Descent.Abstract.Basic -- shake: keep (descent square)
public import Novikov.Descent.Abstract.Effectiveness -- shake: keep (second-face unit)
public import Novikov.Descent.Abstract.Pullback -- shake: keep (face pullbacks)
public import Novikov.Descent.Abstract.Recovery
public import Novikov.Descent.Basic -- shake: keep (second-face algebra)
public import Novikov.Descent.Isocrystal
public import Novikov.Descent.Isocrystal.DescendedFrobenius -- shake: keep (descended action)
public import Novikov.Descent.Isocrystal.FaceEqualizer -- shake: keep (effectiveness)
public import Novikov.Descent.Isocrystal.PullbackFrobenius -- shake: keep (Frobenius maps)
public import Novikov.Descent.Recovery.Diagram -- shake: keep (recovery hypotheses)
public import Novikov.Descent.Recovery.FixedPoints -- shake: keep (fixed point comparisons)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (base-changed maps)
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Full faithfulness of the descent-to-isocrystal functor

For [Proposition 4.2](https://arxiv.org/abs/2402.17852) the two inputs to abstract recovery
are the description of the level-two Frobenius fixed points and injectivity of the bottom
map. In particular, full faithfulness does not require a separate calculation on the
level-three fixed points.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] (A : Type*) [CommRing A]

attribute [local instance] instAlgebraR₁RealCR₂ in
/-- `FM2` on a pure tensor scales the scalar by `F2` and applies descended Frobenius. -/
lemma FM2_tmulπ₂ (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A)
    (s : (realC A).R₂) (m : M.M) :
    FM2 (Λ := Λ) A M (s ⊗ₜ[(realC A).R₁] m) =
      F2 (Λ := Λ) A s ⊗ₜ[(realC A).R₁] descentFrobenius (Λ := Λ) A M m := by
  have hsm : (s ⊗ₜ[(realC A).R₁] m : π₂s (realC A) M.M) =
      s • (realC A).secondFaceUnit M.M m := by
    rw [CosimplicialRing.secondFaceUnit_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hsm, map_smulₛₗ, descentFrobenius_spec, CosimplicialRing.secondFaceUnit_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- An underlying map commuting with Frobenius respects the descent isomorphisms. -/
lemma commute_φ_of_commute_frobenius {M N : NovikovDescentDatum (⊤ : AddSubgroup ℝ) A}
    (f : M.M →ₗ[(realC A).R₁] N.M)
    (hf : ∀ m, descentFrobenius (Λ := Λ) A N (f m) = f (descentFrobenius (Λ := Λ) A M m)) :
    N.φ.toLinearMap ∘ₗ baseChangeMap (realC A).π₁ f =
      baseChangeMap (realC A).π₂ f ∘ₗ M.φ.toLinearMap :=
  (realFrobeniusRightAction (Λ := Λ) A).commute_φ_of_commute_descendedAction
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A) (M := M) (N := N)
    (fun x hx => (existsUnique_delta_eq_of_fixed (Λ := Λ) A N x hx).exists)
    (recoverBottomMap_injective A N) f hf

/-- **Proposition 4.2.** The functor from real Novikov descent data to Novikov isocrystals
is fully faithful over any commutative ring. -/
noncomputable def descentToIsocrystalFullyFaithful :
    (descentToIsocrystal (Λ := Λ) A).FullyFaithful :=
  (realFrobeniusRightAction (Λ := Λ) A).fullyFaithful
    (realEffectiveSecondFace A) (realEffectiveSecondFaceEqualizer A)
    (fun N x hx => (existsUnique_delta_eq_of_fixed (Λ := Λ) A N x hx).exists)
    (recoverBottomMap_injective A)

end Novikov.Descent
