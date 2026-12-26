module

public import Novikov.GPTDirect.Coordinates
public import Novikov.Descent.Basic -- shake: keep (constant functor and full faithfulness)
public import Novikov.Descent.Abstract.Basic -- shake: keep (fixed sections)
public import Novikov.Descent.Abstract.Constant -- shake: keep (fixed-section module)
public import Novikov.Descent.Abstract.CosimplicialRing -- shake: keep (augmentation)
import Novikov.Descent.Abstract.Category -- shake: keep (isomorphism criterion)
public import Novikov.Descent.Abstract.FullFaithful -- shake: keep (evaluation criterion)
import Novikov.LinearAlgebra.BaseChange -- shake: keep (base change units)
import Novikov.LinearAlgebra.Projective.Coordinates -- shake: keep (finite dual systems)
public import Novikov.LinearAlgebra.Projective -- shake: keep (coefficient category)
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Direct Novikov descent

For a finite projective module with descent datum, the cocycle matrix gives a finite
dual system of fixed vectors and linear forms which take constant values on fixed
vectors. The same reconstruction formula works over the coefficient ring and over
the Novikov ring. In particular the fixed sections are finite projective, and their
scalar extension recovers the original datum. No change of coefficients or exponents
is required.
-/

@[expose] public section

open CategoryTheory Novikov.Descent Novikov.Descent.Abstract Novikov.LinearAlgebra

namespace Novikov.GPTDirect

universe u v

private lemma finite_projective_of_coordinates {R P J : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Fintype J] (p : J → P) (r : J → Module.Dual R P)
    (h : ∀ x, x = ∑ i, r i x • p i) : Module.Finite R P ∧ Module.Projective R P := by
  let f := LinearMap.pi r
  let g : (J → R) →ₗ[R] P := ∑ i, (LinearMap.proj i).smulRight (p i)
  have hg : g.comp f = LinearMap.id := by
    ext x
    simpa only [g, f, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.id_apply] using (h x).symm
  exact ⟨Module.Finite.of_surjective g (fun x => ⟨f x, LinearMap.congr_fun hg x⟩),
    Module.Projective.of_split f g hg⟩

/-- A finite dual system descends if its vectors are fixed and its functionals send
fixed sections into the augmentation ring. -/
theorem isConstant_of_fixed_coordinates (E : ExtendedCosimplicialRing.{u, u, u, u})
    (hE : Function.Bijective (equalizerRingHom E)) (M : DescentDatum.{u} E.toCosimplicialRing)
    {J : Type*} [Fintype J] (p : J → M.fixedSections) (q : J → Module.Dual E.R₁ M.M)
    (h : ∀ m, m = ∑ i, q i m • (p i).val)
    (hq : ∀ i (x : M.fixedSections), ∃ a : E.R₀, q i x.val = E.π₀ a) :
    DescentDatum.IsConstant.{u, u, u, u, u} E M := by
  have hinj : Function.Injective E.π₀ := fun _ _ he => hE.1 (Subtype.ext he)
  let P := M.fixedSectionsSubmodule E
  let b : J → P := fun i => p i
  change ∀ i (x : P), ∃ a : E.R₀, q i x.val = E.π₀ a at hq
  choose a ha using hq
  let r (i : J) : Module.Dual E.R₀ P :=
    { toFun := fun x => a i x
      map_add' := by
        intro x y
        apply hinj
        rw [map_add, ← ha, ← ha, ← ha]
        exact map_add (q i) x.val y.val
      map_smul' := by
        intro c x
        apply hinj
        change E.π₀ (a i _) = E.π₀ (c * a i _)
        rw [map_mul, ← ha, ← ha]
        exact map_smul (q i) (E.π₀ c) x.val }
  have hr (x : P) : x = ∑ i, r i x • b i := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    refine (h x.val).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [ha i x]
    rfl
  obtain ⟨hfin, hproj⟩ := finite_projective_of_coordinates b r hr
  apply (DescentDatum.isConstant_iff_isIso_fixedSectionsEval hE).mpr
  apply (DescentDatum.isIso_iff_bijective _).mpr
  let inv : M.M →ₗ[E.R₁] baseChangeAlong E.π₀ P :=
    ∑ i, (q i).smulRight (baseChangeUnit E.π₀ (b i))
  have hinv (m : M.M) : inv m = ∑ i, q i m • baseChangeUnit E.π₀ (b i) := by
    simp only [inv, LinearMap.sum_apply, LinearMap.smulRight_apply]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · suffices inv.comp (DescentDatum.fixedSectionsEval E M).toLinearMap = LinearMap.id from
      fun x => LinearMap.congr_fun this x
    refine baseChange_ext E.π₀ (M := P) fun x => ?_
    change inv (DescentDatum.fixedSectionsEval E M (baseChangeUnit E.π₀ x)) = baseChangeUnit E.π₀ x
    rw [DescentDatum.fixedSectionsEval_unit, hinv]
    conv_rhs => rw [hr x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, ha i x]
    rfl
  · intro m
    erw [hinv, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h m).symm
    erw [map_smul, DescentDatum.fixedSectionsEval_unit]

variable {S : Type v} [SetLike S ℝ] [AddSubmonoidClass S ℝ]

/-- Every Novikov descent datum is constant, by extraction of cocycle coefficients. -/
theorem isConstant (Γ : S) (A : Type u) [CommRing A] (M : NovikovDescentDatum.{v, u, u} Γ A) :
    NovikovDescentDatum.IsConstant.{v, u, u} Γ A M := by
  obtain ⟨n, b, l, hb⟩ := exists_sum_dual_smul (novikovCosimplicialRing Γ A).R₁ M.M
  obtain ⟨W, p, q, h, hq⟩ := exists_fixed_coordinates M b l hb
  exact isConstant_of_fixed_coordinates (novikovExtendedCosimplicialRing Γ A)
    (novikovExtendedCosimplicialRing_equalizer_bijective Γ A) M p q h hq

/-- Direct proof of the Novikov descent theorem for arbitrary `A` and `Γ`. -/
theorem vectToNovikovDescent_isEquivalence (Γ : S) (A : Type u) [CommRing A] :
    (vectToNovikovDescent.{v, u, u} Γ A).IsEquivalence :=
  let ff := vectToNovikovDescentFullyFaithful.{v, u, u} Γ A
  ⟨ff.faithful, ff.full, ⟨isConstant Γ A⟩⟩

/-- The equivalence obtained by direct descent. -/
noncomputable def vectToNovikovDescentEquivalence (Γ : S) (A : Type u) [CommRing A] :
    FiniteProjectiveModule.{u, u} A ≌ NovikovDescentDatum.{v, u, u} Γ A :=
  let := vectToNovikovDescent_isEquivalence Γ A
  (vectToNovikovDescent Γ A).asEquivalence

end Novikov.GPTDirect
