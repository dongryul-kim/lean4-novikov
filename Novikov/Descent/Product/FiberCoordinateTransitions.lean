module

public import Novikov.Descent.Product.FiberCompatibility
public import Novikov.Descent.Product.GeneratorTransitions
import Novikov.Descent.Abstract.Constant -- shake: keep (constant descent association)
import Novikov.LinearAlgebra.ProdModule.Coordinates -- shake: keep (fiber coordinates)

/-!
# Fiber-coordinate transition identities for product-field descent

This file constructs pullback coordinates on the chosen constant fiber objects
and converts the fiber-trivialization compatibility into forward and inverse
coordinate transition identities.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract
open scoped BigOperators

namespace Novikov.Descent

noncomputable section

universe u v

variable {S : Type*} [SetLike S ℝ] {Γ : S}

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]

section FiberTrivializationPullbacks

attribute [local irreducible]
  fiberTrivializationLinearEquiv
  fiberConstGeneratorPullback₁
  fiberConstGeneratorPullback₂
  productFiberRankBoundN
  generatorTransitionCoeff
  LinearMap.baseChange

/-- The constant fiber descent isomorphism sends the `j`-th trivialized generator
to the finite sum with evaluated transition coefficients. -/
private lemma fiberConst_phi_generator_eq_sum
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j : Fin (productFiberRankBoundN K M)) :
    (fiberConstDescentDatum K M i).φ (fiberConstGeneratorPullback₁ K M i j) =
      ∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorTransitionCoeff K M j k)) • fiberConstGeneratorPullback₂ K M i k := by
  rw [← fiberGeneratorConstTriv_pullback₁ K M i j]
  rw [fiberTrivializationLinearEquiv_commute_φ_apply K M i]
  rw [fiber_phi_generator_eq_sum_fiberGenerator]
  let : Algebra (realC (K i)).R₁ (realC (K i)).R₂ := (realC (K i)).π₂.toAlgebra
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  rw [fiberGeneratorConstTriv_pullback₂]

/-- The inverse constant fiber descent isomorphism sends the `j`-th trivialized
generator to the finite sum with evaluated inverse-transition coefficients. -/
private lemma fiberConst_phi_symm_generator_eq_sum
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j : Fin (productFiberRankBoundN K M)) :
    (fiberConstDescentDatum K M i).φ.symm (fiberConstGeneratorPullback₂ K M i j) =
      ∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorInverseTransitionCoeff K M j k)) • fiberConstGeneratorPullback₁ K M i k := by
  rw [← fiberGeneratorConstTriv_pullback₂ K M i j]
  have hcomm := fiberTrivializationLinearEquiv_commute_φ_apply K M i
    ((fiberDescentDatum K M i).φ.symm (fiberGeneratorPullback₂ K M i j))
  rw [LinearEquiv.apply_symm_apply] at hcomm
  have hsymm : (fiberConstDescentDatum K M i).φ.symm
      ((letI : Algebra (realC (K i)).R₁ (realC (K i)).R₂ :=
        (realC (K i)).π₂.toAlgebra;
        LinearMap.baseChange (realC (K i)).R₂
          (fiberTrivializationLinearEquiv K M i).toLinearMap)
        (fiberGeneratorPullback₂ K M i j)) =
      (letI : Algebra (realC (K i)).R₁ (realC (K i)).R₂ :=
        (realC (K i)).π₁.toAlgebra;
        LinearMap.baseChange (realC (K i)).R₂
          (fiberTrivializationLinearEquiv K M i).toLinearMap)
        ((fiberDescentDatum K M i).φ.symm (fiberGeneratorPullback₂ K M i j)) := by
    rw [← hcomm]
    rw [LinearEquiv.symm_apply_apply]
  rw [hsymm]
  rw [fiber_phi_symm_generator_eq_sum_fiberGenerator]
  let : Algebra (realC (K i)).R₁ (realC (K i)).R₂ := (realC (K i)).π₁.toAlgebra
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  rw [fiberGeneratorConstTriv_pullback₁]

end FiberTrivializationPullbacks

/-- Coordinates on the `π₁`-pullback of a constant fiber object, obtained by
associating scalar extension and then applying the single-fiber finite-free
coordinate map. -/
private noncomputable def fiberConstPullbackCoordπ₁
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) :
    π₁s (realC (K i)) (fiberConstDescentDatum K M i).M →ₗ[(realC (K i)).R₂]
      (Fin (productFiberRankBoundN K M) → (realC (K i)).R₂) := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (K i)
  letI : Module E.R₀ (fiberConstModule K M i).M := (fiberConstModule K M i).instModule
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  letI : Algebra (K i) E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  change (E.R₂ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] (fiberConstModule K M i).M)) →ₗ[E.R₂]
      (Fin (productFiberRankBoundN K M) → E.R₂)
  exact (FiniteProjectiveModule.fiberBaseChangeCoord K (fiberConstModule K M)
    (productFiberRankBoundN K M) i E.R₂).comp
      (baseChangeAssocOfEq E.π₀ E.π₁ rfl (fiberConstModule K M i).M).toLinearMap

/-- Coordinates on the `π₂`-pullback of a constant fiber object, obtained by
associating to the same composite `π₁.comp π₀` as on the `π₁` side. -/
private noncomputable def fiberConstPullbackCoordπ₂
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) :
    π₂s (realC (K i)) (fiberConstDescentDatum K M i).M →ₗ[(realC (K i)).R₂]
      (Fin (productFiberRankBoundN K M) → (realC (K i)).R₂) := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (K i)
  letI : Module E.R₀ (fiberConstModule K M i).M := (fiberConstModule K M i).instModule
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  letI : Algebra (K i) E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  change (E.R₂ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] (fiberConstModule K M i).M)) →ₗ[E.R₂]
      (Fin (productFiberRankBoundN K M) → E.R₂)
  exact (FiniteProjectiveModule.fiberBaseChangeCoord K (fiberConstModule K M)
    (productFiberRankBoundN K M) i E.R₂).comp
      (baseChangeAssocOfEq E.π₀ E.π₂ E.π₁_π₀_eq_π₂_π₀.symm
        (fiberConstModule K M i).M).toLinearMap

/-- The `π₁`-pullback coordinate of `1 ⊗ y` is obtained by applying `π₁` to the
coordinate of `y`. -/
private lemma fiberConstPullbackCoordπ₁_one_tmul
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (y : (fiberConstDescentDatum K M i).M)
    (c : Fin (productFiberRankBoundN K M)) :
    fiberConstPullbackCoordπ₁ K M i
      ((letI : Algebra (realC (K i)).R₁ (realC (K i)).R₂ := (realC (K i)).π₁.toAlgebra
        (1 : (realC (K i)).R₂) ⊗ₜ[(realC (K i)).R₁] y)) c =
    (realC (K i)).π₁
      ((letI : Algebra (K i) (realC (K i)).R₁ :=
        (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (K i)).π₀.toAlgebra
       FiniteProjectiveModule.fiberBaseChangeCoord K (fiberConstModule K M)
        (productFiberRankBoundN K M) i (realC (K i)).R₁ y c)) := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (K i)
  have h := FiniteProjectiveModule.fiberBaseChangeCoord_baseChange_assoc_eq K
    (fiberConstModule K M) (productFiberRankBoundN K M) i E.R₁ E.R₂ E.π₀ E.π₁ rfl y
  exact congrFun h c

/-- The `π₂`-pullback coordinate of `1 ⊗ y` is obtained by applying `π₂` to the
coordinate of `y`. -/
private lemma fiberConstPullbackCoordπ₂_one_tmul
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (y : (fiberConstDescentDatum K M i).M)
    (c : Fin (productFiberRankBoundN K M)) :
    fiberConstPullbackCoordπ₂ K M i
      ((letI : Algebra (realC (K i)).R₁ (realC (K i)).R₂ := (realC (K i)).π₂.toAlgebra
        (1 : (realC (K i)).R₂) ⊗ₜ[(realC (K i)).R₁] y)) c =
    (realC (K i)).π₂
      ((letI : Algebra (K i) (realC (K i)).R₁ :=
        (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (K i)).π₀.toAlgebra
       FiniteProjectiveModule.fiberBaseChangeCoord K (fiberConstModule K M)
        (productFiberRankBoundN K M) i (realC (K i)).R₁ y c)) := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (K i)
  have h := FiniteProjectiveModule.fiberBaseChangeCoord_baseChange_assoc_eq K
    (fiberConstModule K M) (productFiberRankBoundN K M) i E.R₁ E.R₂ E.π₀ E.π₂
    E.π₁_π₀_eq_π₂_π₀.symm y
  exact congrFun h c

/-- Both pullback coordinate maps use the same scalar extension, so the descent
isomorphism disappears after applying coordinates. -/
private lemma fiberConstPullbackCoord_φ
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (z : π₁s (realC (K i)) (fiberConstDescentDatum K M i).M) :
    fiberConstPullbackCoordπ₂ K M i ((fiberConstDescentDatum K M i).φ z) =
      fiberConstPullbackCoordπ₁ K M i z := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (K i)
  let P := fiberConstModule K M i
  let : Module E.R₀ P.M := P.instModule
  let : Module.Finite E.R₀ P.M := P.instFinite
  let : Module.Projective E.R₀ P.M := P.instProjective
  let : Algebra (K i) E.R₂ := (E.π₁.comp E.π₀).toAlgebra
  exact congrArg (FiniteProjectiveModule.fiberBaseChangeCoord K (fiberConstModule K M)
    (productFiberRankBoundN K M) i E.R₂) (constantDescentDatum_baseChange_assoc_φ_apply E P.M z)

/-- Pullback coordinates of a `π₂` constant-generator pullback are the `π₂`
images of the trivialized generator coordinates. -/
private lemma fiberConstPullbackCoordπ₂_generator
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j c : Fin (productFiberRankBoundN K M)) :
    fiberConstPullbackCoordπ₂ K M i (fiberConstGeneratorPullback₂ K M i j) c =
      (realC (K i)).π₂
        (trivializedCoordFamily K M (productFiberGenerator K M j) c i) := by
  rw [fiberConstGeneratorPullback₂]
  rw [fiberConstPullbackCoordπ₂_one_tmul]
  rw [trivializedCoordFamily_generator_apply]

/-- Pullback coordinates of a `π₁` constant-generator pullback are the `π₁`
images of the trivialized generator coordinates. -/
private lemma fiberConstPullbackCoordπ₁_generator
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j c : Fin (productFiberRankBoundN K M)) :
    fiberConstPullbackCoordπ₁ K M i (fiberConstGeneratorPullback₁ K M i j) c =
      (realC (K i)).π₁
        (trivializedCoordFamily K M (productFiberGenerator K M j) c i) := by
  rw [fiberConstGeneratorPullback₁]
  rw [fiberConstPullbackCoordπ₁_one_tmul]
  rw [trivializedCoordFamily_generator_apply]

/-- The left side of the forward coordinate equality is the `π₂`-pullback
coordinate of the constant-fiber descent translate. -/
private lemma generatorForward_lhs_eq_pullback
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j c : Fin (productFiberRankBoundN K M)) :
    (realC (K i)).π₁ (trivializedCoordFamily K M (productFiberGenerator K M j) c i) =
      fiberConstPullbackCoordπ₂ K M i
        ((fiberConstDescentDatum K M i).φ (fiberConstGeneratorPullback₁ K M i j)) c := by
  rw [fiberConstPullbackCoord_φ, fiberConstPullbackCoordπ₁_generator]

/-- The left side of the inverse coordinate equality is the `π₁`-pullback
coordinate of the inverse constant-fiber descent translate. -/
private lemma generatorInverse_lhs_eq_pullback
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j c : Fin (productFiberRankBoundN K M)) :
    (realC (K i)).π₂ (trivializedCoordFamily K M (productFiberGenerator K M j) c i) =
      fiberConstPullbackCoordπ₁ K M i
        ((fiberConstDescentDatum K M i).φ.symm (fiberConstGeneratorPullback₂ K M i j)) c := by
  rw [← fiberConstPullbackCoord_φ, LinearEquiv.apply_symm_apply,
    fiberConstPullbackCoordπ₂_generator]

/-- Applying `π₂`-pullback coordinates to the forward transition sum gives the
right side of the forward coordinate equality. -/
private lemma fiberConstPullbackCoordπ₂_transition_sum
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j c : Fin (productFiberRankBoundN K M)) :
    fiberConstPullbackCoordπ₂ K M i
      (∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorTransitionCoeff K M j k)) •
          fiberConstGeneratorPullback₂ K M i k) c =
      ∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorTransitionCoeff K M j k)) *
          (realC (K i)).π₂ (trivializedCoordFamily K M (productFiberGenerator K M k) c i) := by
  simp only [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  erw [map_smul (fiberConstPullbackCoordπ₂ K M i), Pi.smul_apply, smul_eq_mul]
  rw [fiberConstPullbackCoordπ₂_generator]

/-- Applying `π₁`-pullback coordinates to the inverse transition sum gives the
right side of the inverse coordinate equality. -/
private lemma fiberConstPullbackCoordπ₁_inverse_transition_sum
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (i : I) (j c : Fin (productFiberRankBoundN K M)) :
    fiberConstPullbackCoordπ₁ K M i
      (∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorInverseTransitionCoeff K M j k)) •
          fiberConstGeneratorPullback₁ K M i k) c =
      ∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorInverseTransitionCoeff K M j k)) *
          (realC (K i)).π₁ (trivializedCoordFamily K M (productFiberGenerator K M k) c i) := by
  simp only [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  erw [map_smul (fiberConstPullbackCoordπ₁ K M i), Pi.smul_apply, smul_eq_mul]
  rw [fiberConstPullbackCoordπ₁_generator]


/-- Coordinate form of the forward descent relation for chosen generators. -/
def GeneratorForwardCoordinateEquality
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) : Prop :=
  ∀ (i : I) (j c : Fin (productFiberRankBoundN K M)),
    (realC (K i)).π₁ (trivializedCoordFamily K M (productFiberGenerator K M j) c i) =
      ∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorTransitionCoeff K M j k)) *
          (realC (K i)).π₂ (trivializedCoordFamily K M (productFiberGenerator K M k) c i)

/-- Coordinate form of the inverse descent relation for chosen generators. -/
def GeneratorInverseCoordinateEquality
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) : Prop :=
  ∀ (i : I) (j c : Fin (productFiberRankBoundN K M)),
    (realC (K i)).π₂ (trivializedCoordFamily K M (productFiberGenerator K M j) c i) =
      ∑ k : Fin (productFiberRankBoundN K M),
        (show (realC (K i)).R₂ from coeffwiseEvalRingHom
          (Γ := (⊤ : AddSubgroup ℝ)) (ι := Fin 2) K i
          (generatorInverseTransitionCoeff K M j k)) *
          (realC (K i)).π₁ (trivializedCoordFamily K M (productFiberGenerator K M k) c i)

/-- The forward coordinate equality for the chosen generators. -/
lemma generatorForwardCoordinateEquality
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    GeneratorForwardCoordinateEquality K M := by
  intro i j c
  rw [generatorForward_lhs_eq_pullback]
  rw [fiberConst_phi_generator_eq_sum]
  rw [fiberConstPullbackCoordπ₂_transition_sum]

/-- The inverse coordinate equality for the chosen generators. -/
lemma generatorInverseCoordinateEquality
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    GeneratorInverseCoordinateEquality K M := by
  intro i j c
  rw [generatorInverse_lhs_eq_pullback]
  rw [fiberConst_phi_symm_generator_eq_sum]
  rw [fiberConstPullbackCoordπ₁_inverse_transition_sum]
end

end Novikov.Descent
