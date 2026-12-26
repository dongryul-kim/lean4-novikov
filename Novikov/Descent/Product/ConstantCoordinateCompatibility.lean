module

public import Novikov.Descent.Product.Fiber
public import Novikov.LinearAlgebra.ProdModule.Coordinates
import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (associativity)
import Mathlib.Tactic.Ring
public import Novikov.Descent.Abstract.Constant -- shake: keep (constant descent)

/-!
# Product-constant pullback coordinate compatibility

This file defines finite-free coordinates on the `π₂`-pullback of the product
constant object and isolates the expensive mixed-face coordinate calculation.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract
open scoped BigOperators

namespace Novikov.Descent

noncomputable section

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]

/-- Finite-free coordinates on the `π₂`-pullback of the product constant object. -/
noncomputable def productConstPullbackCoordπ₂
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    π₂s (realC (∀ i, K i))
      (((vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (productConstModule K M)).M) →ₗ[(realC (∀ i, K i)).R₂]
      (Fin (productFiberRankBoundN K M) → (realC (∀ i, K i)).R₂) := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (∀ i, K i)
  let P := fiberConstModule K M
  let N := productFiberRankBoundN K M
  let hN := fiberConstModule_finrank_le K M
  letI : Module E.R₀ (productConstModule K M).M := (productConstModule K M).instModule
  letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  letI : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  letI : Algebra E.R₀ E.R₂ := (E.π₂.comp E.π₀).toAlgebra
  letI : Algebra (∀ i, K i) E.R₂ := (E.π₂.comp E.π₀).toAlgebra
  change (E.R₂ ⊗[E.R₁] (E.R₁ ⊗[E.R₀] (productConstModule K M).M)) →ₗ[E.R₂]
      (Fin N → E.R₂)
  exact (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₂).comp
    (baseChangeAssoc E.π₀ E.π₂ (productConstModule K M).M).toLinearMap

/-- The `π₂`-pullback coordinate of `1 ⊗ y` is obtained by applying `π₂` to the
coordinate of `y`. -/
lemma productConstPullbackCoordπ₂_one_tmul
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (y : ((vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (productConstModule K M)).M)
    (c : Fin (productFiberRankBoundN K M)) :
    letI : Algebra (∀ i, K i) (realC (∀ i, K i)).R₁ :=
      (novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (∀ i, K i)).π₀.toAlgebra
    productConstPullbackCoordπ₂ K M
      ((letI : Algebra (realC (∀ i, K i)).R₁ (realC (∀ i, K i)).R₂ :=
          (realC (∀ i, K i)).π₂.toAlgebra
        (1 : (realC (∀ i, K i)).R₂) ⊗ₜ[(realC (∀ i, K i)).R₁] y)) c =
    (realC (∀ i, K i)).π₂
      (FiniteProjectiveModule.piUniformBaseChangeCoord K (fiberConstModule K M)
        (productFiberRankBoundN K M) (fiberConstModule_finrank_le K M)
        (realC (∀ i, K i)).R₁ y c) := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (∀ i, K i)
  let P := fiberConstModule K M
  let N := productFiberRankBoundN K M
  let hN := fiberConstModule_finrank_le K M
  let : Module E.R₀ (productConstModule K M).M := (productConstModule K M).instModule
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra (∀ i, K i) E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  let : Algebra E.R₀ E.R₂ := (E.π₂.comp E.π₀).toAlgebra
  let : Algebra (∀ i, K i) E.R₂ := (E.π₂.comp E.π₀).toAlgebra
  change FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₂
      ((baseChangeAssoc E.π₀ E.π₂ (productConstModule K M).M)
        ((1 : E.R₂) ⊗ₜ[E.R₁] y)) c =
    E.π₂ (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ y c)
  have h := FiniteProjectiveModule.piUniformBaseChangeCoord_baseChange_assoc K P N hN
    E.R₁ E.R₂ E.π₀ E.π₂ y
  exact congrFun h c

section ProductConstPullbackCoordPi2Constant

attribute [local irreducible]
  FiniteProjectiveModule.piUniformBaseChangeCoord
  productConstPullbackCoordπ₂
  baseChangeAssoc

/-- Standard `π₂`-pullback coordinates of the constant descent isomorphism
applied to `1 ⊗ y`. -/
lemma productConstPullbackCoordπ₂_constant_φ_one_tmul
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i))
    (y : ((vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (productConstModule K M)).M)
    (c : Fin (productFiberRankBoundN K M)) :
    let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (∀ i, K i);
    let P := fiberConstModule K M;
    let N := productFiberRankBoundN K M;
    let hN := fiberConstModule_finrank_le K M;
    letI : Module E.R₀ (productConstModule K M).M := (productConstModule K M).instModule;
    letI : Module.Finite E.R₀ (productConstModule K M).M := (productConstModule K M).instFinite;
    letI : Module.Projective E.R₀ (productConstModule K M).M :=
      (productConstModule K M).instProjective;
    letI : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra;
    letI : Algebra (∀ i, K i) E.R₁ := E.π₀.toAlgebra;
    productConstPullbackCoordπ₂ K M
      ((DescentDatum.constant E (productConstModule K M).M).φ
        ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
          (1 : E.R₂) ⊗ₜ[E.R₁] y))) c =
    E.π₁ (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ y c) := by
  let E := novikovExtendedCosimplicialRing (⊤ : AddSubgroup ℝ) (∀ i, K i)
  let P := fiberConstModule K M
  let N := productFiberRankBoundN K M
  let hN := fiberConstModule_finrank_le K M
  let : Module E.R₀ (productConstModule K M).M := (productConstModule K M).instModule
  let : Module.Finite E.R₀ (productConstModule K M).M := (productConstModule K M).instFinite
  let : Module.Projective E.R₀ (productConstModule K M).M := (productConstModule K M).instProjective
  let : Algebra E.R₀ E.R₁ := E.π₀.toAlgebra
  let : Algebra (∀ i, K i) E.R₁ := E.π₀.toAlgebra
  let : Algebra E.R₁ E.R₂ := E.π₂.toAlgebra
  let : Module E.R₁ (realC (∀ i, K i)).R₂ := by
    change Module E.R₁ E.R₂
    infer_instance
  let : Algebra E.R₀ E.R₂ := (E.π₂.comp E.π₀).toAlgebra
  let : Algebra (∀ i, K i) E.R₂ := (E.π₂.comp E.π₀).toAlgebra
  let Y := E.R₁ ⊗[E.R₀] (productConstModule K M).M
  change Y at y
  let left : Y → E.R₂ := fun y =>
    productConstPullbackCoordπ₂ K M
      ((DescentDatum.constant E (productConstModule K M).M).φ
        ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
          (1 : E.R₂) ⊗ₜ[E.R₁] y))) c
  let right : Y → E.R₂ := fun y =>
    E.π₁ (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ y c)
  change left y = right y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
      have hleft_add : left (y + z) = left y + left z := by
        dsimp [left]
        have hφadd : (DescentDatum.constant E (productConstModule K M).M).φ
            ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
              (1 : E.R₂) ⊗ₜ[E.R₁] (y + z))) =
            (DescentDatum.constant E (productConstModule K M).M).φ
              ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
                (1 : E.R₂) ⊗ₜ[E.R₁] y)) +
            (DescentDatum.constant E (productConstModule K M).M).φ
              ((letI : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra;
                (1 : E.R₂) ⊗ₜ[E.R₁] z)) := by
          let : Algebra E.R₁ E.R₂ := E.π₁.toAlgebra
          exact (congrArg (fun q => (DescentDatum.constant E (productConstModule K M).M).φ q)
            (TensorProduct.tmul_add (R := E.R₁) (M := E.R₂)
              (N := Y) (1 : E.R₂) y z)).trans
            (map_add (DescentDatum.constant E (productConstModule K M).M).φ _ _)
        rw [hφadd]
        exact congrFun (map_add (productConstPullbackCoordπ₂ K M) _ _) c
      have hright_add : right (y + z) = right y + right z := by
        dsimp [right]
        have hcoordadd := congrFun
          (map_add (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁) y z) c
        calc
          E.π₁ (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ (y + z) c) =
              E.π₁ ((FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ y +
                FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ z) c) := by
                exact congrArg E.π₁ hcoordadd
          _ = E.π₁ (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ y c) +
              E.π₁ (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁ z c) := by
                rw [Pi.add_apply, map_add]
      rw [hleft_add, hright_add, hy, hz]
  | tmul s p =>
      dsimp [left, right]
      rw [DescentDatum.constant_φ_tmul, mul_one]
      unfold productConstPullbackCoordπ₂
      let : Module E.R₀ (FiniteProjectiveModule.piOfUniformFinrank K P N hN).M := by
        change Module (∀ i, K i) (FiniteProjectiveModule.piOfUniformFinrank K P N hN).M
        infer_instance
      change FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₂
          ((baseChangeAssoc E.π₀ E.π₂ (FiniteProjectiveModule.piOfUniformFinrank K P N hN).M)
            ((E.π₁ s) ⊗ₜ[E.R₁] ((1 : E.R₁) ⊗ₜ[∀ i, K i] p))) c =
        E.π₁ (FiniteProjectiveModule.piUniformBaseChangeCoord K P N hN E.R₁
          (s ⊗ₜ[∀ i, K i] p) c)
      have hassocCoord :=
        FiniteProjectiveModule.piUniformBaseChangeCoord_baseChange_assoc_tmul_apply
          K P N hN E.R₁ E.R₂ E.π₀ E.π₂ (E.π₁ s)
          ((1 : E.R₁) ⊗ₜ[∀ i, K i] p) c
      refine hassocCoord.trans ?_
      erw [FiniteProjectiveModule.piUniformBaseChangeCoord_tmul K P N hN E.R₁ 1 p,
        FiniteProjectiveModule.piUniformBaseChangeCoord_tmul K P N hN E.R₁ s p]
      change E.π₁ s * E.π₂
          (((FiniteProjectiveModule.piUniformIntoFree K P N hN p c) : (∀ i, K i)) •
            (1 : E.R₁)) =
        E.π₁ (((FiniteProjectiveModule.piUniformIntoFree K P N hN p c) : (∀ i, K i)) • s)
      simp only [Algebra.smul_def]
      rw [mul_one]
      rw [map_mul]
      have hcomp := congrArg (fun f : E.R₀ →+* E.R₂ =>
          f (FiniteProjectiveModule.piUniformIntoFree K P N hN p c))
        E.π₁_π₀_eq_π₂_π₀
      change E.π₁ s * E.π₂ (E.π₀ (FiniteProjectiveModule.piUniformIntoFree K P N hN p c)) =
        E.π₁ (E.π₀ (FiniteProjectiveModule.piUniformIntoFree K P N hN p c)) * E.π₁ s
      change E.π₁ (E.π₀ (FiniteProjectiveModule.piUniformIntoFree K P N hN p c)) =
        E.π₂ (E.π₀ (FiniteProjectiveModule.piUniformIntoFree K P N hN p c)) at hcomp
      rw [← hcomp]
      ring

end ProductConstPullbackCoordPi2Constant

end

end Novikov.Descent
