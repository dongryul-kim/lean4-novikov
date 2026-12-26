module

public import Novikov.Descent.Product.ToConstant
public import Novikov.Descent.Product.Dual
public import Novikov.Descent.Abstract.Dual -- shake: keep (double duality)
public import Novikov.LinearAlgebra.Projective.Hom -- shake: keep (dual coefficient module)

/-!
# The reverse comparison for product descent

This file constructs the morphism from the candidate constant descent datum
back to a descent datum over a product of algebraically closed fields. The
construction applies the forward comparison to the dual datum and then uses
finite-projective double-dual reflexivity.

## Main declarations

* `fromConstantModule`: the coefficient module sourcing the reverse map.
* `fromConstantFromDual`: the duality-produced morphism before source
  realignment.
* `fromConstant`: the reverse comparison with source `productConstModule`.
-/

@[expose] public section

open CategoryTheory TensorProduct Novikov.LinearAlgebra Novikov.Descent.Abstract
open scoped BigOperators

namespace Novikov.Descent

noncomputable section

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]

/-- The finite projective module that will source the duality-produced map back
to `M`: it is the ordinary dual of the product constant module attached to
`M.dual`. -/
noncomputable def fromConstantModule
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    FiniteProjectiveModule (∀ i, K i) :=
  FiniteProjectiveModule.dual (∀ i, K i) (productConstModule K M.dual)

/-- Source-module identification using the canonical fiber-dual comparison. -/
noncomputable def fromConstantModuleIsoProductConstModuleCompatible
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    fromConstantModule K M ≅ productConstModule K M :=
  (FiniteProjectiveModule.dualIso (∀ i, K i)
      (productConstModuleDualFiberIsoOf K M (fiberDescentDatumDualIso K M))).symm.trans
    (productConstModuleFiberDualsDualIsoProduct K M)

/-- The source-module identification after applying constant descent. -/
noncomputable def fromConstantSourceIsoProductConstModuleCompatible
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (fromConstantModule K M) ≅
      (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (productConstModule K M) :=
  (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).mapIso
    (fromConstantModuleIsoProductConstModuleCompatible K M)

/-- The forward comparison applied to the dual descent datum. -/
noncomputable def toDualConstant
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    M.dual ⟶ (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
      (productConstModule K M.dual) :=
  toConstant K M.dual

/-- Dualize `toDualConstant` and then identify the double dual with `M`. -/
noncomputable def fromConstantFromDual
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (fromConstantModule K M) ⟶ M :=
  ((productConstDescentDatumDualIso K M.dual).hom ≫ (toDualConstant K M).dual) ≫
    (DescentDatum.doubleDualIso M).inv

/-- The underlying linear map of the duality-produced morphism back to `M`. -/
noncomputable def fromDualConstantLinearMap
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    (((vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (fromConstantModule K M)).M) →ₗ[(realC (∀ i, K i)).R₁] M.M :=
  (fromConstantFromDual K M).toLinearMap

/-- The reverse comparison map with the intended constant source. -/
noncomputable def fromConstant
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)) :
    (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) (∀ i, K i)).obj
        (productConstModule K M) ⟶ M :=
  (fromConstantSourceIsoProductConstModuleCompatible K M).inv ≫ fromConstantFromDual K M

end

end Novikov.Descent
