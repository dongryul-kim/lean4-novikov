module

public import Novikov.Isocrystal.Basic
public import Novikov.Miscellany.Semilinear
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of Novikov isocrystals

A coefficient-ring homomorphism induces a homomorphism of real Novikov series
that commutes with Frobenius. This file uses that compatibility to base-change
Novikov isocrystals and their morphisms and packages the construction as a
functor.

## Main declarations

* `realNovikovSeriesAlgebra`: the Novikov-series algebra structure induced by a
  coefficient map.
* `baseChange`: coefficient base change of a Novikov isocrystal.
* `NovikovIsocrystal.baseChange_M`: its explicit tensor-product carrier.
* `NovikovIsocrystal.baseChange_F_tmul`: its Frobenius formula on pure tensors;
  `baseChange_F_tmul` remains the compatibility name.
* `baseChangeMap`: scalar extension of an isocrystal morphism using the standard
  explicit-ring-hom base-change map.
* `NovikovIsocrystal.baseChangeMap_tmul`: its pure-tensor formula.
* `baseChangeFunctor`: the resulting additive functor on Novikov isocrystals.
-/

@[expose] public section

open CategoryTheory
open TensorProduct

namespace Novikov
variable {Λ : ℝ} [hΛ1 : Fact (Λ > 1)]

section BaseChange

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

/-- The `A`-algebra structure sending `a` to the constant series with value `f a`. -/
@[reducible]
noncomputable def realNovikovSeriesBaseAlgebra : Algebra A (RealNovikovSeries B) :=
  Algebra.compHom (RealNovikovSeries B) f

/-- The `RealNovikovSeries A`-algebra structure induced by applying `f` coefficientwise. -/
@[reducible]
noncomputable def realNovikovSeriesAlgebra : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
  (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f).toAlgebra

lemma frobeniusRingHom_comp_baseChange :
    (frobeniusRingHom (Λ := Λ) (A := B)).comp
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) =
    (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f).comp
      (frobeniusRingHom (Λ := Λ) (A := A)) := by
  apply RingHom.ext; intro s; ext d
  dsimp [frobeniusRingHom]
  simp [mapRingHom_apply]

/-- The image of `mapRingHom` on real Novikov series is closed when `B` has
discrete topology. -/
lemma realNovikovSeriesRingHom_closed_range [TopologicalSpace B] [DiscreteTopology B] :
    IsClosed (Set.range (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) :
      Set (RealNovikovSeries B)) :=
  map_range_closed (Γ := (⊤ : AddSubgroup ℝ)) f.toAddMonoidHom

end BaseChange

section BaseChangeFunctor

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

-- Synthesizing Module.Projective is expensive
/-- Coefficient base change of a Novikov isocrystal, with Frobenius obtained by
scalar extension of its semilinear automorphism. -/
noncomputable def baseChange (M : NovikovIsocrystal (Λ := Λ) A) : NovikovIsocrystal (Λ := Λ) B :=
  letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
  letI : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
  let φ_A := frobeniusRingEquiv (Λ := Λ) (A := A)
  let φ_B := frobeniusRingEquiv (Λ := Λ) (A := B)
  let rnghom := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f
  haveI : Module.Finite (RealNovikovSeries B) ((RealNovikovSeries B) ⊗[RealNovikovSeries A] M.M) :=
    Module.Finite.base_change (RealNovikovSeries A) (RealNovikovSeries B) M.M
  haveI : Module.Projective (RealNovikovSeries B)
      ((RealNovikovSeries B) ⊗[RealNovikovSeries A] M.M) :=
    Novikov.Miscellany.baseChange_projective M.M
  have h_comm : φ_B.toRingHom.comp rnghom = rnghom.comp φ_A.toRingHom := by
    change (frobeniusRingHom (Λ := Λ) (A := B)).comp
        (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) =
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f).comp
        (frobeniusRingHom (Λ := Λ) (A := A))
    exact frobeniusRingHom_comp_baseChange (Λ := Λ) f
  { M := (RealNovikovSeries B) ⊗[RealNovikovSeries A] M.M
    frobeniusEquiv := Novikov.Miscellany.baseChangeSemilinearMapEquiv rnghom φ_A φ_B
      ⟨h_comm⟩ M.M M.M M.frobeniusEquiv }

lemma baseChange_F_tmul (M : NovikovIsocrystal (Λ := Λ) A) (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    letI : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
    (baseChange f M).frobeniusEquiv (b ⊗ₜ[RealNovikovSeries A] m) =
    (frobeniusRingHom (Λ := Λ) (A := B)) b ⊗ₜ[RealNovikovSeries A] M.frobeniusEquiv m := by
  rfl

namespace NovikovIsocrystal

/-- The carrier of coefficient base change is the standard tensor product. -/
lemma baseChange_M (M : NovikovIsocrystal (Λ := Λ) A) :
    (baseChange f M).M =
      (letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
        realNovikovSeriesAlgebra f
       RealNovikovSeries B ⊗[RealNovikovSeries A] M.M) :=
  rfl

/-- The Frobenius on coefficient base change, evaluated on a pure tensor. -/
@[simp]
lemma baseChange_F_tmul (M : NovikovIsocrystal (Λ := Λ) A)
    (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
      realNovikovSeriesAlgebra f
    letI : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
    (baseChange f M).frobeniusEquiv (b ⊗ₜ[RealNovikovSeries A] m) =
      frobeniusRingHom (Λ := Λ) (A := B) b ⊗ₜ[RealNovikovSeries A] M.frobeniusEquiv m :=
  Novikov.baseChange_F_tmul f M b m

end NovikovIsocrystal

/-- Coefficient base change of an isocrystal morphism. Its underlying map is
standard scalar extension, and generic semilinear naturality supplies Frobenius
compatibility. -/
noncomputable def baseChangeMap {M N : NovikovIsocrystal (Λ := Λ) A} (φ : M ⟶ N) :
    baseChange f M ⟶ baseChange f N :=
  letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
  letI : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
  let φ_A := frobeniusRingEquiv (Λ := Λ) (A := A)
  let φ_B := frobeniusRingEquiv (Λ := Λ) (A := B)
  let rnghom := mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f
  have h_comm : Novikov.Miscellany.RingEquivIntertwines φ_A φ_B rnghom := by
    constructor
    change (frobeniusRingHom (Λ := Λ) (A := B)).comp
        (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) =
      (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f).comp
        (frobeniusRingHom (Λ := Λ) (A := A))
    exact frobeniusRingHom_comp_baseChange (Λ := Λ) f
  { toLinearMap := Novikov.Miscellany.baseChangeMap rnghom φ.toLinearMap
    commute_frobenius := fun x =>
      Novikov.Miscellany.baseChangeSemilinearMapEquiv_baseChangeMap
        rnghom φ_A φ_B h_comm M.frobeniusEquiv N.frobeniusEquiv φ.toLinearMap φ.toLinearMap
        φ.commute_frobenius x }

namespace NovikovIsocrystal

/-- The underlying linear map of coefficient base change is the standard
scalar extension of the original isocrystal morphism. -/
@[simp]
lemma baseChangeMap_toLinearMap {M N : NovikovIsocrystal (Λ := Λ) A} (φ : M ⟶ N) :
    (baseChangeMap f φ).toLinearMap =
      Novikov.Miscellany.baseChangeMap
        (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) φ.toLinearMap :=
  rfl

/-- Coefficient base change of an isocrystal morphism on a pure tensor. -/
@[simp]
lemma baseChangeMap_tmul {M N : NovikovIsocrystal (Λ := Λ) A} (φ : M ⟶ N)
    (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    letI : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
    baseChangeMap f φ (b ⊗ₜ[RealNovikovSeries A] m) =
      b ⊗ₜ[RealNovikovSeries A] φ m :=
  Novikov.Miscellany.baseChangeMap_tmul
    (mapRingHom (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit) f) φ.toLinearMap b m

/-- Coefficient base change preserves the zero isocrystal morphism. -/
@[simp]
lemma baseChangeMap_zero (M N : NovikovIsocrystal (Λ := Λ) A) :
    baseChangeMap f (0 : M ⟶ N) = 0 := by
  apply hom_ext
  let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
    realNovikovSeriesAlgebra f
  exact LinearMap.baseChange_zero

/-- Coefficient base change preserves addition of isocrystal morphisms. -/
@[simp]
lemma baseChangeMap_add {M N : NovikovIsocrystal (Λ := Λ) A} (φ ψ : M ⟶ N) :
    baseChangeMap f (φ + ψ) = baseChangeMap f φ + baseChangeMap f ψ := by
  apply hom_ext
  let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
    realNovikovSeriesAlgebra f
  exact LinearMap.baseChange_add φ.toLinearMap ψ.toLinearMap

end NovikovIsocrystal

/-- Compatibility name for `NovikovIsocrystal.baseChangeMap_tmul`. -/
lemma baseChange_toLinearMap_tmul (M N : NovikovIsocrystal (Λ := Λ) A) (φ : M ⟶ N)
    (b : RealNovikovSeries B) (m : M.M) :
    letI : Algebra (RealNovikovSeries A) (RealNovikovSeries B) := realNovikovSeriesAlgebra f
    letI : Module (RealNovikovSeries A) (RealNovikovSeries B) := Algebra.toModule
    (baseChangeMap f φ).toLinearMap (b ⊗ₜ[RealNovikovSeries A] m) =
      b ⊗ₜ[RealNovikovSeries A] φ.toLinearMap m :=
  NovikovIsocrystal.baseChangeMap_tmul f φ b m

/-- Coefficient base change as a functor on Novikov isocrystals. -/
noncomputable def baseChangeFunctor : NovikovIsocrystal (Λ := Λ) A ⥤
    NovikovIsocrystal (Λ := Λ) B where
  obj := baseChange f
  map := baseChangeMap f
  map_id M := by
    apply NovikovIsocrystal.hom_ext
    let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
      realNovikovSeriesAlgebra f
    exact LinearMap.baseChange_id
  map_comp φ ψ := by
    apply NovikovIsocrystal.hom_ext
    let : Algebra (RealNovikovSeries A) (RealNovikovSeries B) :=
      realNovikovSeriesAlgebra f
    exact LinearMap.baseChange_comp (A := RealNovikovSeries B)
      φ.toLinearMap ψ.toLinearMap

namespace NovikovIsocrystal

@[simp]
lemma baseChangeFunctor_obj (M : NovikovIsocrystal (Λ := Λ) A) :
    (baseChangeFunctor f).obj M = baseChange f M :=
  rfl

@[simp 900]
lemma baseChangeFunctor_map {M N : NovikovIsocrystal (Λ := Λ) A} (φ : M ⟶ N) :
    (baseChangeFunctor f).map φ = baseChangeMap f φ :=
  rfl

/-- Coefficient base change is additive on isocrystal morphisms. -/
noncomputable instance baseChangeFunctorAdditive :
    (baseChangeFunctor (Λ := Λ) f).Additive where
  map_add := by
    intro M N φ ψ
    exact baseChangeMap_add f φ ψ

end NovikovIsocrystal

end BaseChangeFunctor

end Novikov
