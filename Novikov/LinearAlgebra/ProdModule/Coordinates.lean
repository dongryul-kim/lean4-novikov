module

public import Novikov.LinearAlgebra.BaseChange -- shake: keep (direct API dependency)
public import Novikov.LinearAlgebra.BaseChange.Assoc -- shake: keep (baseChangeAssocOfEq)
public import Novikov.LinearAlgebra.ProdModule.Basic
public import Novikov.LinearAlgebra.ProdModule.Tensor -- shake: keep (evaluation on tensors)
public import Novikov.LinearAlgebra.SplitEmbedding
public import Mathlib.LinearAlgebra.TensorProduct.Tower -- shake: keep (baseChange)

/-!
# Base-change coordinates for uniformly bounded products

The same coordinate formula applies to scalar towers for the product module and each
fiber. Evaluation at a fiber preserves the coordinates of the product splitting.
-/

@[expose] public section

open TensorProduct

namespace Novikov.LinearAlgebra

namespace SplitEmbedding

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {N : ℕ}
variable (into : M →ₗ[A] (Fin N → A))

/-- Extending scalars further applies the scalar map to every coordinate. -/
lemma baseChangeCoord_cancelBaseChange
    (S T : Type*) [CommRing S] [CommRing T] [Algebra A S] [Algebra S T] [Algebra A T]
    [IsScalarTower A S T] (x : S ⊗[A] M) :
    baseChangeCoord into T
        (AlgebraTensorModule.cancelBaseChange A S T T M ((1 : T) ⊗ₜ[S] x)) =
      fun c => algebraMap S T (baseChangeCoord into S x c) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    ext c
    simp only [tmul_add, map_add, Pi.add_apply, hx, hy]
  | tmul s m =>
    ext c
    simp only [AlgebraTensorModule.cancelBaseChange_tmul, baseChangeCoord_tmul,
      Algebra.smul_def, map_mul, mul_one]
    rw [IsScalarTower.algebraMap_apply A S T]

/-- Coordinate formula along explicit ring maps, with a chosen composite. -/
lemma baseChangeCoord_assocOfEq (S T : Type*) [CommRing S] [CommRing T]
    (f : A →+* S) (g : S →+* T) {ρ : A →+* T} (h : g.comp f = ρ)
    (x : baseChangeAlong f M) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := ρ.toAlgebra
    baseChangeCoord into T (baseChangeAssocOfEq f g h M ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (baseChangeCoord into S x c) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := ρ.toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun h.symm)
  exact baseChangeCoord_cancelBaseChange into S T x

end SplitEmbedding

namespace FiniteProjectiveModule

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : ∀ i, FiniteProjectiveModule (K i))
variable (N : ℕ) (hN : ∀ i, Module.finrank (K i) (P i).M ≤ N)

/-- Finite-free coordinates of the product module after base change. -/
noncomputable def piUniformBaseChangeCoord
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S] :
    S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M →ₗ[S] (Fin N → S) :=
  SplitEmbedding.baseChangeCoord (piUniformIntoFree K P N hN) S

@[simp]
lemma piUniformBaseChangeCoord_tmul
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (s : S) (p : (piOfUniformFinrank K P N hN).M) :
    piUniformBaseChangeCoord K P N hN S (s ⊗ₜ[∀ i, K i] p) =
      fun c => piUniformIntoFree K P N hN p c • s :=
  SplitEmbedding.baseChangeCoord_tmul (piUniformIntoFree K P N hN) S s p

/-- Coordinates determine an element of the base-changed product module. -/
lemma piUniformBaseChangeCoord_injective
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S] :
    Function.Injective (piUniformBaseChangeCoord K P N hN S) :=
  SplitEmbedding.baseChangeCoord_injective (piUniformIntoFree K P N hN)
    (piUniformFromFree K P N hN) S (piUniformFromFree_comp_piUniformIntoFree K P N hN)

/-- Finite-free coordinates of one fiber after base change. -/
noncomputable def fiberBaseChangeCoord
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    S ⊗[K i] (P i).M →ₗ[S] (Fin N → S) :=
  SplitEmbedding.baseChangeCoord (fiberCoordIntoFree K P N hN i) S

@[simp]
lemma fiberBaseChangeCoord_tmul
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (s : S) (p : (P i).M) :
    fiberBaseChangeCoord K P N hN i S (s ⊗ₜ[K i] p) =
      fun c => fiberCoordIntoFree K P N hN i p c • s :=
  SplitEmbedding.baseChangeCoord_tmul (fiberCoordIntoFree K P N hN i) S s p

/-- Coordinates determine an element of the base-changed fiber. -/
lemma fiberBaseChangeCoord_injective (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    Function.Injective (fiberBaseChangeCoord K P N hN i S) :=
  SplitEmbedding.baseChangeCoord_injective (fiberCoordIntoFree K P N hN i)
    (fiberCoordFromFree K P N hN i) S (fiberCoordFromFree_comp_fiberCoordIntoFree K P N hN i)

/-- Evaluation at a fiber preserves the coordinates of the product splitting. -/
lemma fiberBaseChangeCoord_evalTensorPiEquiv
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (z : letI := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
      S ⊗[(∀ i, K i)] (∀ i, (P i).M)) (c : Fin N) :
    letI := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
    fiberBaseChangeCoord K P N hN i S (evalTensorPiEquiv K (fun i => (P i).M) i S z) c =
      piUniformBaseChangeCoord K P N hN S z c := by
  let := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
  suffices (fiberBaseChangeCoord K P N hN i S).comp
      (evalTensorPiEquiv K (fun i => (P i).M) i S).toLinearMap =
        piUniformBaseChangeCoord K P N hN S from congrFun (LinearMap.congr_fun this z) c
  apply AlgebraTensorModule.ext
  intro s p
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, evalTensorPiEquiv_tmul,
    fiberBaseChangeCoord_tmul]
  refine Eq.trans ?_ (piUniformBaseChangeCoord_tmul K P N hN S s p).symm
  ext j
  simp only [Algebra.smul_def]
  exact congrArg (fun a : K i => algebraMap (K i) S a * s)
    (piUniformIntoFree_apply K P N hN p j i).symm

/-- Coordinates commute with further scalar extension in a single fiber. -/
lemma fiberBaseChangeCoord_baseChange_assoc_eq
    (i : I) (S T : Type*) [CommRing S] [CommRing T]
    (f : K i →+* S) (g : S →+* T) {ρ : K i →+* T} (h : g.comp f = ρ)
    (x : baseChangeAlong f (P i).M) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := ρ.toAlgebra
    fiberBaseChangeCoord K P N hN i T (baseChangeAssocOfEq f g h (P i).M ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (fiberBaseChangeCoord K P N hN i S x c) :=
  SplitEmbedding.baseChangeCoord_assocOfEq (fiberCoordIntoFree K P N hN i) S T f g h x

/-- Product coordinates commute with a further extension in a tower of algebras. -/
lemma piUniformBaseChangeCoord_cancelBaseChange
    (S T : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    [CommRing T] [Algebra S T] [Algebra (∀ i, K i) T]
    [IsScalarTower (∀ i, K i) S T]
    (x : S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M) :
    piUniformBaseChangeCoord K P N hN T
        (AlgebraTensorModule.cancelBaseChange (∀ i, K i) S T T
          (piOfUniformFinrank K P N hN).M ((1 : T) ⊗ₜ[S] x)) =
      fun c => algebraMap S T (piUniformBaseChangeCoord K P N hN S x c) :=
  SplitEmbedding.baseChangeCoord_cancelBaseChange (piUniformIntoFree K P N hN) S T x

/-- Product coordinates commute with further scalar extension along explicit ring maps. -/
lemma piUniformBaseChangeCoord_baseChange_assoc
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T)
    (x : baseChangeAlong f (piOfUniformFinrank K P N hN).M) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (g.comp f).toAlgebra
    piUniformBaseChangeCoord K P N hN T
        (baseChangeAssoc f g (piOfUniformFinrank K P N hN).M ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (piUniformBaseChangeCoord K P N hN S x c) :=
  SplitEmbedding.baseChangeCoord_assocOfEq (piUniformIntoFree K P N hN) S T f g rfl x

/-- Product coordinates with an arbitrary scalar in the outer tensor factor. -/
lemma piUniformBaseChangeCoord_baseChange_assoc_tmul_apply
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T)
    (t : T) (x : baseChangeAlong f (piOfUniformFinrank K P N hN).M) (c : Fin N) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (g.comp f).toAlgebra
    piUniformBaseChangeCoord K P N hN T
        (baseChangeAssoc f g (piOfUniformFinrank K P N hN).M (t ⊗ₜ[S] x)) c =
      t * g (piUniformBaseChangeCoord K P N hN S x c) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  rw [tmul_eq_smul_one_tmul t x, map_smul, map_smul,
    piUniformBaseChangeCoord_baseChange_assoc]
  rfl

end FiniteProjectiveModule

end Novikov.LinearAlgebra
