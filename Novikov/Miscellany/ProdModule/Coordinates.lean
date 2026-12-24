import Novikov.Miscellany.ProdModule.Basic
import Novikov.Miscellany.ProdModule.Tensor

/-!
# Base-change coordinates for uniformly bounded products

This file defines finite-free coordinates for base changes of uniformly bounded
product modules and their individual fibers, together with evaluation,
associativity, congruence, and injectivity formulas.
-/

open LinearMap TensorProduct CategoryTheory
open scoped BigOperators

namespace Novikov.Miscellany

namespace FiniteProjectiveModule

variable {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
variable (P : ∀ i, FiniteProjectiveModule (K i))
variable (N : ℕ) (hN : ∀ i, Module.finrank (K i) (P i).M ≤ N)

/-- Base change of the split injection into the finite free module. -/
noncomputable def piUniformBaseChangeIntoFree
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S] :
    S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M →ₗ[S]
      S ⊗[∀ i, K i] (Fin N → ∀ i, K i) :=
  LinearMap.baseChange S (piUniformIntoFree K P N hN)

/-- Coordinates of a base-changed `piOfUniformFinrank` element in the ambient
finite free module. -/
noncomputable def piUniformBaseChangeCoord
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S] :
    S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M →ₗ[S] (Fin N → S) :=
  (TensorProduct.piScalarRight (∀ i, K i) S S (Fin N)).toLinearMap.comp
    (piUniformBaseChangeIntoFree K P N hN S)

@[simp]
lemma piUniformBaseChangeCoord_tmul
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (s : S) (p : (piOfUniformFinrank K P N hN).M) :
    piUniformBaseChangeCoord K P N hN S (s ⊗ₜ[∀ i, K i] p) =
      fun c => ((piUniformIntoFree K P N hN p c) : (∀ i, K i)) • s := by
  ext c
  simp [piUniformBaseChangeCoord, piUniformBaseChangeIntoFree]

/-- Coordinates in a single fiber after base change to an algebra over that
fiber. -/
noncomputable def fiberBaseChangeCoord
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    S ⊗[K i] (P i).M →ₗ[S] (Fin N → S) :=
  (TensorProduct.piScalarRight (K i) S S (Fin N)).toLinearMap.comp
    (LinearMap.baseChange S (fiberCoordIntoFree K P N i))

@[simp]
lemma fiberBaseChangeCoord_tmul
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (s : S) (p : (P i).M) :
    fiberBaseChangeCoord K P N i S (s ⊗ₜ[K i] p) =
      fun c => (fiberCoordIntoFree K P N i p c) • s := by
  ext c
  simp [fiberBaseChangeCoord]

/-- The evaluation tensor equivalence preserves the explicit finite-free
coordinates used for uniformly bounded product modules. -/
lemma fiberBaseChangeCoord_evalTensorPiEquiv
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S]
    (z : (letI : Algebra (∀ i, K i) S :=
        ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra;
      S ⊗[(∀ i, K i)] (∀ i, (P i).M)))
    (c : Fin N) :
    (letI : Algebra (∀ i, K i) S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra;
      fiberBaseChangeCoord K P N i S
        ((evalTensorPiEquiv K (fun i => (P i).M) i S) z) c) =
      (letI : Algebra (∀ i, K i) S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra;
        piUniformBaseChangeCoord K P N hN S z c) := by
  classical
  let A := ∀ i, K i
  letI : Algebra A S := ((algebraMap (K i) S).comp (Pi.evalRingHom K i)).toAlgebra
  induction z using TensorProduct.induction_on with
  | zero =>
      exact (congrFun (map_zero (piUniformBaseChangeCoord K P N hN S)) c).symm
  | add x y hx hy =>
      rw [map_add, map_add]
      rw [Pi.add_apply]
      rw [hx, hy]
      exact (congrFun (map_add (piUniformBaseChangeCoord K P N hN S) x y) c).symm
  | tmul s p =>
      rw [evalTensorPiEquiv_tmul]
      rw [fiberBaseChangeCoord_tmul]
      have hcoord := congrFun (piUniformBaseChangeCoord_tmul K P N hN S s p) c
      calc
        (fun c => (fiberCoordIntoFree K P N i) (p i) c • s) c =
            (piUniformIntoFree K P N hN p c) • s := by
          simp only [Algebra.smul_def]
          change (algebraMap (K i) S) ((fiberCoordIntoFree K P N i) (p i) c) * s =
            (algebraMap (K i) S) (((piUniformIntoFree K P N hN) p c) i) * s
          exact congrArg (fun a : K i => algebraMap (K i) S a * s)
            (piUniformIntoFree_apply K P N hN p c i).symm
        _ = (piUniformBaseChangeCoord K P N hN S) (s ⊗ₜ[(∀ i, K i)] p) c :=
          hcoord.symm

/-- Coordinates commute with a further scalar extension in a single fiber. -/
lemma fiberBaseChangeCoord_baseChange_assoc
    (i : I) (S T : Type*) [CommRing S] [CommRing T]
    (f : K i →+* S) (g : S →+* T)
    (x : baseChange_along f (P i).M) :
    letI : Algebra (K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (K i) T := (g.comp f).toAlgebra
    fiberBaseChangeCoord K P N i T
        ((baseChange_assoc f g (P i).M) ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (fiberBaseChangeCoord K P N i S x c) := by
  letI : Algebra (K i) S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra (K i) T := (g.comp f).toAlgebra
  change fiberBaseChangeCoord K P N i T
        ((baseChange_assoc f g (P i).M) ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (fiberBaseChangeCoord K P N i S x c)
  induction x using TensorProduct.induction_on with
  | zero =>
      ext c
      simp
  | add x y hx hy =>
      ext c
      rw [TensorProduct.tmul_add, map_add]
      simp [hx, hy]
  | tmul s p =>
      ext c
      simp [fiberBaseChangeCoord, Algebra.smul_def]
      rfl

/-- Version of `fiberBaseChangeCoord_baseChange_assoc` using
`baseChange_assoc_eq`. -/
lemma fiberBaseChangeCoord_baseChange_assoc_eq
    (i : I) (S T : Type*) [CommRing S] [CommRing T]
    (f : K i →+* S) (g : S →+* T) {ρ : K i →+* T} (h : g.comp f = ρ)
    (x : baseChange_along f (P i).M) :
    letI : Algebra (K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (K i) T := ρ.toAlgebra
    fiberBaseChangeCoord K P N i T
        ((baseChange_assoc_eq f g h (P i).M) ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (fiberBaseChangeCoord K P N i S x c) := by
  subst h
  exact fiberBaseChangeCoord_baseChange_assoc K P N i S T f g x

/-- The coordinate map after any base change is injective. -/
lemma piUniformBaseChangeCoord_injective
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S] :
    Function.Injective (piUniformBaseChangeCoord K P N hN S) := by
  intro x y hxy
  let A := ∀ i, K i
  let into := piUniformIntoFree K P N hN
  let down := piUniformFromFree K P N hN
  let e := TensorProduct.piScalarRight A S S (Fin N)
  have hinto : (LinearMap.baseChange S into) x = (LinearMap.baseChange S into) y := by
    change e ((LinearMap.baseChange S into) x) = e ((LinearMap.baseChange S into) y) at hxy
    exact e.injective hxy
  have hsplit : (LinearMap.baseChange S down).comp (LinearMap.baseChange S into) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, piUniformFromFree_comp_piUniformIntoFree,
      LinearMap.baseChange_id]
  have h := congrArg (fun z => (LinearMap.baseChange S down) z) hinto
  change ((LinearMap.baseChange S down).comp (LinearMap.baseChange S into)) x =
    ((LinearMap.baseChange S down).comp (LinearMap.baseChange S into)) y at h
  simpa [hsplit] using h

/-- Coordinates commute with the canonical cancellation equivalence for a further
scalar extension `S → T`. -/
lemma piUniformBaseChangeCoord_cancelBaseChange
    (S T : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    [CommRing T] [Algebra S T] [Algebra (∀ i, K i) T]
    [IsScalarTower (∀ i, K i) S T]
    (x : S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M) :
    piUniformBaseChangeCoord K P N hN T
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange (∀ i, K i) S T T
          (piOfUniformFinrank K P N hN).M)
          ((1 : T) ⊗ₜ[S] x)) =
      fun c => algebraMap S T (piUniformBaseChangeCoord K P N hN S x c) := by
  classical
  induction x using TensorProduct.induction_on with
  | zero =>
      ext c
      simp
  | add x y hx hy =>
      ext c
      rw [TensorProduct.tmul_add, map_add]
      simp [hx, hy]
  | tmul s p =>
      ext c
      simp only [piUniformBaseChangeCoord, piUniformBaseChangeIntoFree,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.comp_apply, LinearMap.baseChange_tmul]
      change (TensorProduct.piScalarRight (∀ i, K i) T T (Fin N))
          ((s • (1 : T)) ⊗ₜ[∀ i, K i] (piUniformIntoFree K P N hN p)) c =
        algebraMap S T ((TensorProduct.piScalarRight (∀ i, K i) S S (Fin N))
          (s ⊗ₜ[∀ i, K i] (piUniformIntoFree K P N hN p)) c)
      simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
        Algebra.smul_def, map_mul]
      rw [IsScalarTower.algebraMap_apply ((i : I) → K i) S T]
      ring

/-- Coordinates commute with a further scalar extension.  After extending an
`S`-valued base-changed element to `T`, its finite-free coordinates are obtained
by applying the ring map `S → T` to the original coordinates. -/
lemma piUniformBaseChangeCoord_baseChange_assoc
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T)
    (x : baseChange_along f (piOfUniformFinrank K P N hN).M) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (∀ i, K i) T := (g.comp f).toAlgebra
    piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc f g (piOfUniformFinrank K P N hN).M)
          ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (piUniformBaseChangeCoord K P N hN S x c) := by
  classical
  letI : Algebra (∀ i, K i) S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra (∀ i, K i) T := (g.comp f).toAlgebra
  change piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc f g (piOfUniformFinrank K P N hN).M)
          ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (piUniformBaseChangeCoord K P N hN S x c)
  induction x using TensorProduct.induction_on with
  | zero =>
      ext c
      simp
  | add x y hx hy =>
      ext c
      rw [TensorProduct.tmul_add, map_add]
      simp [hx, hy]
  | tmul s p =>
      ext c
      simp [piUniformBaseChangeCoord, piUniformBaseChangeIntoFree, Algebra.smul_def]
      rfl

/-- Scalar version of `piUniformBaseChangeCoord_baseChange_assoc`. -/
lemma piUniformBaseChangeCoord_baseChange_assoc_tmul_apply
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T)
    (t : T) (x : baseChange_along f (piOfUniformFinrank K P N hN).M)
    (c : Fin N) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (∀ i, K i) T := (g.comp f).toAlgebra
    piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc f g (piOfUniformFinrank K P N hN).M)
          (t ⊗ₜ[S] x)) c =
      t * g (piUniformBaseChangeCoord K P N hN S x c) := by
  letI : Algebra (∀ i, K i) S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra (∀ i, K i) T := (g.comp f).toAlgebra
  have ht : (t ⊗ₜ[S] x : T ⊗[S] baseChange_along f (piOfUniformFinrank K P N hN).M) =
      t • ((1 : T) ⊗ₜ[S] x) := by
    rw [TensorProduct.smul_tmul']
    simp
  rw [ht]
  rw [map_smul]
  rw [map_smul]
  change t * (piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc f g (piOfUniformFinrank K P N hN).M)
          ((1 : T) ⊗ₜ[S] x)) c) = _
  have hcoord := congrFun
    (piUniformBaseChangeCoord_baseChange_assoc K P N hN S T f g x) c
  rw [hcoord]

/-- Version of `piUniformBaseChangeCoord_baseChange_assoc` using
`baseChange_assoc_eq`. -/
lemma piUniformBaseChangeCoord_baseChange_assoc_eq
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T) {ρ : (∀ i, K i) →+* T}
    (h : g.comp f = ρ)
    (x : baseChange_along f (piOfUniformFinrank K P N hN).M) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (∀ i, K i) T := ρ.toAlgebra
    piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc_eq f g h (piOfUniformFinrank K P N hN).M)
          ((1 : T) ⊗ₜ[S] x)) =
      fun c => g (piUniformBaseChangeCoord K P N hN S x c) := by
  subst h
  exact piUniformBaseChangeCoord_baseChange_assoc K P N hN S T f g x

/-- Pointwise version of `piUniformBaseChangeCoord_baseChange_assoc_eq`. -/
lemma piUniformBaseChangeCoord_baseChange_assoc_eq_apply
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T) {ρ : (∀ i, K i) →+* T}
    (h : g.comp f = ρ)
    (x : baseChange_along f (piOfUniformFinrank K P N hN).M)
    (c : Fin N) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (∀ i, K i) T := ρ.toAlgebra
    piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc_eq f g h (piOfUniformFinrank K P N hN).M)
          ((1 : T) ⊗ₜ[S] x)) c =
      g (piUniformBaseChangeCoord K P N hN S x c) := by
  exact congrFun (piUniformBaseChangeCoord_baseChange_assoc_eq K P N hN S T f g h x) c

/-- Product finite-free coordinates are unchanged by the canonical congruence
between base changes along propositionally equal ring homomorphisms. -/
lemma piUniformBaseChangeCoord_congrRingHom
    (S : Type*) [CommRing S]
    {f g : (∀ i, K i) →+* S} (h : f = g)
    (x : letI : Algebra (∀ i, K i) S := f.toAlgebra;
      S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M)
    (c : Fin N) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    piUniformBaseChangeCoord K P N hN S x c =
      letI : Algebra (∀ i, K i) S := g.toAlgebra
      piUniformBaseChangeCoord K P N hN S
        ((baseChangeCongrRingHom (f := f) (g := g) h
          (piOfUniformFinrank K P N hN).M) x) c := by
  subst h
  rfl

section AssocEqCongr

attribute [local irreducible] piUniformBaseChangeCoord baseChange_assoc baseChange_assoc_eq

/-- Coordinates after `baseChange_assoc_eq` agree with coordinates after ordinary
`baseChange_assoc`, after transporting the composite scalar map along the
specified equality. -/
lemma piUniformBaseChangeCoord_baseChange_assoc_eq_congr
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T) {ρ : (∀ i, K i) →+* T}
    (h : g.comp f = ρ)
    (z : letI : Algebra (∀ i, K i) S := f.toAlgebra;
      letI : Algebra S T := g.toAlgebra;
      T ⊗[S] (S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M))
    (c : Fin N) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (∀ i, K i) T := (g.comp f).toAlgebra
    piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc f g (piOfUniformFinrank K P N hN).M) z) c =
      letI : Algebra (∀ i, K i) T := ρ.toAlgebra
      piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc_eq f g h (piOfUniformFinrank K P N hN).M) z) c := by
  letI : Algebra (∀ i, K i) S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra (∀ i, K i) T := (g.comp f).toAlgebra
  have hcoord := piUniformBaseChangeCoord_congrRingHom K P N hN T h
    ((baseChange_assoc f g (piOfUniformFinrank K P N hN).M) z) c
  rw [baseChange_assoc_eq_apply_eq_congr]
  exact hcoord

end AssocEqCongr

/-- Scalar version of `piUniformBaseChangeCoord_baseChange_assoc_eq_apply`. -/
lemma piUniformBaseChangeCoord_baseChange_assoc_eq_tmul_apply
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T) {ρ : (∀ i, K i) →+* T}
    (h : g.comp f = ρ)
    (t : T) (x : baseChange_along f (piOfUniformFinrank K P N hN).M)
    (c : Fin N) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (∀ i, K i) T := ρ.toAlgebra
    piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc_eq f g h (piOfUniformFinrank K P N hN).M)
          (t ⊗ₜ[S] x)) c =
      t * g (piUniformBaseChangeCoord K P N hN S x c) := by
  letI : Algebra (∀ i, K i) S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra (∀ i, K i) T := ρ.toAlgebra
  have ht : (t ⊗ₜ[S] x : T ⊗[S] baseChange_along f (piOfUniformFinrank K P N hN).M) =
      t • ((1 : T) ⊗ₜ[S] x) := by
    rw [TensorProduct.smul_tmul']
    simp
  rw [ht]
  rw [map_smul]
  rw [map_smul]
  change t * (piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc_eq f g h (piOfUniformFinrank K P N hN).M)
          ((1 : T) ⊗ₜ[S] x)) c) = _
  rw [piUniformBaseChangeCoord_baseChange_assoc_eq_apply]

section AssocEqSum

attribute [local irreducible] piUniformBaseChangeCoord baseChange_assoc_eq

/-- Coordinate formula for a finite sum of scalar multiples of `1 ⊗ x` after
`baseChange_assoc_eq`. -/
lemma piUniformBaseChangeCoord_baseChange_assoc_eq_sum_smul_one_tmul_apply
    {ι : Type*} [Fintype ι]
    (S T : Type*) [CommRing S] [CommRing T]
    (f : (∀ i, K i) →+* S) (g : S →+* T) {ρ : (∀ i, K i) →+* T}
    (h : g.comp f = ρ)
    (a : ι → T)
    (x : ι → baseChange_along f (piOfUniformFinrank K P N hN).M)
    (c : Fin N) :
    letI : Algebra (∀ i, K i) S := f.toAlgebra
    letI : Algebra S T := g.toAlgebra
    letI : Algebra (∀ i, K i) T := ρ.toAlgebra
    piUniformBaseChangeCoord K P N hN T
        ((baseChange_assoc_eq f g h (piOfUniformFinrank K P N hN).M)
          (∑ k : ι, a k • ((1 : T) ⊗ₜ[S] x k))) c =
      ∑ k : ι, a k * g (piUniformBaseChangeCoord K P N hN S (x k) c) := by
  classical
  letI : Algebra (∀ i, K i) S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra (∀ i, K i) T := ρ.toAlgebra
  let Amap := (baseChange_assoc_eq f g h (piOfUniformFinrank K P N hN).M).toLinearMap
  let L := piUniformBaseChangeCoord K P N hN T
  let base : ι → T ⊗[S] baseChange_along f (piOfUniformFinrank K P N hN).M := fun k =>
    (1 : T) ⊗ₜ[S] x k
  change L (Amap (∑ k : ι, a k • base k)) c =
    ∑ k : ι, a k * g (piUniformBaseChangeCoord K P N hN S (x k) c)
  calc
    L (Amap (∑ k : ι, a k • base k)) c =
        L (∑ k : ι, Amap (a k • base k)) c := by
          exact congrArg (fun q => L q c) (map_sum Amap (fun k : ι => a k • base k) Finset.univ)
    _ = (∑ k : ι, L (Amap (a k • base k))) c := by
          exact congrFun (map_sum L (fun k : ι => Amap (a k • base k)) Finset.univ) c
    _ = ∑ k : ι, L (Amap (a k • base k)) c := by
          rw [Finset.sum_apply]
    _ = ∑ k : ι, a k * g (piUniformBaseChangeCoord K P N hN S (x k) c) := by
          apply Finset.sum_congr rfl
          intro k _
          calc
            L (Amap (a k • base k)) c = L (a k • Amap (base k)) c := by
              exact congrArg (fun q => L q c) (map_smul Amap (a k) (base k))
            _ = (a k • L (Amap (base k))) c := by
              exact congrFun (map_smul L (a k) (Amap (base k))) c
            _ = a k * L (Amap (base k)) c := rfl
            _ = a k * g (piUniformBaseChangeCoord K P N hN S (x k) c) := by
              refine congrArg (fun t => a k * t) ?_
              dsimp [base, Amap, L]
              have hone := piUniformBaseChangeCoord_baseChange_assoc_eq_tmul_apply
                K P N hN S T f g h (1 : T) (x k) c
              simpa using hone

end AssocEqSum

/-- If a finite-free coordinate vector already comes from a base-changed
`piOfUniformFinrank` element, then applying the explicit split retraction and
then taking coordinates recovers the same vector. -/
lemma piUniformBaseChangeCoord_fromFree_of_eq
    (S : Type*) [CommRing S] [Algebra (∀ i, K i) S]
    (v : Fin N → S)
    (y : S ⊗[∀ i, K i] (piOfUniformFinrank K P N hN).M)
    (hy : piUniformBaseChangeCoord K P N hN S y = v) :
    piUniformBaseChangeCoord K P N hN S
      ((LinearMap.baseChange S (piUniformFromFree K P N hN))
        ((TensorProduct.piScalarRight (∀ i, K i) S S (Fin N)).symm v)) = v := by
  classical
  let A := ∀ i, K i
  let into := piUniformIntoFree K P N hN
  let down := piUniformFromFree K P N hN
  let e := TensorProduct.piScalarRight A S S (Fin N)
  subst v
  change e ((LinearMap.baseChange S into)
      ((LinearMap.baseChange S down) (e.symm (e ((LinearMap.baseChange S into) y))))) =
    e ((LinearMap.baseChange S into) y)
  rw [LinearEquiv.symm_apply_apply]
  have hsplit : (LinearMap.baseChange S down).comp (LinearMap.baseChange S into) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, piUniformFromFree_comp_piUniformIntoFree,
      LinearMap.baseChange_id]
  change e ((LinearMap.baseChange S into)
      (((LinearMap.baseChange S down).comp (LinearMap.baseChange S into)) y)) = _
  rw [hsplit]
  rfl

/-- The single-fiber coordinate map after base change is injective. -/
lemma fiberBaseChangeCoord_injective
    (hN : ∀ i, Module.finrank (K i) (P i).M ≤ N)
    (i : I) (S : Type*) [CommRing S] [Algebra (K i) S] :
    Function.Injective (fiberBaseChangeCoord K P N i S) := by
  intro x y hxy
  let into := fiberCoordIntoFree K P N i
  let down := fiberCoordFromFree K P N hN i
  let e := TensorProduct.piScalarRight (K i) S S (Fin N)
  have hinto : (LinearMap.baseChange S into) x = (LinearMap.baseChange S into) y := by
    change e ((LinearMap.baseChange S into) x) = e ((LinearMap.baseChange S into) y) at hxy
    exact e.injective hxy
  have hsplit : (LinearMap.baseChange S down).comp (LinearMap.baseChange S into) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, fiberCoordFromFree_comp_fiberCoordIntoFree,
      LinearMap.baseChange_id]
  have h := congrArg (fun z => (LinearMap.baseChange S down) z) hinto
  change ((LinearMap.baseChange S down).comp (LinearMap.baseChange S into)) x =
    ((LinearMap.baseChange S down).comp (LinearMap.baseChange S into)) y at h
  simpa [hsplit] using h

end FiniteProjectiveModule

end Novikov.Miscellany
