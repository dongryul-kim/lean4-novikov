import Novikov.Descent.AlgClosed.LinearAlgebra
import Novikov.Descent.Constant
import Novikov.Descent.FullFaithful
import Novikov.Isocrystal.Field.Triangular

/-!
# Constant descent is an equivalence over algebraically closed fields

This file formalizes Proposition `Prop:NovDescentForGeomPts`: if `K` is an
algebraically closed field, then the constant-descent functor
`vectToNovikovDescent (⊤ : AddSubgroup ℝ) K` from finite projective `K`-modules
to real Novikov descent data over `K` is an equivalence.

The constant-functor compatibility used here (the natural isomorphism
`vectToNovikovDescent ⊤ K ⋙ descentToIsocrystal K ≅ vectToNovIsoc K`) is
provided by `Novikov.Descent.Constant`; do not reprove it here.
-/

open CategoryTheory TensorProduct Novikov.Miscellany Novikov.Descent.Abstract Matrix
open scoped BigOperators

namespace Novikov.Descent

universe u

variable {Λ : ℝ} [Fact (Λ > 1)]
variable {K : Type u} [Field K]

open NovikovIsocrystal

attribute [local instance] instAlgebraR₂RealC

/-- Last-row coordinate extraction for an upper-triangular matrix.  If `T` is
upper triangular, the last coordinate of `(T.map π₂) *ᵥ y` only sees the last
 diagonal entry. -/
lemma upper_triangular_last_coordinate {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) (realC K).R₁)
    (htri : ∀ i j, j < i → T i j = 0)
    (y : Fin (n + 1) → (realC K).R₂) :
    ((T.map (realC K).π₂) *ᵥ y) (Fin.last n) =
      (realC K).π₂ (T (Fin.last n) (Fin.last n)) * y (Fin.last n) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hj
    have hjlt : j < Fin.last n := Fin.lt_last_iff_ne_last.mpr hj
    rw [Matrix.map_apply, htri (Fin.last n) j hjlt]
    have h0 : (realC K).π₂ (0 : (realC K).R₁) = 0 := map_zero (realC K).π₂
    rw [h0, zero_mul]
  · intro hlast
    exact (hlast (Finset.mem_univ _)).elim

/-- Compatibility of the two-variable Frobenius `F₂` with the second face
`π₂ : R₁ → R₂`. -/
lemma F2_π₂_apply_eq (r : (realC K).R₁) :
    F2 (Λ := Λ) K ((realC K).π₂ r) =
      (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) r) :=
  congrFun (congrArg DFunLike.coe (F2_comp_π₂_eq (Λ := Λ) K)) r

/-- The second face sends a constant one-variable Novikov series to the same
constant two-variable Novikov series. -/
lemma π₂_algebraMap (a : K) :
    (realC K).π₂ (algebraMap K (RealNovikovSeries K) a) =
      algebraMap K (realC K).R₂ a := by
  change substituteRingHom (Γ := (⊤ : AddSubgroup ℝ)) (A := K) (fun _ : Unit => (1 : Fin 2))
      (Novikov.algebraMapNovikov a : RealNovikovSeries K) =
    (Novikov.algebraMapNovikov a : (realC K).R₂)
  change substitute (Γ := (⊤ : AddSubgroup ℝ)) (fun _ : Unit => (1 : Fin 2))
      (Novikov.algebraMapNovikov a : RealNovikovSeries K) =
    (Novikov.algebraMapNovikov a : (realC K).R₂)
  rw [substitute_algebraMap]

noncomputable local instance : Algebra (realC K).R₁ (realC K).R₂ := (realC K).π₂.toAlgebra

/-- Coordinate equivalence for the `π₂`-base change of a finite free
`R₁`-module. -/
noncomputable def pi2CoordLinearEquiv (n : ℕ) :
    π₂s (realC K) (Fin n → (realC K).R₁) ≃ₗ[(realC K).R₂]
      (Fin n → (realC K).R₂) := by
  letI : Algebra (realC K).R₁ (realC K).R₂ := (realC K).π₂.toAlgebra
  exact TensorProduct.piScalarRight (realC K).R₁ ((realC K).R₂) ((realC K).R₂) (Fin n)

/-- On pure tensors, `pi2CoordLinearEquiv` is the standard coordinate map. -/
lemma pi2CoordLinearEquiv_tmul (n : ℕ) (s : (realC K).R₂)
    (v : Fin n → (realC K).R₁) :
    pi2CoordLinearEquiv (K := K) n (s ⊗ₜ[(realC K).R₁] v) = fun i => v i • s := by
  ext i
  simp [pi2CoordLinearEquiv, TensorProduct.piScalarRightHom_tmul]

/-- Coordinate equivalence on `π₂^* M` induced by triangular coordinates on `M`. -/
noncomputable def pi2TriangularLinearEquiv {n : ℕ}
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) K)
    (e : M.M ≃ₗ[(realC K).R₁] (Fin n → (realC K).R₁)) :
    π₂s (realC K) M.M ≃ₗ[(realC K).R₂] (Fin n → (realC K).R₂) :=
  (LinearEquiv.baseChange (realC K).R₁ (realC K).R₂ M.M (Fin n → (realC K).R₁) e).trans
    (pi2CoordLinearEquiv (K := K) n)

/-- Coordinates on `π₂^* M` induced by triangular coordinates on `M`. -/
noncomputable def pi2TriangularCoords {n : ℕ} (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) K)
    (e : M.M ≃ₗ[(realC K).R₁] (Fin n → (realC K).R₁)) :
    π₂s (realC K) M.M →ₗ[(realC K).R₂] (Fin n → (realC K).R₂) :=
  (pi2TriangularLinearEquiv (K := K) M e).toLinearMap

/-- Pure-tensor form of the coordinate equation for `FM2` under triangular
coordinates. -/
lemma pi2TriangularCoords_FM2_tmul {n : ℕ} (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) K)
    (e : M.M ≃ₗ[(realC K).R₁] (Fin n → (realC K).R₁))
    (T : Matrix (Fin n) (Fin n) (realC K).R₁)
    (hF : ∀ m, e (descentFrobeniusToFun (Λ := Λ) K M m) =
      T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (e m j)))
    (s : (realC K).R₂) (m : M.M) :
    pi2TriangularCoords M e (FM2 (Λ := Λ) K M (s ⊗ₜ[(realC K).R₁] m)) =
      (T.map (realC K).π₂) *ᵥ
        (fun j => F2 (Λ := Λ) K (pi2TriangularCoords M e (s ⊗ₜ[(realC K).R₁] m) j)) := by
  rw [FM2_tmulπ₂]
  change pi2CoordLinearEquiv (K := K) n
      (baseChangeMap (realC K).π₂ e.toLinearMap
        ((F2 (Λ := Λ) K s) ⊗ₜ[(realC K).R₁] descentFrobeniusToFun (Λ := Λ) K M m)) = _
  rw [baseChangeMap_tmul]
  rw [pi2CoordLinearEquiv_tmul]
  have hcoord : ∀ j,
      pi2TriangularCoords M e (s ⊗ₜ[(realC K).R₁] m) j =
        (realC K).π₂ (e m j) * s := by
    intro j
    change (pi2CoordLinearEquiv (K := K) n
      (baseChangeMap (realC K).π₂ e.toLinearMap (s ⊗ₜ[(realC K).R₁] m))) j =
        (realC K).π₂ (e m j) * s
    rw [baseChangeMap_tmul]
    rw [pi2CoordLinearEquiv_tmul]
    change e m j • s = (realC K).π₂ (e m j) * s
    rw [Algebra.smul_def]
    rfl
  ext i
  change e (descentFrobeniusToFun (Λ := Λ) K M m) i • F2 (Λ := Λ) K s =
    ((T.map (realC K).π₂) *ᵥ fun j =>
      F2 (Λ := Λ) K (pi2TriangularCoords M e (s ⊗ₜ[(realC K).R₁] m) j)) i
  rw [congrFun (hF m) i]
  rw [show (fun j => F2 (Λ := Λ) K
        (pi2TriangularCoords M e (s ⊗ₜ[(realC K).R₁] m) j)) =
      (fun j => F2 (Λ := Λ) K ((realC K).π₂ (e m j) * s)) by
    funext j
    rw [hcoord j]]
  change (realC K).π₂ ((T *ᵥ fun j => frobeniusRingHom (Λ := Λ) (A := K) (e m j)) i) *
      F2 (Λ := Λ) K s =
    ((T.map (realC K).π₂) *ᵥ fun j =>
      F2 (Λ := Λ) K ((realC K).π₂ (e m j) * s)) i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [Matrix.map_apply]
  rw [map_sum]
  simp only [map_mul, F2_π₂_apply_eq]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Coordinate equation for `FM2` under triangular coordinates. -/
lemma pi2TriangularCoords_FM2 {n : ℕ} (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) K)
    (e : M.M ≃ₗ[(realC K).R₁] (Fin n → (realC K).R₁))
    (T : Matrix (Fin n) (Fin n) (realC K).R₁)
    (hF : ∀ m, e (descentFrobeniusToFun (Λ := Λ) K M m) =
      T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (e m j)))
    (x : π₂s (realC K) M.M) :
    pi2TriangularCoords M e (FM2 (Λ := Λ) K M x) =
      (T.map (realC K).π₂) *ᵥ
        (fun j => F2 (Λ := Λ) K (pi2TriangularCoords M e x j)) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      ext i
      simp [pi2TriangularCoords, Matrix.mulVec, dotProduct]
  | tmul s m =>
      exact pi2TriangularCoords_FM2_tmul (Λ := Λ) M e T hF s m
  | add x y hx hy =>
      ext i
      rw [map_add, map_add]
      rw [hx, hy]
      simp only [Pi.add_apply, map_add]
      rw [Matrix.mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, dotProduct]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Applying triangular coordinates to the recovered top-row fixed element gives
 the matrix fixed-point equation over `R₂`. -/
lemma recoverTop_coordinate_fixed_equation {n : ℕ}
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) K)
    (e : M.M ≃ₗ[(realC K).R₁] (Fin n → (realC K).R₁))
    (T : Matrix (Fin n) (Fin n) (realC K).R₁)
    (hF : ∀ m, e (descentFrobeniusToFun (Λ := Λ) K M m) =
      T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (e m j)))
    (m : M.M) :
    let y := pi2TriangularCoords (K := K) M e (recoverTopMap K M m)
    y = (T.map (realC K).π₂) *ᵥ (fun j => F2 (Λ := Λ) K (y j)) := by
  intro y
  have hfix := recoverTopMap_mem_equalizer (Λ := Λ) K M m
  have hcoord := congrArg (pi2TriangularCoords (K := K) M e) hfix
  rw [pi2TriangularCoords_FM2 (Λ := Λ) M e T hF] at hcoord
  exact hcoord.symm

/-- A matrix Frobenius has enough fixed vectors if every linear functional
vanishing on all fixed solutions is zero.  This is the coordinate form of the
fact that the recovered top-row fixed elements span after `π₁`-base change. -/
def matrixFixedSpans {n : ℕ} (T : Matrix (Fin n) (Fin n) (realC K).R₁) : Prop :=
  ∀ l : (Fin n → (realC K).R₂) →ₗ[(realC K).R₂] (realC K).R₂,
    (∀ y : Fin n → (realC K).R₂,
      y = (T.map (realC K).π₂) *ᵥ (fun j => F2 (Λ := Λ) K (y j)) → l y = 0) →
    l = 0

/-- The fixed solutions coming from a Novikov descent datum span in triangular
coordinates. -/
lemma matrixFixedSpans_of_descent {n : ℕ}
    (M : NovikovDescentDatum (⊤ : AddSubgroup ℝ) K)
    (e : M.M ≃ₗ[(realC K).R₁] (Fin n → (realC K).R₁))
    (T : Matrix (Fin n) (Fin n) (realC K).R₁)
    (hF : ∀ m, e (descentFrobeniusToFun (Λ := Λ) K M m) =
      T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (e m j))) :
    matrixFixedSpans (Λ := Λ) (K := K) T := by
  intro l hl
  letI : Algebra (realC K).R₁ (realC K).R₂ := (realC K).π₁.toAlgebra
  let L : π₁s (realC K) M.M ≃ₗ[(realC K).R₂] (Fin n → (realC K).R₂) :=
    M.φ.trans (pi2TriangularLinearEquiv (K := K) M e)
  have hcomp : l.comp L.toLinearMap =
      (0 : π₁s (realC K) M.M →ₗ[(realC K).R₂] (realC K).R₂) := by
    apply baseChange_linearMap_ext
    intro m
    change l (L ((1 : (realC K).R₂) ⊗ₜ[(realC K).R₁] m)) = 0
    change l (pi2TriangularCoords (K := K) M e (recoverTopMap K M m)) = 0
    exact hl _ (recoverTop_coordinate_fixed_equation (Λ := Λ) M e T hF m)
  apply LinearMap.ext
  intro y
  have hy := LinearMap.congr_fun hcomp (L.symm y)
  simpa using hy

/-- If fixed solutions span, then in each coordinate there is some fixed solution
with nonzero value in that coordinate. -/
lemma matrixFixedSpans_exists_fixed_coord_ne_zero {n : ℕ}
    (T : Matrix (Fin n) (Fin n) (realC K).R₁)
    (hspan : matrixFixedSpans (Λ := Λ) (K := K) T) (k : Fin n) :
    ∃ y : Fin n → (realC K).R₂,
      y = (T.map (realC K).π₂) *ᵥ (fun j => F2 (Λ := Λ) K (y j)) ∧ y k ≠ 0 := by
  by_contra hno
  push Not at hno
  have hproj : (LinearMap.proj k : (Fin n → (realC K).R₂) →ₗ[(realC K).R₂]
      (realC K).R₂) = 0 := by
    apply hspan
    intro y hy
    exact hno y hy
  have hval := LinearMap.congr_fun hproj (Pi.single k (1 : (realC K).R₂))
  have h1 : (1 : (realC K).R₂) = 0 := by simpa using hval
  have hv := congrFun (congrArg Subtype.val h1) (0 : Fin 2 → ↥(⊤ : AddSubgroup ℝ))
  change (Novikov.novikovOne : (realC K).R₂).val (0 : Fin 2 → ↥(⊤ : AddSubgroup ℝ)) =
      (0 : K) at hv
  simp [Novikov.novikovOne, Novikov.novikovMonomial] at hv

/-- For an upper-triangular matrix with constant diagonal and spanning fixed
solutions, the last diagonal scalar is `1`. -/
lemma matrixFixedSpans_last_scalar_eq_one {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) (realC K).R₁)
    (c : Fin (n + 1) → Kˣ)
    (hspan : matrixFixedSpans (Λ := Λ) (K := K) T)
    (htri : ∀ i j, j < i → T i j = 0)
    (hdiag : ∀ i, T i i = algebraMap K (RealNovikovSeries K) ((c i : K))) :
    c (Fin.last n) = 1 := by
  obtain ⟨y, hfix, hyne⟩ :=
    matrixFixedSpans_exists_fixed_coord_ne_zero (Λ := Λ) (K := K) T hspan (Fin.last n)
  have hlast := congrFun hfix (Fin.last n)
  rw [upper_triangular_last_coordinate T htri] at hlast
  have hdiaglast := hdiag (Fin.last n)
  have hπdiag := π₂_algebraMap (K := K) (c (Fin.last n) : K)
  have heigen : y (Fin.last n) =
      (algebraMap K (realC K).R₂ (c (Fin.last n) : K)) *
        F2 (Λ := Λ) K (y (Fin.last n)) := by
    simpa [hdiaglast, hπdiag] using hlast
  exact F2_eigen_constant_scalar_eq_one (Λ := Λ) (c (Fin.last n)) (y (Fin.last n)) hyne heigen

/-- If a block matrix has upper-left block `A` and extension column `C`, then a
fixed vector satisfies the corresponding block row equations. -/
lemma block_row_fixed_equation_general {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) (realC K).R₁)
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C : Fin n → RealNovikovSeries K)
    (hblock : ∀ i j : Fin n, T i.castSucc j.castSucc = A i j)
    (hcol : ∀ i : Fin n, T i.castSucc (Fin.last n) = C i)
    (y : Fin (n + 1) → (realC K).R₂)
    (hfixed : y = (T.map (realC K).π₂) *ᵥ (fun j => F2 (Λ := Λ) K (y j)))
    (i : Fin n) :
    y i.castSucc = (∑ x : Fin n,
      (realC K).π₂ (A i x) * F2 (Λ := Λ) K (y x.castSucc)) +
      (realC K).π₂ (C i) * F2 (Λ := Λ) K (y (Fin.last n)) := by
  calc
    y i.castSucc = ((T.map (realC K).π₂) *ᵥ (fun j => F2 (Λ := Λ) K (y j))) i.castSucc :=
      congrFun hfixed i.castSucc
    _ = ∑ j, (T.map (realC K).π₂) i.castSucc j * F2 (Λ := Λ) K (y j) := by
      rw [Matrix.mulVec, dotProduct]
    _ = (∑ x : Fin n,
        (T.map (realC K).π₂) i.castSucc x.castSucc * F2 (Λ := Λ) K (y x.castSucc)) +
        (T.map (realC K).π₂) i.castSucc (Fin.last n) * F2 (Λ := Λ) K (y (Fin.last n)) := by
      rw [Fin.sum_univ_castSucc]
    _ = (∑ x : Fin n,
        (realC K).π₂ (A i x) * F2 (Λ := Λ) K (y x.castSucc)) +
        (realC K).π₂ (C i) * F2 (Λ := Λ) K (y (Fin.last n)) := by
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro x hx
        simp [Matrix.map_apply, hblock]
      · simp [Matrix.map_apply, hcol]

/-- After shearing by a solution of `Z = A F(Z) + C`, the top coordinates of a
fixed vector for a block matrix with upper-left block `A` and extension column
`C` are fixed for the upper-left block. -/
lemma top_unshear_fixed {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) (realC K).R₁)
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C Z : Fin n → RealNovikovSeries K)
    (hblock : ∀ i j : Fin n, T i.castSucc j.castSucc = A i j)
    (hcol : ∀ i : Fin n, T i.castSucc (Fin.last n) = C i)
    (hlastrow : ∀ j : Fin n, T (Fin.last n) j.castSucc = 0)
    (hlastdiag : T (Fin.last n) (Fin.last n) = 1)
    (hZ : ∀ i, Z i = (∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j)) + C i)
    (y : Fin (n + 1) → (realC K).R₂)
    (hy : y = (T.map (realC K).π₂) *ᵥ (fun j => F2 (Λ := Λ) K (y j))) :
    let u : Fin n → (realC K).R₂ := fun i => y i.castSucc - (realC K).π₂ (Z i) * y (Fin.last n)
    u = (A.map (realC K).π₂) *ᵥ (fun j => F2 (Λ := Λ) K (u j)) := by
  intro u
  have htop : ∀ i : Fin n, y i.castSucc =
      (∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (y j.castSucc)) +
        (realC K).π₂ (C i) * F2 (Λ := Λ) K (y (Fin.last n)) := by
    intro i
    exact block_row_fixed_equation_general (Λ := Λ) T A C hblock hcol y hy i
  have hlast : y (Fin.last n) = F2 (Λ := Λ) K (y (Fin.last n)) := by
    have h := congrFun hy (Fin.last n)
    rw [Matrix.mulVec, dotProduct] at h
    rw [Fin.sum_univ_castSucc] at h
    have hsum0 : (∑ x : Fin n,
        (T.map (realC K).π₂) (Fin.last n) x.castSucc * F2 (Λ := Λ) K (y x.castSucc)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp [Matrix.map_apply, hlastrow]
    rw [hsum0] at h
    rw [Matrix.map_apply, hlastdiag] at h
    simpa using h
  ext i
  dsimp [u]
  rw [Matrix.mulVec, dotProduct]
  rw [htop i]
  have hFsub (j : Fin n) : F2 (Λ := Λ) K (y j.castSucc - (realC K).π₂ (Z j) * y (Fin.last n)) =
      F2 (Λ := Λ) K (y j.castSucc) -
        (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) (Z j)) *
          F2 (Λ := Λ) K (y (Fin.last n)) := by
    rw [map_sub, map_mul, F2_π₂_apply_eq]
  change _ = ∑ j, (realC K).π₂ (A i j) *
    F2 (Λ := Λ) K (y j.castSucc - (realC K).π₂ (Z j) * y (Fin.last n))
  simp_rw [hFsub]
  have hZπ : (realC K).π₂ (Z i) =
      (∑ j, (realC K).π₂ (A i j) *
        (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) (Z j))) + (realC K).π₂ (C i) := by
    calc
      (realC K).π₂ (Z i) =
          (realC K).π₂ ((∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j)) + C i) := by
            rw [hZ i]
      _ = (realC K).π₂ (∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j)) +
            (realC K).π₂ (C i) :=
        map_add (realC K).π₂ _ _
      _ = (∑ j, (realC K).π₂ (A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j))) +
            (realC K).π₂ (C i) := by
        rw [map_sum]
      _ = (∑ j, (realC K).π₂ (A i j) *
            (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) (Z j))) +
            (realC K).π₂ (C i) := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact map_mul (realC K).π₂ _ _
  rw [hZπ]
  rw [show ((∑ j, (realC K).π₂ (A i j) *
        (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) (Z j))) +
        (realC K).π₂ (C i)) * y (Fin.last n) =
      ((∑ j, (realC K).π₂ (A i j) *
        (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) (Z j))) +
        (realC K).π₂ (C i)) * F2 (Λ := Λ) K (y (Fin.last n)) by
        exact congrArg (fun t => ((∑ j, (realC K).π₂ (A i j) *
          (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) (Z j))) +
          (realC K).π₂ (C i)) * t) hlast]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  ring_nf

/-- If fixed solutions span for a block matrix and the extension column is killed
by a shear, then fixed solutions span for the upper-left block. -/
lemma matrixFixedSpans_upper_left_of_extension {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) (realC K).R₁)
    (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C Z : Fin n → RealNovikovSeries K)
    (hspan : matrixFixedSpans (Λ := Λ) (K := K) T)
    (hblock : ∀ i j : Fin n, T i.castSucc j.castSucc = A i j)
    (hcol : ∀ i : Fin n, T i.castSucc (Fin.last n) = C i)
    (hlastrow : ∀ j : Fin n, T (Fin.last n) j.castSucc = 0)
    (hlastdiag : T (Fin.last n) (Fin.last n) = 1)
    (hZ : ∀ i, Z i = (∑ j, A i j * frobeniusRingHom (Λ := Λ) (A := K) (Z j)) + C i) :
    matrixFixedSpans (Λ := Λ) (K := K) A := by
  intro l hl
  let topUnshear : (Fin (n + 1) → (realC K).R₂) →ₗ[(realC K).R₂] (Fin n → (realC K).R₂) :=
    { toFun := fun y i => y i.castSucc - (realC K).π₂ (Z i) * y (Fin.last n)
      map_add' := by
        intro x y
        ext i
        simp
        ring
      map_smul' := by
        intro a y
        ext i
        simp
        ring }
  let lfull : (Fin (n + 1) → (realC K).R₂) →ₗ[(realC K).R₂] (realC K).R₂ := l.comp topUnshear
  have hlfull : lfull = 0 := by
    apply hspan
    intro y hy
    exact hl (topUnshear y)
      (top_unshear_fixed (Λ := Λ) T A C Z hblock hcol hlastrow hlastdiag hZ y hy)
  apply LinearMap.ext
  intro v
  let y : Fin (n + 1) → (realC K).R₂ := Fin.snoc v (0 : (realC K).R₂)
  have hv := LinearMap.congr_fun hlfull y
  change l (topUnshear y) = 0 at hv
  have htop : topUnshear y = v := by
    ext i
    simp [topUnshear, y]
  simpa [htop] using hv

/-- A triangular Frobenius matrix whose fixed solutions span is conjugate to the
identity Frobenius.  This is the coordinate induction behind the algebraically
closed descent argument. -/
lemma triangular_matrix_conjugates_to_identity :
    ∀ {n : ℕ} (T : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
      (c : Fin n → Kˣ),
      matrixFixedSpans (Λ := Λ) (K := K) T →
      (∀ i j, j < i → T i j = 0) →
      (∀ i, T i i = algebraMap K (RealNovikovSeries K) ((c i : K))) →
      ∃ B : (Fin n → RealNovikovSeries K) ≃ₗ[RealNovikovSeries K]
          (Fin n → RealNovikovSeries K),
        ∀ v, B (T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (v j))) =
          fun i => frobeniusRingHom (Λ := Λ) (A := K) (B v i) := by
  intro n
  induction n with
  | zero =>
      intro T c hspan htri hdiag
      refine ⟨LinearEquiv.refl (RealNovikovSeries K) (Fin 0 → RealNovikovSeries K), ?_⟩
      intro v
      ext i
      exact Fin.elim0 i
  | succ n ih =>
      intro T c hspan htri hdiag
      let A : Matrix (Fin n) (Fin n) (RealNovikovSeries K) := fun i j => T i.castSucc j.castSucc
      let C : Fin n → RealNovikovSeries K := fun i => T i.castSucc (Fin.last n)
      let cA : Fin n → Kˣ := fun i => c i.castSucc
      have hblock : ∀ i j : Fin n, T i.castSucc j.castSucc = A i j := by intro i j; rfl
      have hcol : ∀ i : Fin n, T i.castSucc (Fin.last n) = C i := by intro i; rfl
      have hlastrow : ∀ j : Fin n, T (Fin.last n) j.castSucc = 0 := by
        intro j
        apply htri
        exact Fin.lt_last_iff_ne_last.mpr (by simp)
      have hc : c (Fin.last n) = 1 :=
        matrixFixedSpans_last_scalar_eq_one (Λ := Λ) T c hspan htri hdiag
      have hlastdiag : T (Fin.last n) (Fin.last n) = 1 := by
        rw [hdiag (Fin.last n), hc]
        simp
      have hAtri : ∀ i j : Fin n, j < i → A i j = 0 := by
        intro i j hij
        exact htri i.castSucc j.castSucc (by simpa using hij)
      have hAdiag : ∀ i : Fin n, A i i = algebraMap K (RealNovikovSeries K) ((cA i : K)) := by
        intro i
        exact hdiag i.castSucc
      obtain ⟨y, hyfix, hyne⟩ :=
        matrixFixedSpans_exists_fixed_coord_ne_zero (Λ := Λ) (K := K) T hspan (Fin.last n)
      have hylast_fix : F2 (Λ := Λ) K (y (Fin.last n)) = y (Fin.last n) := by
        have hlast := congrFun hyfix (Fin.last n)
        rw [upper_triangular_last_coordinate T htri] at hlast
        rw [hdiag (Fin.last n), hc] at hlast
        rw [π₂_algebraMap] at hlast
        simp at hlast
        exact hlast.symm
      have hxj : ∀ i : Fin n, y i.castSucc =
          (∑ j, (realC K).π₂ (A i j) * F2 (Λ := Λ) K (y j.castSucc)) +
            (realC K).π₂ (C i) * F2 (Λ := Λ) K (y (Fin.last n)) := by
        intro i
        exact block_row_fixed_equation_general (Λ := Λ) T A C hblock hcol y hyfix i
      obtain ⟨Z, hZ⟩ := generalized_extension_extract (Λ := Λ) A C (y (Fin.last n))
        (fun i => y i.castSucc) hyne hylast_fix hxj
      have hAspan : matrixFixedSpans (Λ := Λ) (K := K) A :=
        matrixFixedSpans_upper_left_of_extension (Λ := Λ) T A C Z hspan hblock hcol
          hlastrow hlastdiag hZ
      obtain ⟨Btop, hBtop⟩ := ih A cA hAspan hAtri hAdiag
      let prodB : ((Fin n → RealNovikovSeries K) × RealNovikovSeries K) ≃ₗ[RealNovikovSeries K]
          ((Fin n → RealNovikovSeries K) × RealNovikovSeries K) :=
        Btop.prodCongr (LinearEquiv.refl (RealNovikovSeries K) (RealNovikovSeries K))
      let B : (Fin (n + 1) → RealNovikovSeries K) ≃ₗ[RealNovikovSeries K]
          (Fin (n + 1) → RealNovikovSeries K) :=
        (finSnocLinearEquiv (K := K) n).symm.trans
          ((blockShear Z).symm.trans (prodB.trans (finSnocLinearEquiv (K := K) n)))
      refine ⟨B, ?_⟩
      intro v
      dsimp [B]
      rw [finSnocLinearEquiv_blockFrobeniusGeneral (Λ := Λ) T A C hblock hcol hlastrow
        hlastdiag v]
      let p : (Fin n → RealNovikovSeries K) × RealNovikovSeries K :=
        (blockShear Z).symm ((finSnocLinearEquiv (K := K) n).symm v)
      have hp : (finSnocLinearEquiv (K := K) n).symm v = blockShear Z p := by
        dsimp [p]
        rw [LinearEquiv.apply_symm_apply]
      rw [hp, blockShear_conjugates_general (Λ := Λ) A C Z hZ p]
      simp only [prodB, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
        LinearEquiv.symm_apply_apply]
      rw [hBtop p.1]
      exact finSnocLinearEquiv_frobenius (Λ := Λ) (K := K)
        ((Btop p.1, p.2) : (Fin n → RealNovikovSeries K) × RealNovikovSeries K)

/-- Over an algebraically closed field, the isocrystal attached to any real
Novikov descent datum is constant. -/
theorem descentToIsocrystal_obj_is_const_of_algClosed [IsAlgClosed K]
    (M : NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) K) :
    ∃ P : FiniteProjectiveModule.{u,u} K,
      Nonempty ((descentToIsocrystal.{u,u} (Λ := Λ) K).obj M ≅
        (NovikovIsocrystal.vectToNovIsoc.{u,u} (Λ := Λ) (A := K)).obj P) := by
  let I := (descentToIsocrystal.{u,u} (Λ := Λ) K).obj M
  obtain ⟨n, e, c, T, htri, hdiag, hF⟩ := nov_isoc_geom_pt_triangular (Λ := Λ) I
  have hF' : ∀ m, e (descentFrobeniusToFun (Λ := Λ) K M m) =
      T *ᵥ (fun j => frobeniusRingHom (Λ := Λ) (A := K) (e m j)) := by
    intro m
    exact hF m
  have hspan : matrixFixedSpans (Λ := Λ) (K := K) T :=
    matrixFixedSpans_of_descent (Λ := Λ) M e T hF'
  obtain ⟨B, hB⟩ := triangular_matrix_conjugates_to_identity (Λ := Λ) T c hspan htri hdiag
  refine ⟨{ M := Fin n → K }, ⟨?_⟩⟩
  exact coordinateIsoToConst (Λ := Λ) I e T B hB hF

/-- Over an algebraically closed field, constant real Novikov descent data are an
equivalence.  Essential surjectivity lifts the isocrystal-constancy theorem
`descentToIsocrystal_obj_is_const_of_algClosed` through the fully faithful
functor `descentToIsocrystal`. -/
theorem vectToNovikovDescent_isEquivalence_algClosed
    (K : Type u) [Field K] [IsAlgClosed K] :
    (vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) K).IsEquivalence := by
  letI : Fact ((2 : ℝ) > 1) := ⟨by norm_num⟩
  let F := vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) K
  have hFF : F.FullyFaithful := vectToNovikovDescent_fullyFaithful (⊤ : AddSubgroup ℝ) K
  letI : F.Faithful := hFF.faithful
  letI : F.Full := hFF.full
  letI : F.EssSurj := by
    constructor
    intro M
    obtain ⟨P, ⟨e⟩⟩ := descentToIsocrystal_obj_is_const_of_algClosed (Λ := (2 : ℝ)) (K := K) M
    refine ⟨P, ⟨?_⟩⟩
    let α := descentToIsocrystal_comp_vectToNovikovDescent_iso.{u,u} (Λ := (2 : ℝ)) (A := K)
    exact (descentToIsocrystal_fullyFaithful.{u,u} (Λ := (2 : ℝ)) (A := K)).preimageIso
      ((α.app P).trans e.symm)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The corresponding bundled categorical equivalence. -/
noncomputable def vectToNovikovDescent_equivalence_algClosed
    (K : Type u) [Field K] [IsAlgClosed K] :
    FiniteProjectiveModule.{u, u} K ≌ NovikovDescentDatum.{0, u, u} (⊤ : AddSubgroup ℝ) K := by
  let F := vectToNovikovDescent.{0, u, u} (⊤ : AddSubgroup ℝ) K
  haveI : F.IsEquivalence := vectToNovikovDescent_isEquivalence_algClosed K
  exact F.asEquivalence

end Novikov.Descent
