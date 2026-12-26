module

public import Novikov.Descent.AlgClosed.Frobenius
public import Novikov.Descent.AlgClosed.LinearAlgebra
public import Novikov.Descent.Basic -- shake: keep (real face maps)
public import Novikov.Descent.Isocrystal.FaceFrobenius -- shake: keep (second Frobenius)
public import Novikov.Series.Frobenius -- shake: keep (one-variable Frobenius)
public import Mathlib.Data.Matrix.Mul -- shake: keep (matrix actions)
public import Mathlib.LinearAlgebra.Matrix.Block -- shake: keep (upper triangular matrices)

/-!
# Trivializing triangular Frobenius matrices

Given enough fixed solutions after pullback along the second face, the last row forces the
last diagonal scalar to be one and gives a splitting of the extension column. The same shear
on the two faces both passes the spanning hypothesis to the smaller block and assembles the
conjugating change of coordinates.
-/

@[expose] public section

open Matrix

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] {K : Type*} [Field K] {n : ℕ}

local notation "R" => RealNovikovSeries K
local notation "S" => Abstract.CosimplicialRing.R₂ (realC K)
local notation "π" => Abstract.CosimplicialRing.π₂ (realC K)
local notation "σ" => frobeniusRingHom (Λ := Λ) (A := K)
local notation "F" => F2 (Λ := Λ) K

/-- No nonzero linear functional vanishes on all fixed vectors after pullback to `R₂`. -/
def MatrixFixedSpans (T : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ l : (Fin n → S) →ₗ[S] S, (∀ y, y = T.map π *ᵥ (F ∘ y) → l y = 0) → l = 0

lemma MatrixFixedSpans.exists_fixed_ne_zero {T : Matrix (Fin n) (Fin n) R}
    (h : MatrixFixedSpans (Λ := Λ) T) (k : Fin n) :
    ∃ y, y = T.map π *ᵥ (F ∘ y) ∧ y k ≠ 0 := by
  by_contra! hzero
  have hproj := h (LinearMap.proj k) hzero
  have he := LinearMap.congr_fun hproj (fun _ => 1)
  let : Nontrivial S :=
    inferInstanceAs (Nontrivial (NovikovSeries (⊤ : AddSubgroup ℝ) (Fin 2) K))
  exact one_ne_zero (show (1 : S) = 0 from he)

variable {T : Matrix (Fin (n + 1)) (Fin (n + 1)) (RealNovikovSeries K)}

/-- Use one fixed vector with nonzero last coordinate both to determine the diagonal entry
and to solve the extension equation. -/
lemma MatrixFixedSpans.split_last (h : MatrixFixedSpans (Λ := Λ) T) (ht : T.IsUpperTriangular)
    (c : Kˣ) (hd : T (Fin.last n) (Fin.last n) = algebraMap K R (c : K)) :
    T (Fin.last n) (Fin.last n) = 1 ∧
      ∃ Z, Z = upperLeft T *ᵥ (σ ∘ Z) + extensionColumn T := by
  obtain ⟨y, hy, hne⟩ := h.exists_fixed_ne_zero (Fin.last n)
  have hl := congrFun hy (Fin.last n)
  erw [mulVec_last_of_isUpperTriangular _ (ht.map π), Matrix.map_apply, hd, π₂_algebraMap] at hl
  have hc := F2_eigen_constant_scalar_eq_one (Λ := Λ) c _ hne hl
  refine ⟨by rw [hd, hc, Units.val_one, map_one], ?_⟩
  rw [hc, Units.val_one, map_one, one_mul] at hl
  refine exists_extension_solution (Λ := Λ) (upperLeft T) (extensionColumn T) _ (Fin.init y)
    hne hl.symm ?_
  have hx := congrArg Fin.init hy
  rw [init_mulVec, ← hl] at hx
  exact hx

/-- After the shear, projection onto the first `n` coordinates carries fixed vectors to
fixed vectors and is surjective. -/
lemma MatrixFixedSpans.upperLeft_of_split (h : MatrixFixedSpans (Λ := Λ) T)
    (ht : T.IsUpperTriangular)
    (hd : T (Fin.last n) (Fin.last n) = 1) (Z : Fin n → R)
    (hZ : Z = upperLeft T *ᵥ (σ ∘ Z) + extensionColumn T) :
    MatrixFixedSpans (Λ := Λ) (upperLeft T) := by
  have hπ : π ∘ Z = upperLeft (T.map π) *ᵥ (F ∘ (π ∘ Z)) + extensionColumn (T.map π) := by
    funext i
    have hi := congrArg π (congrFun hZ i)
    erw [Pi.add_apply, map_add, RingHom.map_mulVec] at hi
    have he : F ∘ (π ∘ Z) = π ∘ (σ ∘ Z) := funext fun j => F2_π₂_apply (Λ := Λ) (Z j)
    rw [he]
    exact hi
  have hlast : T.map π (Fin.last n) (Fin.last n) = 1 := by
    erw [Matrix.map_apply, hd, map_one]
  let p := (LinearMap.snd S S (Fin n → S)).comp (blockCoordinates (π ∘ Z)).toLinearMap
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, hy⟩ := (blockCoordinates (π ∘ Z)).surjective (0, x)
    exact ⟨y, congrArg Prod.snd hy⟩
  intro l hl
  apply (LinearMap.cancel_right hp).mp
  rw [LinearMap.zero_comp]
  apply h
  intro y hy
  apply hl (p y)
  exact congrArg Prod.snd ((congrArg (blockCoordinates (π ∘ Z)) hy).trans
    (blockCoordinates_mulVec _ F (ht.map π) hlast _ hπ y))

/-- A triangular Frobenius with constant diagonal and spanning fixed solutions on the second
face is conjugate to the coordinatewise Frobenius. -/
theorem triangular_matrix_conjugates_to_identity (T : Matrix (Fin n) (Fin n) R) (c : Fin n → Kˣ)
    (h : MatrixFixedSpans (Λ := Λ) T) (ht : T.IsUpperTriangular)
    (hd : ∀ i, T i i = algebraMap K R (c i : K)) :
    ∃ B : (Fin n → R) ≃ₗ[R] (Fin n → R), ∀ v, B (T *ᵥ (σ ∘ v)) = σ ∘ B v := by
  induction n with
  | zero => exact ⟨LinearEquiv.refl _ _, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨hl, Z, hZ⟩ := h.split_last ht _ (hd (Fin.last n))
    have ht' : (upperLeft T).IsUpperTriangular := fun _ _ hij =>
      ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨B, hB⟩ := ih (upperLeft T) (c ∘ Fin.castSucc) (h.upperLeft_of_split ht hl Z hZ)
      ht' (fun i => hd i.castSucc)
    let e := (blockCoordinates Z).trans ((LinearEquiv.refl R R).prodCongr B)
    refine ⟨e.trans (lastInitEquiv R n).symm, fun v => (lastInitEquiv R n).injective ?_⟩
    have hσ : ∀ w, lastInitEquiv R n (σ ∘ w) =
        (σ (lastInitEquiv R n w).1, σ ∘ (lastInitEquiv R n w).2) := fun _ => rfl
    simp only [LinearEquiv.trans_apply, hσ, LinearEquiv.apply_symm_apply, e,
      blockCoordinates_mulVec T σ ht hl Z hZ, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, hB]

end Novikov.Descent
