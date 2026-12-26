module

public import Novikov.Descent.Basic -- shake: keep (real face maps)
public import Novikov.Descent.Isocrystal.FaceFrobenius -- shake: keep (second Frobenius)
public import Novikov.Descent.Recovery.RingEqualizer
public import Novikov.Series.Field
public import Novikov.Series.Frobenius -- shake: keep (one-variable Frobenius)
public import Novikov.Series.Frobenius.Coordinate -- shake: keep (coordinate scaling)
public import Novikov.Series.Restrict -- shake: keep (second-axis restriction)
import Novikov.Series.Basic -- shake: keep (coefficient extensionality)
import Novikov.Series.Ring -- shake: keep (constant series)
import Novikov.Series.Substitute -- shake: keep (substitute_algebraMap)
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Rigidity and extraction for the two-variable Frobenius

In a triangular descent matrix the last coordinate is an eigenvector for `F2`. Its eigenvalue
must be one. Dividing by this coordinate and extracting first degree zero then solves the
one-variable extension equation.
-/

@[expose] public section

open Matrix

namespace Novikov.Descent

variable {Λ : ℝ} [Fact (Λ > 1)] {K : Type*} [Field K]

/-- Constants in the two-variable ring. -/
noncomputable local instance instAlgebraR₂RealC : Algebra K (realC K).R₂ := novikovAlgebra

lemma F2_π₂_apply (r : (realC K).R₁) :
    F2 (Λ := Λ) K ((realC K).π₂ r) =
      (realC K).π₂ (frobeniusRingHom (Λ := Λ) (A := K) r) :=
  (F2Equiv_intertwines_π₂ (Λ := Λ) K).apply r

lemma π₂_algebraMap (a : K) :
    (realC K).π₂ (algebraMap K (RealNovikovSeries K) a) =
      algebraMap K (realC K).R₂ a :=
  substitute_algebraMap (Γ := (⊤ : AddSubgroup ℝ)) (fun _ : Unit => (1 : Fin 2)) a

private lemma F2_eigen_coeff (c : K) (x : (realC K).R₂)
    (h : x = algebraMap K (realC K).R₂ c * F2 (Λ := Λ) K x)
    (d : Fin 2 → ↥(⊤ : AddSubgroup ℝ)) :
    x.coeff d = c * x.coeff (scaleCoordinate (Λ := Λ) (1 : Fin 2) d) := by
  have h' : x = c • F2 (Λ := Λ) K x := by simpa [Algebra.smul_def] using h
  exact congrArg (fun z : (realC K).R₂ => z.coeff d) h'

/-- An eigenvector for a constant scalar is supported on the first axis. -/
lemma F2_eigen_vanish_of_second_ne_zero (c : K) (x : (realC K).R₂)
    (h : x = algebraMap K (realC K).R₂ c * F2 (Λ := Λ) K x)
    {d : Fin 2 → ↥(⊤ : AddSubgroup ℝ)} (hd : d 1 ≠ 0) : x.coeff d = 0 :=
  coordinateFrobenius_vanish_of_scale_preserves_nonzero (Λ := Λ) (1 : Fin 2) x.isNovikovSeries
    (fun d hz => (F2_eigen_coeff c x h d).trans ((congrArg (c * ·) hz).trans (mul_zero c))) hd

/-- A nonzero eigenvector forces its constant scalar to be one. -/
lemma F2_eigen_constant_scalar_eq_one (c : Kˣ) (x : (realC K).R₂) (hx : x ≠ 0)
    (h : x = algebraMap K (realC K).R₂ (c : K) * F2 (Λ := Λ) K x) : c = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, x.coeff d ≠ 0 := by
    by_contra! hz
    exact hx (NovikovSeries.ext hz)
  have hd₁ : d 1 = 0 := of_not_not fun hn =>
    hd (F2_eigen_vanish_of_second_ne_zero (c : K) x h hn)
  have hscale : scaleCoordinate (Λ := Λ) (1 : Fin 2) d = d := by
    funext i
    fin_cases i <;> simp [scaleCoordinate, hd₁]
  have hc := F2_eigen_coeff (c : K) x h d
  rw [hscale] at hc
  exact Units.ext (mul_right_cancel₀ hd (hc.symm.trans (one_mul _).symm))

/-- Fixed nonzero elements come from units in the one-variable field. -/
lemma isUnit_of_F2_eq_self (x : (realC K).R₂) (hx : x ≠ 0) (h : F2 (Λ := Λ) K x = x) :
    IsUnit x := by
  obtain ⟨y, rfl⟩ := (F2_eq_self_iff_mem_range_π₁ (Λ := Λ) K x).mp h
  have hy : (show RealNovikovSeries K from y) ≠ 0 := fun hz => hx (hz ▸ map_zero _)
  exact (isUnit_iff_ne_zero.mpr hy).map (realC K).π₁

/-- First-degree-zero extraction, as an additive map on the second face. -/
noncomputable def extractTDegreeZero : (realC K).R₂ →+ RealNovikovSeries K :=
  restrictSecondAxis

@[simp]
lemma extractTDegreeZero_π₂ (a : RealNovikovSeries K) :
    extractTDegreeZero ((realC K).π₂ a) = a := restrictSecondAxis_substitute a

lemma extractTDegreeZero_π₂_mul (a : RealNovikovSeries K) (y : (realC K).R₂) :
    extractTDegreeZero ((realC K).π₂ a * y) = a * extractTDegreeZero y :=
  restrictSecondAxis_substitute_mul a y

lemma extractTDegreeZero_F2 (y : (realC K).R₂) :
    extractTDegreeZero (F2 (Λ := Λ) K y) =
      frobeniusRingHom (Λ := Λ) (A := K) (extractTDegreeZero y) := by
  refine NovikovSeries.ext fun d => ?_
  change restrictSecondAxis (F2 (Λ := Λ) K y) d = frobenius Λ (restrictSecondAxis y) d
  erw [restrictSecondAxis_apply, frobenius_apply_val, restrictSecondAxis_apply]
  change y.coeff (scaleCoordinate (Λ := Λ) (1 : Fin 2)
    (fun i : Fin 2 => if i = 0 then 0 else d ())) =
    y.coeff (fun i : Fin 2 => if i = 0 then 0 else ⟨(d () : ℝ) / Λ, AddSubgroup.mem_top _⟩)
  apply congrArg y.coeff
  funext i
  fin_cases i <;> simp [scaleCoordinate]

/-- Normalize the last coordinate to one, then extract degree zero from the other rows.
This gives a solution of the extension equation over the one-variable field. -/
lemma exists_extension_solution {n : ℕ} (A : Matrix (Fin n) (Fin n) (RealNovikovSeries K))
    (C : Fin n → RealNovikovSeries K) (r : (realC K).R₂) (x : Fin n → (realC K).R₂)
    (hr : r ≠ 0) (hf : F2 (Λ := Λ) K r = r)
    (hx : x = A.map (realC K).π₂ *ᵥ (F2 (Λ := Λ) K ∘ x) + r • ((realC K).π₂ ∘ C)) :
    ∃ Z, Z = A *ᵥ (frobeniusRingHom (Λ := Λ) (A := K) ∘ Z) + C := by
  obtain ⟨u, rfl⟩ := isUnit_of_F2_eq_self r hr hf
  let F := F2 (Λ := Λ) K
  have hinv : F (↑u⁻¹) = ↑u⁻¹ := by
    have hu : Units.map F.toMonoidHom u = u := Units.ext hf
    exact congrArg (fun w : (realC K).R₂ˣ => (↑w⁻¹ : (realC K).R₂)) hu
  let z := (↑u⁻¹ : (realC K).R₂) • x
  have hz : z = A.map (realC K).π₂ *ᵥ (F ∘ z) + (realC K).π₂ ∘ C := by
    have hF : F ∘ z = (↑u⁻¹ : (realC K).R₂) • (F ∘ x) := by
      funext i
      simp [z, hinv]
    rw [hF, mulVec_smul]
    simpa only [smul_add, smul_smul, Units.inv_mul, one_smul] using
      congrArg ((↑u⁻¹ : (realC K).R₂) • ·) hx
  refine ⟨extractTDegreeZero ∘ z, ?_⟩
  funext i
  have hi := congrArg extractTDegreeZero (congrFun hz i)
  rw [Pi.add_apply, map_add, mulVec, dotProduct, map_sum] at hi
  erw [extractTDegreeZero_π₂] at hi
  refine hi.trans (congrArg (· + C i) (Finset.sum_congr rfl fun j _ => ?_))
  exact (extractTDegreeZero_π₂_mul (A i j) (F (z j))).trans
    (congrArg (A i j * ·) (extractTDegreeZero_F2 (Λ := Λ) (z j)))

end Novikov.Descent
