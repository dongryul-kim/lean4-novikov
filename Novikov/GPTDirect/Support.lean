module

public import Novikov.Descent.Basic
public import Novikov.Series.Finite -- shake: keep (weighted finiteness)
public import Novikov.Series.Basic -- shake: keep (supports)
import Novikov.Series.Ring -- shake: keep (support of a product)
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The projections of a cocycle support are Novikov-finite

For a general two-variable Novikov series neither projection need be Novikov-finite.
But every exponent `(a,c)` of a cocycle must factor through exponents `(a,b)` and
`(d,c)` with `b + d = 0`. Minimizing in one fiber then bounds the minimum uniformly
from above. Thus only finitely many middle exponents can contribute in degree zero.
-/

@[expose] public section

namespace Novikov.GPTDirect

open Descent

variable {S : Type*} [SetLike S ℝ] {Γ : S}

private lemma finite_projection {T : Set (Fin 2 → Γ)} (hT : IsNovikovFinite T)
    (i j : Fin 2) (hij : i ≠ j)
    (hc : ∀ p ∈ T, ∃ q ∈ T, ∃ r ∈ T,
      q i = p i ∧ (q j : ℝ) + (r i : ℝ) = 0 ∧ r j = p j) :
    IsNovikovFinite ((fun p (_ : Unit) => p i) '' T) := by
  have sum (f : Fin 2 → ℝ) : ∑ k, f k = f i + f j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [Fin.sum_univ_two, add_comm]
  obtain ⟨C, hC⟩ := hT.exists_weighted_lower_bound (fun k => if k = i then 2 else 1)
    (by intro k; split <;> norm_num)
  refine isNovikovFinite_unit_iff_finite_lt.mpr fun B => ?_
  have fin := hT (fun _ => 1) (fun _ => zero_lt_one) (B - C)
  refine (fin.image (fun p (_ : Unit) => p i)).subset ?_
  rintro _ ⟨⟨p, hp, rfl⟩, hlt⟩
  change (p i : ℝ) < B at hlt
  have hf : IsNovikovFinite {q ∈ T | q i = p i} := hT.subset fun _ h => h.1
  obtain ⟨m, ⟨hm, hmi⟩, hmin⟩ := hf.exists_min_weight (fun _ => 1) (fun _ => zero_lt_one)
    ⟨p, hp, rfl⟩
  obtain ⟨q, hq, r, hr, hqi, hqr, hrj⟩ := hc m hm
  have hmq := hmin q ⟨hq, hqi.trans hmi⟩
  have hb := hC r hr
  refine ⟨m, ⟨hm, ?_⟩, funext fun _ => hmi⟩
  -- `m j ≤ q j`, so `C ≤ 2 * r i + m j ≤ -m j`.
  simp only [sum, one_mul, hqi, hmi, hrj, ↓reduceIte, ite_eq_right hij.symm] at hmq hb ⊢
  linarith

variable [AddSubmonoidClass S ℝ] {A J : Type*} [CommRing A] [Fintype J]

local notation "C" => novikovCosimplicialRing Γ A

/-- A finite set containing all cancelling middle exponents, simultaneously for all entries. -/
theorem exists_middle_pairs (D : J → J → (C).R₂)
    (hc : ∀ i j, (C).π₁₃ (D i j) = ∑ k, (C).π₁₂ (D k j) * (C).π₂₃ (D i k)) :
    ∃ W : Finset (Γ × Γ), (∀ w ∈ W, w.1 + w.2 = 0) ∧
      ∀ i j k p q, (D k j).coeff p ≠ 0 → (D i k).coeff q ≠ 0 →
        p 1 + q 0 = 0 → (p 1, q 0) ∈ W := by
  let T := ⋃ i, ⋃ j, (D i j).support
  have hT : IsNovikovFinite T := IsNovikovFinite.iUnion fun i =>
    IsNovikovFinite.iUnion fun j => (D i j).isNovikovSeries
  have mem (i j : J) {p} (h : (D i j).coeff p ≠ 0) : p ∈ T :=
    Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h⟩⟩
  have rel : ∀ p ∈ T, ∃ q ∈ T, ∃ r ∈ T,
      q 0 = p 0 ∧ (q 1 : ℝ) + (r 0 : ℝ) = 0 ∧ r 1 = p 1 := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    let v := ![p 0, (0 : Γ), p 1]
    have hv : ((C).π₁₃ (D i j)).coeff v ≠ 0 := by
      rw [novikovCosimplicialRing_π₁₃_apply, ite_eq_left (show v 1 = 0 from rfl),
        show (fun t : Fin 2 => if t = 0 then v 0 else v 2) = p by funext t; fin_cases t <;> rfl]
      exact hj
    rw [hc] at hv
    change (∑ k, (show NovikovSeries Γ (Fin 3) A from
      (C).π₁₂ (D k j) * (C).π₂₃ (D i k))) v ≠ 0 at hv
    rw [NovikovSeries.coeff_sum] at hv
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp
      (NovikovSeries.support_mul_subset ((C).π₁₂ (D k j)) ((C).π₂₃ (D i k)) hk)
    change ((C).π₁₂ (D k j)).coeff a ≠ 0 at ha
    change ((C).π₂₃ (D i k)).coeff b ≠ 0 at hb
    rw [novikovCosimplicialRing_π₁₂_apply] at ha
    rw [novikovCosimplicialRing_π₂₃_apply] at hb
    have ha₂ : a 2 = 0 := of_not_not fun h => ha (ite_eq_right h)
    have hb₀ : b 0 = 0 := of_not_not fun h => hb (ite_eq_right h)
    rw [ite_eq_left ha₂] at ha
    rw [ite_eq_left hb₀] at hb
    refine ⟨_, mem k j ha, _, mem i k hb, ?_, ?_, ?_⟩
    · simpa [v, hb₀] using congrFun hab 0
    · simpa [v] using coe_add_apply hab 1
    · simpa [v, ha₂] using congrFun hab 2
  have h₀ := finite_projection hT 0 1 (by decide) rel
  have h₁ := finite_projection hT 1 0 (by decide) fun p hp => by
    obtain ⟨q, hq, r, hr, hx, hy, hz⟩ := rel p hp
    exact ⟨r, hr, q, hq, hz, (add_comm _ _).trans hy, hx⟩
  have fin := (finite_pair_sum_eq h₁ h₀ 0).image (fun w => (w.1 (), w.2 ()))
  refine ⟨fin.toFinset, ?_, ?_⟩
  · intro w hw
    obtain ⟨u, ⟨hu, -⟩, rfl⟩ := fin.mem_toFinset.mp hw
    exact congrFun hu ()
  · intro i j k p q hp hq h
    exact fin.mem_toFinset.mpr ⟨(fun _ => p 1, fun _ => q 0),
      ⟨funext fun _ => h, ⟨p, mem k j hp, rfl⟩, ⟨q, mem i k hq, rfl⟩⟩, rfl⟩

end Novikov.GPTDirect
