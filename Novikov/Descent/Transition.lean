module

public import Novikov.Descent.Basic
import Novikov.Series.Basic -- shake: keep (supports)
import Novikov.Series.Ring -- shake: keep (support of a product)

/-!
# Support of a scalar transition equation

At an exponent `x` in the first face, a nonzero summand on the second face must use a
matrix entry supported at `(x, -y)`. This controls both extension of exponents and restriction
to coefficient projections. It does not require the exponent monoid to contain negatives.
-/

@[expose] public section

namespace Novikov.Descent

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}
  {A J : Type*} [CommRing A] [Fintype J]

local notation "C" => novikovCosimplicialRing Γ A

/-- Read a nonzero coefficient of a transition equation on the first axis. -/
lemma exists_transition_exponent (g : J → (C).R₁) (a : J → (C).R₂) {j : J}
    (h : (C).π₁ (g j) = ∑ k, a k * (C).π₂ (g k))
    {d : Unit → Γ} (hd : (g j).coeff d ≠ 0) :
    ∃ k p e, (a k).coeff p ≠ 0 ∧ (g k).coeff e ≠ 0 ∧ p 0 = d () ∧
      (p 1 : ℝ) + (e () : ℝ) = 0 := by
  let v : Fin 2 → Γ := fun i => if i = 0 then d () else 0
  have hv : ((C).π₁ (g j)).coeff v ≠ 0 := by
    rw [novikovCosimplicialRing_π₁_apply]
    simpa [v] using hd
  rw [h] at hv
  change (∑ k, (show NovikovSeries Γ (Fin 2) A from a k * (C).π₂ (g k))) v ≠ 0 at hv
  rw [NovikovSeries.coeff_sum] at hv
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp
    (NovikovSeries.support_mul_subset (a k) ((C).π₂ (g k)) hk)
  change ((C).π₂ (g k)).coeff q ≠ 0 at hq
  rw [novikovCosimplicialRing_π₂_apply] at hq
  have hq₀ : q 0 = 0 := of_not_not fun hn => hq (ite_eq_right hn)
  refine ⟨k, p, fun _ => q 1, hp, ?_, ?_, ?_⟩
  · simpa [hq₀] using hq
  · simpa [v, hq₀] using congrFun hpq 0
  · simpa [v] using congrArg Subtype.val (congrFun hpq 1)

end Novikov.Descent
