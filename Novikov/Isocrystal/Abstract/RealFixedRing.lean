module

public import Novikov.Isocrystal.Abstract.Constant
public import Novikov.Isocrystal.Basic
public import Novikov.Series.Frobenius -- shake: keep (fixed points)

/-!
# The fixed ring of real Novikov coefficients

The constant construction needs only the augmentation and its fixed-ring property,
independently of functoriality in the coefficient ring.
-/

@[expose] public section

namespace Novikov.Isocrystal.Abstract

universe u

/-- Real Novikov series as an extended ring with automorphism over its
coefficient ring. -/
@[reducible]
noncomputable def realNovikovExtendedRingWithAut
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    ExtendedRingWithAut.{u, u} where
  toRingWithAut := realNovikovRingWithAut (Λ := Λ) A
  R₀ := A
  ι := algebraMap A (RealNovikovSeries A)
  fixes := ⟨RingHom.ext fun a => frobenius_algebraMap (Λ := Λ) a⟩

/-- The coefficient ring is exactly the Frobenius-fixed subring of real Novikov
series. -/
theorem realNovikovExtendedRingWithAut_isFixedRing
    {Λ : ℝ} [Fact (Λ > 1)] (A : Type u) [CommRing A] :
    (realNovikovExtendedRingWithAut (Λ := Λ) A).IsFixedRing := by
  constructor
  · intro a b hab
    apply Novikov.algebraMapNovikov_injective
      (Γ := (⊤ : AddSubgroup ℝ)) (ι := Unit)
    exact congrArg Subtype.val hab
  · rintro ⟨r, hr⟩
    change frobenius Λ r = r at hr
    rcases (Novikov.frobenius_fixed_points r).mp hr with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha.symm⟩

end Novikov.Isocrystal.Abstract
