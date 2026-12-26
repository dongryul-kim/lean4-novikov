module

public import Novikov.Descent.Product.Basic
public import Novikov.Descent.Product.Support
public import Novikov.Descent.Abstract.BaseChange.FixedSections
public import Novikov.Descent.Abstract.BaseChange.Functor -- shake: keep (fixed sections)
public import Novikov.Descent.Abstract.Basic -- shake: keep (fixed sections)
public import Novikov.Descent.Basic -- shake: keep (Novikov descent data)
public import Novikov.Descent.CoefficientMap -- shake: keep (coefficient projections)
public import Novikov.LinearAlgebra.BaseChange -- shake: keep (unit of scalar extension)
import Novikov.Series.Product -- shake: keep (injectivity on coefficients)

/-!
# Fixed sections over products

Apply the scalar lifting criterion to the coefficient projections. The transition equation
provides the uniform support bound needed to lift the coordinates of every fixed section.
-/

@[expose] public section

open Novikov.Descent.Abstract Novikov.LinearAlgebra

namespace Novikov.Descent

variable {S : Type*} [SetLike S ℝ] [AddSubmonoidClass S ℝ] {Γ : S}

variable {I : Type*} (K : I → Type*) [∀ i, CommRing (K i)]
  (M : NovikovDescentDatum Γ (∀ i, K i))

/-- A section is fixed if and only if it is fixed on every fiber. -/
theorem mem_fixedSections_iff_forall_fiber (m : M.M) :
    m ∈ M.fixedSections ↔ ∀ i, baseChangeUnit (coefficientCHom Γ (Pi.evalRingHom K i)).f₁ m ∈
      ((fiberFunctor Γ K i).obj M).fixedSections :=
  M.mem_fixedSections_iff_forall_baseChange (fun i => coefficientCHom Γ (Pi.evalRingHom K i))
    (coeffwisePiRingHom_injective K) m

/-- Restriction of fixed sections to all fibers at once. -/
noncomputable def fixedSectionsPi :
    M.fixedSections →+ ∀ i, ((fiberFunctor Γ K i).obj M).fixedSections :=
  AddMonoidHom.pi fun i => M.baseChangeFixedSections (coefficientCHom Γ (Pi.evalRingHom K i))

/-- Every family of fixed sections lifts uniquely, without a finiteness assumption on `I`. -/
theorem fixedSectionsPi_bijective : Function.Bijective (fixedSectionsPi K M) := by
  refine M.bijective_pi_baseChangeFixedSections_of_transition
    (fun i => coefficientCHom Γ (Pi.evalRingHom K i)) (coeffwisePiRingHom_injective K)
    (coeffwisePiRingHom_injective K) ?_
  intro n a g h j
  obtain ⟨r, hr⟩ := mem_range_coeffwisePiRingHom_of_transition K a g h j
  exact ⟨r, congrFun hr⟩

/-- Fixed sections commute with arbitrary products of coefficient rings. -/
noncomputable def fixedSectionsPiEquiv :
    M.fixedSections ≃+ ∀ i, ((fiberFunctor Γ K i).obj M).fixedSections :=
  AddEquiv.ofBijective (fixedSectionsPi K M) (fixedSectionsPi_bijective K M)

@[simp]
lemma fixedSectionsPiEquiv_apply (x : M.fixedSections) (i : I) :
    fixedSectionsPiEquiv K M x i =
      M.baseChangeFixedSections (coefficientCHom Γ (Pi.evalRingHom K i)) x := rfl

end Novikov.Descent
